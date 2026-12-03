//! Bounded Tokio request/reply actor and JSONL transport for offline commands.
//! `gate` provides async machine-wide flock admission compatible with Python;
//! this actor itself remains offline and does not acquire an API lease.

pub mod budget;
pub mod gate;
pub mod journal;
pub mod lean_interop;
pub mod lean_server;
pub mod process;

use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use tokio::{
    io::{AsyncBufRead, AsyncBufReadExt, AsyncReadExt, AsyncWrite, AsyncWriteExt},
    sync::{mpsc, oneshot},
    task::JoinHandle,
};

pub const MAX_FRAME_BYTES: usize = 1024 * 1024;
const QUEUE_CAPACITY: usize = 32;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub id: String,
    pub command: String,
    #[serde(default)]
    pub params: Value,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Response {
    pub id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

struct Envelope {
    request: Request,
    reply: oneshot::Sender<Response>,
}

#[derive(Clone)]
pub struct Client {
    sender: mpsc::Sender<Envelope>,
}

impl Client {
    pub async fn request(&self, request: Request) -> Result<Response> {
        let (reply, receiver) = oneshot::channel();
        self.sender
            .send(Envelope { request, reply })
            .await
            .map_err(|_| anyhow::anyhow!("command actor stopped"))?;
        receiver.await.context("command actor dropped response")
    }
}

/// Owns command execution; dropping all clients drains queued commands then exits.
/// Handler is synchronous because current commands only validate small local plans.
/// Future network/Lean work must use separate async handlers, not blocking calls.
pub fn spawn_actor<F>(handler: F) -> (Client, JoinHandle<()>)
where
    F: Fn(Request) -> Result<Value> + Send + 'static,
{
    let (sender, mut receiver) = mpsc::channel::<Envelope>(QUEUE_CAPACITY);
    let task = tokio::spawn(async move {
        while let Some(envelope) = receiver.recv().await {
            let id = Some(envelope.request.id.clone());
            let result = if envelope.request.id.trim().is_empty() {
                Err(anyhow::anyhow!("request id must not be empty"))
            } else {
                handler(envelope.request)
            };
            let response = match result {
                Ok(result) => Response {
                    id,
                    result: Some(result),
                    error: None,
                },
                Err(error) => Response {
                    id,
                    result: None,
                    error: Some(error.to_string()),
                },
            };
            // A cancelled caller cannot kill the actor or another caller's reply.
            let _ = envelope.reply.send(response);
        }
    });
    (Client { sender }, task)
}

async fn read_frame<R: AsyncBufRead + Unpin>(reader: &mut R) -> Result<Option<Vec<u8>>> {
    let mut frame = Vec::new();
    let count = reader
        .take((MAX_FRAME_BYTES + 1) as u64)
        .read_until(b'\n', &mut frame)
        .await?;
    ensure!(
        count <= MAX_FRAME_BYTES,
        "JSONL frame exceeds {MAX_FRAME_BYTES} bytes"
    );
    Ok((count > 0).then_some(frame))
}

/// One request and one response per line; protocol errors do not become results.
/// Oversized frames fail the transport rather than allocating an unbounded line.
pub async fn serve_jsonl<R, W>(mut reader: R, mut writer: W, client: Client) -> Result<()>
where
    R: AsyncBufRead + Unpin,
    W: AsyncWrite + Unpin,
{
    while let Some(frame) = read_frame(&mut reader).await? {
        let response = match serde_json::from_slice::<Request>(&frame) {
            Ok(request) => client.request(request).await?,
            Err(error) => Response {
                id: None,
                result: None,
                error: Some(format!("invalid request: {error}")),
            },
        };
        let encoded = match encode_response(&response) {
            Ok(encoded) => encoded,
            Err(_) => encode_response(&Response {
                id: response.id,
                result: None,
                error: Some(format!("JSONL response exceeds {MAX_FRAME_BYTES} bytes")),
            })
            .context("response and correlated error both exceed JSONL frame limit")?,
        };
        writer.write_all(&encoded).await?;
        writer.flush().await?;
    }
    Ok(())
}

// Bound allocation while serializing, including the final newline.
fn encode_response(response: &Response) -> Result<Vec<u8>> {
    struct Frame(Vec<u8>);
    impl std::io::Write for Frame {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            if bytes.len() > (MAX_FRAME_BYTES - 1).saturating_sub(self.0.len()) {
                return Err(std::io::Error::other("response frame limit exceeded"));
            }
            self.0.extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let mut frame = Frame(Vec::new());
    serde_json::to_writer(&mut frame, response)?;
    frame.0.push(b'\n');
    Ok(frame.0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use tokio::io::BufReader;

    fn request(id: &str) -> Request {
        Request {
            id: id.into(),
            command: "ping".into(),
            params: Value::Null,
        }
    }

    #[tokio::test]
    async fn concurrent_replies_are_correlated_and_actor_drains() {
        let (client, actor) = spawn_actor(|req| Ok(Value::String(req.id)));
        let mut tasks = Vec::new();
        for n in 0..80 {
            let client = client.clone();
            tasks.push(tokio::spawn(async move {
                let id = n.to_string();
                let response = client.request(request(&id)).await.unwrap();
                assert_eq!(response.id.as_deref(), Some(id.as_str()));
                assert_eq!(response.result, Some(Value::String(id)));
            }));
        }
        for task in tasks {
            task.await.unwrap();
        }
        drop(client);
        actor.await.unwrap();
    }

    #[tokio::test]
    async fn malformed_request_does_not_poison_next_request() {
        let (client, actor) = spawn_actor(|_| Ok(Value::Bool(true)));
        let input = b"not-json\n{\"id\":\"ok\",\"command\":\"ping\"}\n";
        let mut output = Vec::new();
        serve_jsonl(BufReader::new(&input[..]), &mut output, client)
            .await
            .unwrap();
        actor.await.unwrap();
        let replies: Vec<Response> = String::from_utf8(output)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert!(replies[0].error.is_some());
        assert_eq!(replies[1].id.as_deref(), Some("ok"));
        assert_eq!(replies[1].result, Some(Value::Bool(true)));
    }

    #[tokio::test]
    async fn handler_error_and_empty_id_are_explicit() {
        let (client, actor) = spawn_actor(|_| anyhow::bail!("unsupported"));
        assert_eq!(
            client.request(request("a")).await.unwrap().error.as_deref(),
            Some("unsupported")
        );
        assert!(client.request(request("")).await.unwrap().error.is_some());
        drop(client);
        actor.await.unwrap();
    }

    #[tokio::test]
    async fn unknown_fields_are_not_silently_accepted() {
        assert!(
            serde_json::from_str::<Request>(r#"{"id":"x","command":"ping","reference":"gold"}"#)
                .is_err()
        );
    }

    #[tokio::test]
    async fn oversized_frame_is_bounded_and_rejected() {
        let bytes = vec![b'x'; MAX_FRAME_BYTES + 100];
        assert!(read_frame(&mut BufReader::new(&bytes[..])).await.is_err());
    }

    #[tokio::test]
    async fn oversized_response_is_an_error_and_next_request_survives() {
        let (client, actor) = spawn_actor(|req| {
            Ok(if req.id == "large" {
                Value::String("x".repeat(MAX_FRAME_BYTES))
            } else {
                Value::Bool(true)
            })
        });
        let input =
            b"{\"id\":\"large\",\"command\":\"ping\"}\n{\"id\":\"small\",\"command\":\"ping\"}\n";
        let mut output = Vec::new();
        serve_jsonl(BufReader::new(&input[..]), &mut output, client)
            .await
            .unwrap();
        actor.await.unwrap();
        let replies: Vec<Response> = output
            .split(|b| *b == b'\n')
            .filter(|s| !s.is_empty())
            .map(|line| {
                assert!(line.len() < MAX_FRAME_BYTES);
                serde_json::from_slice(line).unwrap()
            })
            .collect();
        assert_eq!(replies[0].id.as_deref(), Some("large"));
        assert!(replies[0].result.is_none());
        assert!(replies[0].error.as_deref().unwrap().contains("exceeds"));
        assert_eq!(replies[1].result, Some(Value::Bool(true)));
    }

    #[tokio::test]
    async fn cancelled_reply_does_not_stop_actor() {
        let (client, actor) = spawn_actor(|_| Ok(Value::Null));
        let (reply, receiver) = oneshot::channel();
        drop(receiver);
        client
            .sender
            .send(Envelope {
                request: request("cancelled"),
                reply,
            })
            .await
            .unwrap();
        assert!(
            client
                .request(request("next"))
                .await
                .unwrap()
                .error
                .is_none()
        );
        drop(client);
        actor.await.unwrap();
    }
}

pub mod circuit;
pub mod llm;
