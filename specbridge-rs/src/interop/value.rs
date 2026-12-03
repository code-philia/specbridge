//! Validated concrete values and a lossless, explicitly tagged Python wire protocol.
//!
//! Integers and rational components on the wire are decimal strings. Float bits
//! are sixteen hexadecimal digits. No conversion passes through a JSON number.
use crate::interop::{numbers::FiniteFloat, types::ValueType};
use anyhow::{Context, Result, bail, ensure};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::Zero;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{Value as Json, json};

#[derive(Debug, Clone, PartialEq)]
pub enum RawValue {
    Nat(BigUint),
    Int(BigInt),
    Rat(BigRational),
    Float(FiniteFloat),
    Bool(bool),
    Char(char),
    String(String),
    Unit,
    UInt8(u8),
    List(Vec<RawValue>),
    Array(Vec<RawValue>),
    Option(Option<Box<RawValue>>),
    Product(Box<RawValue>, Box<RawValue>),
    HashMap(Vec<(RawValue, RawValue)>),
    Fin(BigUint),
}

/// Private fields make the validated constructor the sole entry to typed values.
#[derive(Debug, Clone, PartialEq)]
pub struct TypedValue {
    value_type: ValueType,
    raw: RawValue,
}

impl TypedValue {
    pub fn new(value_type: ValueType, raw: RawValue) -> Result<Self> {
        // validate_codec bounds manually built types before recursive rendering.
        value_type.validate_codec()?;
        ValueType::parse(&value_type.to_lean())?;
        let raw = validate(&value_type, raw, 0)?;
        Ok(Self { value_type, raw })
    }
    pub fn value_type(&self) -> &ValueType {
        &self.value_type
    }
    pub fn raw(&self) -> &RawValue {
        &self.raw
    }
    pub fn payload(&self) -> &RawValue {
        &self.raw
    }
    pub fn from_python(value_type: &ValueType, wire: Json) -> Result<Self> {
        value_type.validate_codec()?;
        Self::new(value_type.clone(), decode(value_type, wire, 0)?)
    }
    pub fn to_python(&self) -> Json {
        wire(&self.raw, true)
    }
    /// Dataset JSON compatibility. Options always require canonical some/none
    /// objects: implicit wrapping would lose distinctions for nested options.
    pub fn from_json_type(value_type: &ValueType, value: Json) -> Result<Self> {
        value_type.validate_codec()?;
        Self::from_python(value_type, dataset_wire(value_type, value, 0)?)
    }
    /// Decode the pinned StandardProgramTests `type` wire under a task type.
    /// This schema differs from the interop `tag` wire; no schema guessing occurs.
    pub fn from_standard(value_type: &ValueType, value: Json) -> Result<Self> {
        value_type.validate_codec()?;
        Self::from_python(value_type, standard_wire(value_type, value, 0)?)
    }
    /// Decode a point value from one of the explicitly recognized wire schemas.
    pub fn from_point(value_type: &ValueType, value: Json) -> Result<Self> {
        if value.get("tag").is_some() {
            Self::from_python(value_type, value)
        } else if value.get("type").is_some() {
            Self::from_standard(value_type, value)
        } else {
            Self::from_json_type(value_type, legacy_point_json(value))
        }
    }
}

fn legacy_point_json(value: Json) -> Json {
    match value {
        Json::Object(object) if object.len() == 1 => {
            if let Some(items) = object.get("tuple") {
                legacy_point_json(items.clone())
            } else if let Some(none) = object.get("none") {
                if none == &Json::Bool(true) {
                    json!({"none":null})
                } else {
                    json!({"none":none})
                }
            } else if let Some(some) = object.get("some") {
                json!({"some":legacy_point_json(some.clone())})
            } else {
                Json::Object(object)
            }
        }
        Json::Array(items) => Json::Array(items.into_iter().map(legacy_point_json).collect()),
        other => other,
    }
}

fn standard_wire(t: &ValueType, value: Json, depth: usize) -> Result<Json> {
    ensure!(depth <= 64, "standard value nesting limit exceeded");
    let Json::Object(mut object) = value else {
        bail!("StandardProgramTests value must be tagged")
    };
    let tag = object
        .remove("type")
        .and_then(|v| v.as_str().map(str::to_owned))
        .ok_or_else(|| anyhow::anyhow!("missing StandardProgramTests type"))?;
    let field = |object: &mut serde_json::Map<String, Json>, name| {
        object
            .remove(name)
            .ok_or_else(|| anyhow::anyhow!("missing {name}"))
    };
    let result = match (t, tag.as_str()) {
        (ValueType::Nat | ValueType::Int | ValueType::UInt8 | ValueType::Fin(_), "int") => {
            let value = field(&mut object, "value")?;
            json!({"tag":"int","value":value})
        }
        (ValueType::Rat, "fraction") => json!({
            "tag":"rat",
            "numerator":field(&mut object,"numerator")?,
            "denominator":field(&mut object,"denominator")?
        }),
        (ValueType::Rat, "int") => json!({
            "tag":"rat","numerator":field(&mut object,"value")?,"denominator":"1"
        }),
        (ValueType::Float, "float") => {
            let hex = field(&mut object, "value")?;
            let hex = hex
                .as_str()
                .context("standard Float requires Python hex text")?;
            json!({"tag":"float","bits":format!("{:016x}",python_float_hex_bits(hex)?)})
        }
        (ValueType::Bool, "bool") => json!({"tag":"bool","value":field(&mut object,"value")?}),
        (ValueType::String, "str") => json!({"tag":"string","value":field(&mut object,"value")?}),
        (ValueType::Char, "str") => json!({"tag":"char","value":field(&mut object,"value")?}),
        (ValueType::Unit, "tuple") => {
            let items = field(&mut object, "items")?;
            ensure!(
                items.as_array().is_some_and(Vec::is_empty),
                "Unit requires empty tuple"
            );
            json!({"tag":"unit"})
        }
        (ValueType::Option(_), "none") => json!({"tag":"none"}),
        (ValueType::Option(inner), _) => {
            object.insert("type".into(), Json::String(tag));
            let value = standard_wire(inner, Json::Object(object), depth + 1)?;
            return Ok(json!({"tag":"some","value":value}));
        }
        (ValueType::List(inner) | ValueType::Array(inner), "list") => {
            let items = field(&mut object, "items")?;
            let items = items.as_array().context("standard list requires items")?;
            json!({"tag":"list","items":items.iter().cloned()
                .map(|value| standard_wire(inner,value,depth+1))
                .collect::<Result<Vec<_>>>()?})
        }
        (ValueType::Product(left, right), "tuple") => {
            let items = field(&mut object, "items")?;
            let items = items.as_array().context("standard tuple requires items")?;
            ensure!(items.len() == 2, "product requires two items");
            json!({"tag":"tuple","items":[standard_wire(left,items[0].clone(),depth+1)?,
                standard_wire(right,items[1].clone(),depth+1)?]})
        }
        (ValueType::HashMap(key, val), "dict") => {
            let items = field(&mut object, "items")?;
            let items = items.as_array().context("standard dict requires items")?;
            let entries = items
                .iter()
                .map(|pair| {
                    let pair = pair.as_array().context("dict entry requires pair")?;
                    ensure!(pair.len() == 2, "dict entry requires two items");
                    Ok(json!([
                        standard_wire(key, pair[0].clone(), depth + 1)?,
                        standard_wire(val, pair[1].clone(), depth + 1)?
                    ]))
                })
                .collect::<Result<Vec<_>>>()?;
            json!({"tag":"dict","entries":entries})
        }
        _ => bail!("standard {tag} cannot represent declared {}", t.to_lean()),
    };
    ensure!(
        object.is_empty(),
        "unexpected StandardProgramTests value fields"
    );
    Ok(result)
}

fn python_float_hex_bits(text: &str) -> Result<u64> {
    let (negative, text) = if let Some(rest) = text.strip_prefix('-') {
        (true, rest)
    } else {
        (false, text)
    };
    let (mantissa, exponent) = text.split_once('p').context("invalid Python Float hex")?;
    let exponent: i32 = exponent.parse()?;
    let (whole, fraction) = mantissa
        .strip_prefix("0x")
        .and_then(|v| v.split_once('.'))
        .context("invalid Python Float mantissa")?;
    ensure!(
        matches!(whole, "0" | "1")
            && !fraction.is_empty()
            && fraction.len() <= 13
            && fraction.bytes().all(|b| b.is_ascii_hexdigit()),
        "invalid Python Float digits"
    );
    let fraction = u64::from_str_radix(fraction, 16)? << (4 * (13 - fraction.len()));
    let bits = if whole == "1" {
        ensure!(
            (-1022..=1023).contains(&exponent),
            "Float exponent out of range"
        );
        ((exponent + 1023) as u64) << 52 | fraction
    } else if fraction == 0 {
        ensure!(exponent == 0, "zero Float requires exponent zero");
        0
    } else {
        ensure!(exponent == -1022, "subnormal Float exponent must be -1022");
        fraction
    };
    Ok(bits | ((negative as u64) << 63))
}

fn key_type(t: &ValueType) -> bool {
    use ValueType::*;
    match t {
        Nat | Int | Rat | Bool | Char | String | Unit | UInt8 | Fin(_) => true,
        Option(t) => key_type(t),
        Product(a, b) => key_type(a) && key_type(b),
        Float | List(_) | Array(_) | HashMap(_, _) => false,
    }
}
fn validate(t: &ValueType, raw: RawValue, depth: usize) -> Result<RawValue> {
    ensure!(depth <= 64, "value nesting limit exceeded");
    use RawValue as R;
    use ValueType as T;
    Ok(match (t, raw) {
        (T::Nat, R::Nat(v)) => R::Nat(v),
        (T::Int, R::Int(v)) => R::Int(v),
        (T::Rat, R::Rat(v)) => {
            ensure!(!v.denom().is_zero(), "zero rational denominator");
            R::Rat(BigRational::new(v.numer().clone(), v.denom().clone()))
        }
        (T::Float, R::Float(v)) => R::Float(FiniteFloat::new(v.get())?),
        (T::Bool, R::Bool(v)) => R::Bool(v),
        (T::Char, R::Char(v)) => R::Char(v),
        (T::String, R::String(v)) => R::String(v),
        (T::Unit, R::Unit) => R::Unit,
        (T::UInt8, R::UInt8(v)) => R::UInt8(v),
        (T::Fin(bound), R::Fin(v)) => {
            ensure!(&v < bound, "Fin value must be below its bound");
            R::Fin(v)
        }
        (T::List(t), R::List(v)) => R::List(
            v.into_iter()
                .map(|v| validate(t, v, depth + 1))
                .collect::<Result<_>>()?,
        ),
        (T::Array(t), R::Array(v)) => R::Array(
            v.into_iter()
                .map(|v| validate(t, v, depth + 1))
                .collect::<Result<_>>()?,
        ),
        (T::Option(t), R::Option(v)) => R::Option(
            v.map(|v| validate(t, *v, depth + 1).map(Box::new))
                .transpose()?,
        ),
        (T::Product(a, b), R::Product(x, y)) => R::Product(
            Box::new(validate(a, *x, depth + 1)?),
            Box::new(validate(b, *y, depth + 1)?),
        ),
        (T::HashMap(k, v), R::HashMap(entries)) => {
            ensure!(
                key_type(k),
                "unsupported HashMap key type: {} (requires exact, Python-hashable equality)",
                k.to_lean()
            );
            let mut sorted = std::collections::BTreeMap::new();
            for (key, value) in entries {
                let key = validate(k, key, depth + 1)?;
                let value = validate(v, value, depth + 1)?;
                sorted.insert(serde_json::to_string(&wire(&key, false))?, (key, value));
            }
            R::HashMap(sorted.into_values().collect())
        }
        _ => bail!("payload does not match {}", t.to_lean()),
    })
}

fn wire(v: &RawValue, python: bool) -> Json {
    use RawValue::*;
    match v {
        Nat(v) => json!({"tag":if python {"int"} else {"nat"}, "value":v.to_string()}),
        Fin(v) => json!({"tag":if python {"int"} else {"fin"}, "value":v.to_string()}),
        Int(v) => json!({"tag":"int","value":v.to_string()}),
        UInt8(v) => json!({"tag":if python {"int"} else {"uint8"},"value":v.to_string()}),
        Rat(v) => {
            json!({"tag":"rat","numerator":v.numer().to_string(),"denominator":v.denom().to_string()})
        }
        Float(v) => json!({"tag":"float","bits":format!("{:016x}",v.get().to_bits())}),
        Bool(v) => json!({"tag":"bool","value":v}),
        Char(v) => json!({"tag":"char","value":v.to_string()}),
        String(v) => json!({"tag":"string","value":v}),
        Unit => json!({"tag":"unit"}),
        List(v) => {
            json!({"tag":"list","items":v.iter().map(|v|wire(v,python)).collect::<Vec<_>>()})
        }
        Array(v) => {
            json!({"tag":if python {"list"} else {"array"},"items":v.iter().map(|v|wire(v,python)).collect::<Vec<_>>()})
        }
        Option(None) => json!({"tag":"none"}),
        Option(Some(v)) => json!({"tag":"some","value":wire(v,python)}),
        Product(a, b) => json!({"tag":"tuple","items":[wire(a,python),wire(b,python)]}),
        HashMap(entries) => {
            json!({"tag":"dict","entries":entries.iter().map(|(k,v)|json!([wire(k,python),wire(v,python)])).collect::<Vec<_>>()})
        }
    }
}

fn fields(value: Json, expected: &[&str]) -> Result<serde_json::Map<String, Json>> {
    let Json::Object(o) = value else {
        bail!("wire value must be a tagged object")
    };
    ensure!(
        o.len() == expected.len() && expected.iter().all(|k| o.contains_key(*k)),
        "unexpected or missing wire fields; expected {expected:?}"
    );
    Ok(o)
}
fn text<'a>(o: &'a serde_json::Map<String, Json>, key: &str) -> Result<&'a str> {
    o.get(key)
        .and_then(Json::as_str)
        .ok_or_else(|| anyhow::anyhow!("{key} must be a string"))
}
fn decimal(s: &str) -> Result<BigInt> {
    let digits = s.strip_prefix('-').unwrap_or(s);
    ensure!(
        !digits.is_empty() && digits.bytes().all(|c| c.is_ascii_digit()),
        "integer requires decimal digits"
    );
    Ok(s.parse()?)
}
fn integer(o: &serde_json::Map<String, Json>) -> Result<BigInt> {
    decimal(text(o, "value")?)
}
fn decode(t: &ValueType, value: Json, depth: usize) -> Result<RawValue> {
    ensure!(depth <= 64, "value nesting limit exceeded");
    let tag = value
        .get("tag")
        .and_then(Json::as_str)
        .unwrap_or("")
        .to_owned();
    use RawValue as R;
    use ValueType as T;
    match t {
        T::Nat | T::Int | T::UInt8 | T::Fin(_) => {
            ensure!(
                tag == "int"
                    || (tag == "nat" && matches!(t, T::Nat))
                    || (tag == "uint8" && matches!(t, T::UInt8))
                    || (tag == "fin" && matches!(t, T::Fin(_))),
                "expected integer wire tag"
            );
            let o = fields(value, &["tag", "value"])?;
            let n = integer(&o)?;
            Ok(match t {
                T::Int => R::Int(n),
                T::Nat => R::Nat(n.try_into()?),
                T::Fin(_) => R::Fin(n.try_into()?),
                T::UInt8 => R::UInt8(n.try_into()?),
                _ => unreachable!(),
            })
        }
        T::Rat => {
            ensure!(tag == "rat", "expected rat wire tag");
            let o = fields(value, &["tag", "numerator", "denominator"])?;
            let n = decimal(text(&o, "numerator")?)?;
            let d = decimal(text(&o, "denominator")?)?;
            ensure!(!d.is_zero(), "zero rational denominator");
            Ok(R::Rat(BigRational::new(n, d)))
        }
        T::Float => {
            ensure!(tag == "float", "expected float wire tag");
            let o = fields(value, &["tag", "bits"])?;
            let s = text(&o, "bits")?;
            ensure!(
                s.len() == 16 && s.bytes().all(|c| c.is_ascii_hexdigit()),
                "float bits require sixteen hexadecimal digits"
            );
            Ok(R::Float(FiniteFloat::new(f64::from_bits(
                u64::from_str_radix(s, 16)?,
            ))?))
        }
        T::Bool => {
            ensure!(tag == "bool", "expected bool wire tag");
            let o = fields(value, &["tag", "value"])?;
            Ok(R::Bool(
                o["value"]
                    .as_bool()
                    .ok_or_else(|| anyhow::anyhow!("Bool requires boolean"))?,
            ))
        }
        T::String | T::Char => {
            ensure!(
                tag == "string" || (tag == "char" && matches!(t, T::Char)),
                "expected string/char wire tag"
            );
            let o = fields(value, &["tag", "value"])?;
            let s = text(&o, "value")?;
            if matches!(t, T::String) {
                Ok(R::String(s.to_owned()))
            } else {
                let mut chars = s.chars();
                let c = chars.next().ok_or_else(|| anyhow::anyhow!("empty Char"))?;
                ensure!(chars.next().is_none(), "Char requires one Unicode scalar");
                Ok(R::Char(c))
            }
        }
        T::Unit => {
            ensure!(
                tag == "unit" || tag == "tuple",
                "expected unit or empty tuple"
            );
            if tag == "tuple" {
                let o = fields(value, &["tag", "items"])?;
                ensure!(
                    o["items"].as_array().is_some_and(Vec::is_empty),
                    "Unit requires empty tuple"
                );
            } else {
                fields(value, &["tag"])?;
            }
            Ok(R::Unit)
        }
        T::Option(inner) => {
            if tag == "none" {
                fields(value, &["tag"])?;
                Ok(R::Option(None))
            } else {
                ensure!(
                    tag == "some",
                    "Option requires explicit some/none wire tags"
                );
                let mut o = fields(value, &["tag", "value"])?;
                Ok(R::Option(Some(Box::new(decode(
                    inner,
                    o.remove("value").unwrap(),
                    depth + 1,
                )?))))
            }
        }
        T::List(inner) | T::Array(inner) => {
            ensure!(
                tag == "list" || tag == "array" || tag == "tuple",
                "collection requires list/tuple wire"
            );
            let mut o = fields(value, &["tag", "items"])?;
            let Json::Array(items) = o.remove("items").unwrap() else {
                bail!("items must be an array")
            };
            let items = items
                .into_iter()
                .map(|v| decode(inner, v, depth + 1))
                .collect::<Result<_>>()?;
            Ok(if matches!(t, T::List(_)) {
                R::List(items)
            } else {
                R::Array(items)
            })
        }
        T::Product(a, b) => {
            ensure!(
                tag == "tuple" || tag == "list",
                "product requires tuple/list wire"
            );
            let mut o = fields(value, &["tag", "items"])?;
            let Json::Array(mut items) = o.remove("items").unwrap() else {
                bail!("items must be an array")
            };
            ensure!(items.len() == 2, "product requires two items");
            let y = items.pop().unwrap();
            let x = items.pop().unwrap();
            Ok(R::Product(
                Box::new(decode(a, x, depth + 1)?),
                Box::new(decode(b, y, depth + 1)?),
            ))
        }
        T::HashMap(k, v) => {
            ensure!(key_type(k), "unsupported HashMap key type: {}", k.to_lean());
            ensure!(tag == "dict", "HashMap requires dict wire");
            let mut o = fields(value, &["tag", "entries"])?;
            let Json::Array(entries) = o.remove("entries").unwrap() else {
                bail!("entries must be an array")
            };
            let entries = entries
                .into_iter()
                .map(|entry| {
                    let Json::Array(mut pair) = entry else {
                        bail!("map entry requires pair")
                    };
                    ensure!(pair.len() == 2, "map entry requires pair");
                    let y = pair.pop().unwrap();
                    let x = pair.pop().unwrap();
                    Ok((decode(k, x, depth + 1)?, decode(v, y, depth + 1)?))
                })
                .collect::<Result<_>>()?;
            Ok(R::HashMap(entries))
        }
    }
}

fn exact_rational(s: &str) -> Result<BigRational> {
    ensure!(s.len() <= 65_536, "rational text limit exceeded");
    let s = s.trim();
    if let Some((n, d)) = s.split_once('/') {
        let n = decimal(n.trim().strip_prefix('+').unwrap_or(n.trim()))?;
        let d = decimal(d.trim().strip_prefix('+').unwrap_or(d.trim()))?;
        ensure!(!d.is_zero(), "zero rational denominator");
        return Ok(BigRational::new(n, d));
    }
    let (mantissa, exponent) = match s.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i32>()?),
        None => (s, 0),
    };
    ensure!(
        exponent.unsigned_abs() <= 65_536,
        "rational exponent limit exceeded"
    );
    let mantissa = mantissa.strip_prefix('+').unwrap_or(mantissa);
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    ensure!(
        fraction.bytes().all(|c| c.is_ascii_digit()),
        "invalid decimal rational"
    );
    let digits = format!("{whole}{fraction}");
    let n = decimal(&digits)?;
    let scale = i64::try_from(fraction.len())? - i64::from(exponent);
    ensure!(
        scale.unsigned_abs() <= 65_536,
        "rational scale limit exceeded"
    );
    let power = BigInt::from(10).pow(scale.unsigned_abs() as u32);
    Ok(if scale >= 0 {
        BigRational::new(n, power)
    } else {
        BigRational::from_integer(n * power)
    })
}

fn dataset_wire(t: &ValueType, v: Json, depth: usize) -> Result<Json> {
    ensure!(depth <= 64, "value nesting limit exceeded");
    use ValueType as T;
    Ok(match t {
        T::Nat | T::Int | T::UInt8 | T::Fin(_) => {
            let s = match v {
                Json::String(s) => s,
                Json::Number(n) if n.is_i64() || n.is_u64() => n.to_string(),
                _ => bail!("integer JSON requires decimal string or exact integer token"),
            };
            decimal(&s)?;
            json!({"tag":"int","value":s})
        }
        T::Rat => {
            let s = match v {
                Json::String(s) => s,
                Json::Number(n) if n.is_i64() || n.is_u64() => n.to_string(),
                _ => bail!("Rat JSON requires exact textual rational"),
            };
            let r = exact_rational(&s)?;
            wire(&RawValue::Rat(r), true)
        }
        T::Float => {
            let n = v
                .as_f64()
                .ok_or_else(|| anyhow::anyhow!("Float JSON requires a number"))?;
            wire(&RawValue::Float(FiniteFloat::new(n)?), true)
        }
        T::Bool => {
            json!({"tag":"bool","value":v.as_bool().ok_or_else(||anyhow::anyhow!("Bool JSON requires boolean"))?})
        }
        T::String | T::Char => {
            json!({"tag":if matches!(t,T::Char){"char"}else{"string"},"value":v.as_str().ok_or_else(||anyhow::anyhow!("string required"))?})
        }
        T::Unit => {
            ensure!(
                v.is_null() || v.as_array().is_some_and(Vec::is_empty),
                "Unit requires null or empty array"
            );
            json!({"tag":"unit"})
        }
        T::Option(inner) => {
            let Json::Object(mut o) = v else {
                bail!("Option JSON requires canonical some/none object")
            };
            ensure!(o.len() == 1, "Option requires exactly one tag");
            if let Some(n) = o.remove("none") {
                ensure!(n.is_null(), "none payload must be null");
                json!({"tag":"none"})
            } else if let Some(s) = o.remove("some") {
                json!({"tag":"some","value":dataset_wire(inner,s,depth+1)?})
            } else {
                bail!("Option requires some/none")
            }
        }
        T::List(inner) | T::Array(inner) => {
            let Json::Array(a) = v else {
                bail!("collection requires array")
            };
            json!({"tag":"list","items":a.into_iter().map(|v|dataset_wire(inner,v,depth+1)).collect::<Result<Vec<_>>>()?})
        }
        T::Product(a, b) => {
            let Json::Array(mut p) = v else {
                bail!("product requires array")
            };
            ensure!(p.len() == 2, "product requires two items");
            let y = p.pop().unwrap();
            let x = p.pop().unwrap();
            json!({"tag":"tuple","items":[dataset_wire(a,x,depth+1)?,dataset_wire(b,y,depth+1)?]})
        }
        T::HashMap(k, tv) => {
            let entries = match v {
                Json::Array(a) => a,
                Json::Object(o) if matches!(**k, T::String) => {
                    o.into_iter().map(|(k, v)| json!([k, v])).collect()
                }
                _ => bail!("HashMap JSON requires entry pairs (or object for String keys)"),
            };
            let entries = entries
                .into_iter()
                .map(|p| {
                    let Json::Array(mut p) = p else {
                        bail!("map entry requires pair")
                    };
                    ensure!(p.len() == 2, "map entry requires pair");
                    let y = p.pop().unwrap();
                    let x = p.pop().unwrap();
                    Ok(json!([
                        dataset_wire(k, x, depth + 1)?,
                        dataset_wire(tv, y, depth + 1)?
                    ]))
                })
                .collect::<Result<Vec<_>>>()?;
            json!({"tag":"dict","entries":entries})
        }
    })
}

fn decode_raw(value: Json, depth: usize) -> Result<RawValue> {
    ensure!(depth <= 64, "value nesting limit exceeded");
    let tag = value
        .get("tag")
        .and_then(Json::as_str)
        .unwrap_or("")
        .to_owned();
    use RawValue as R;
    match tag.as_str() {
        "int" | "nat" | "uint8" | "fin" => {
            let object = fields(value, &["tag", "value"])?;
            let number = integer(&object)?;
            match tag.as_str() {
                "int" => Ok(R::Int(number)),
                "nat" => Ok(R::Nat(number.try_into()?)),
                "fin" => Ok(R::Fin(number.try_into()?)),
                "uint8" => Ok(R::UInt8(number.try_into()?)),
                _ => unreachable!(),
            }
        }
        "rat" => {
            let object = fields(value, &["tag", "numerator", "denominator"])?;
            let numerator = decimal(text(&object, "numerator")?)?;
            let denominator = decimal(text(&object, "denominator")?)?;
            ensure!(!denominator.is_zero(), "zero rational denominator");
            Ok(R::Rat(BigRational::new(numerator, denominator)))
        }
        "float" => {
            let object = fields(value, &["tag", "bits"])?;
            let bits = text(&object, "bits")?;
            ensure!(
                bits.len() == 16 && bits.bytes().all(|c| c.is_ascii_hexdigit()),
                "float bits require sixteen hexadecimal digits"
            );
            Ok(R::Float(FiniteFloat::new(f64::from_bits(
                u64::from_str_radix(bits, 16)?,
            ))?))
        }
        "bool" => {
            let object = fields(value, &["tag", "value"])?;
            Ok(R::Bool(
                object["value"]
                    .as_bool()
                    .ok_or_else(|| anyhow::anyhow!("Bool requires boolean"))?,
            ))
        }
        "char" | "string" => {
            let object = fields(value, &["tag", "value"])?;
            let text = text(&object, "value")?;
            if tag == "char" {
                let mut chars = text.chars();
                let character = chars.next().ok_or_else(|| anyhow::anyhow!("empty Char"))?;
                ensure!(chars.next().is_none(), "Char requires one Unicode scalar");
                Ok(R::Char(character))
            } else {
                Ok(R::String(text.to_owned()))
            }
        }
        "unit" => {
            fields(value, &["tag"])?;
            Ok(R::Unit)
        }
        "none" => {
            fields(value, &["tag"])?;
            Ok(R::Option(None))
        }
        "some" => {
            let mut object = fields(value, &["tag", "value"])?;
            Ok(R::Option(Some(Box::new(decode_raw(
                object.remove("value").unwrap(),
                depth + 1,
            )?))))
        }
        "list" | "array" => {
            let mut object = fields(value, &["tag", "items"])?;
            let Json::Array(items) = object.remove("items").unwrap() else {
                bail!("items must be an array")
            };
            let values = items
                .into_iter()
                .map(|item| decode_raw(item, depth + 1))
                .collect::<Result<_>>()?;
            Ok(if tag == "list" {
                R::List(values)
            } else {
                R::Array(values)
            })
        }
        "tuple" => {
            let mut object = fields(value, &["tag", "items"])?;
            let Json::Array(mut items) = object.remove("items").unwrap() else {
                bail!("items must be an array")
            };
            ensure!(items.len() == 2, "product requires two items");
            let right = decode_raw(items.pop().unwrap(), depth + 1)?;
            let left = decode_raw(items.pop().unwrap(), depth + 1)?;
            Ok(R::Product(Box::new(left), Box::new(right)))
        }
        "dict" => {
            let mut object = fields(value, &["tag", "entries"])?;
            let Json::Array(entries) = object.remove("entries").unwrap() else {
                bail!("entries must be an array")
            };
            let values = entries
                .into_iter()
                .map(|entry| {
                    let Json::Array(mut pair) = entry else {
                        bail!("map entry requires pair")
                    };
                    ensure!(pair.len() == 2, "map entry requires pair");
                    let value = decode_raw(pair.pop().unwrap(), depth + 1)?;
                    let key = decode_raw(pair.pop().unwrap(), depth + 1)?;
                    Ok((key, value))
                })
                .collect::<Result<_>>()?;
            Ok(R::HashMap(values))
        }
        _ => bail!("unknown RawValue wire tag: {tag}"),
    }
}

impl<'de> Deserialize<'de> for RawValue {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        decode_raw(Json::deserialize(deserializer)?, 0).map_err(serde::de::Error::custom)
    }
}

impl Serialize for TypedValue {
    fn serialize<S: Serializer>(&self, s: S) -> std::result::Result<S::Ok, S::Error> {
        json!({"type":self.value_type.to_lean(),"value":self.to_python()}).serialize(s)
    }
}
impl<'de> Deserialize<'de> for TypedValue {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        let v = Json::deserialize(d)?;
        (|| -> Result<Self> {
            let mut o = fields(v, &["type", "value"])?;
            let t = ValueType::parse(text(&o, "type")?)?;
            Self::from_python(&t, o.remove("value").unwrap())
        })()
        .map_err(serde::de::Error::custom)
    }
}
impl Serialize for RawValue {
    fn serialize<S: Serializer>(&self, s: S) -> std::result::Result<S::Ok, S::Error> {
        wire(self, false).serialize(s)
    }
}
