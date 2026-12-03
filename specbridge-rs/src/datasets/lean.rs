//! Small, conservative Lean source reader. This is not a Lean parser or type checker.
//! Offsets refer to UTF-8 bytes; comments/strings are masked before locating code.
use anyhow::{Context, Result, bail, ensure};
use std::collections::HashMap;
use std::ops::Range;

pub(super) struct Lexed {
    pub code: String,
    pub line_comments: Vec<Range<usize>>,
    pub literal_spans: Vec<Range<usize>>,
    pub block_comments: Vec<Range<usize>>,
}

pub(super) fn lex(source: &str) -> Result<Lexed> {
    let bytes = source.as_bytes();
    let mut code = bytes.to_vec();
    let mut lines = Vec::new();
    let mut blocks = Vec::new();
    let mut literals = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let start = i;
        if bytes[i..].starts_with(b"--") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            lines.push(start..i);
        } else if bytes[i..].starts_with(b"/-") {
            i += 2;
            let mut depth = 1;
            while i < bytes.len() && depth > 0 {
                if bytes[i..].starts_with(b"/-") {
                    depth += 1;
                    i += 2;
                } else if bytes[i..].starts_with(b"-/") {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            ensure!(depth == 0, "unterminated Lean block comment");
            blocks.push(start..i);
        } else if bytes[i] == b'"' {
            i += 1;
            loop {
                ensure!(i < bytes.len(), "unterminated Lean string");
                if bytes[i] == b'\\' {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            literals.push(start..i);
        } else if bytes[i] == b'\''
            && (i == 0
                || !source[..i]
                    .chars()
                    .next_back()
                    .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '\''))
        {
            // Apostrophes inside Lean identifiers are not character delimiters.
            let tail = &source[i + 1..];
            let n = if tail.starts_with('\\') {
                tail.find('\'').map(|n| n + 2)
            } else {
                tail.chars().next().and_then(|c| {
                    tail[c.len_utf8()..]
                        .starts_with('\'')
                        .then_some(c.len_utf8() + 2)
                })
            };
            if let Some(n) = n {
                i += n;
                literals.push(start..i);
            } else {
                i += 1;
                continue;
            }
        } else {
            i += 1;
            continue;
        }
        ensure!(i <= bytes.len(), "unterminated Lean escape");
        for byte in &mut code[start..i] {
            if *byte != b'\n' && *byte != b'\r' {
                *byte = b' ';
            }
        }
    }
    Ok(Lexed {
        code: String::from_utf8(code)?,
        line_comments: lines,
        block_comments: blocks,
        literal_spans: literals,
    })
}

pub(super) fn sections<'a>(source: &'a str, lexed: &Lexed) -> Result<HashMap<String, &'a str>> {
    let mut sections = HashMap::new();
    let mut active: Option<(String, usize)> = None;
    for range in &lexed.line_comments {
        let comment = source[range.clone()].trim_start_matches('-').trim();
        // Five pinned Original CLEVER files accidentally double-comment the
        // problem_spec end marker. Admit only that exact observed spelling;
        // arbitrary commented section markers remain ordinary comments.
        let comment = if active
            .as_ref()
            .is_some_and(|(name, _)| name == "problem_spec")
            && comment == "-- end_def problem_spec"
        {
            "end_def problem_spec"
        } else {
            comment
        };
        let words: Vec<_> = comment.split_whitespace().collect();
        if !matches!(words.first(), Some(&"start_def" | &"end_def")) {
            continue;
        }
        ensure!(words.len() == 2, "malformed CLEVER section marker");
        if words[0] == "start_def" {
            ensure!(active.is_none(), "nested CLEVER sections");
            active = Some((words[1].into(), range.end));
        } else {
            let (name, start) = active.take().context("unmatched CLEVER end marker")?;
            ensure!(name == words[1], "mismatched CLEVER section markers");
            ensure!(
                sections
                    .insert(name, source[start..range.start].trim())
                    .is_none(),
                "duplicate CLEVER section"
            );
        }
    }
    ensure!(active.is_none(), "unterminated CLEVER section");
    Ok(sections)
}

pub(super) fn required<'a>(sections: &HashMap<String, &'a str>, key: &str) -> Result<&'a str> {
    sections
        .get(key)
        .copied()
        .with_context(|| format!("missing CLEVER section {key}"))
}

/// Namespace ranges exclude their opening/closing commands. Named ends only;
/// unfamiliar scope syntax is rejected rather than guessing at ownership.
pub(super) fn namespaces(code: &str) -> Result<HashMap<String, Vec<Range<usize>>>> {
    let mut stack: Vec<(String, usize)> = Vec::new();
    let mut found: HashMap<String, Vec<Range<usize>>> = HashMap::new();
    let mut offset = 0;
    for line in code.split_inclusive('\n') {
        let words: Vec<_> = line.split_whitespace().collect();
        match words.first().copied() {
            Some("namespace") => {
                ensure!(words.len() == 2, "unsupported namespace command");
                stack.push((words[1].into(), offset + line.len()));
            }
            Some("end") => {
                ensure!(words.len() == 2, "unsupported unnamed end command");
                let (name, start) = stack.pop().context("unmatched namespace end")?;
                ensure!(name == words[1], "namespace end mismatch");
                let path = stack
                    .iter()
                    .map(|(name, _)| name.as_str())
                    .chain([name.as_str()])
                    .collect::<Vec<_>>()
                    .join(".");
                found.entry(path).or_default().push(start..offset);
            }
            Some("section") => bail!("unsupported Lean section scope"),
            _ => {}
        }
        offset += line.len();
    }
    ensure!(stack.is_empty(), "unclosed Lean namespace");
    Ok(found)
}

#[derive(Debug)]
pub(super) struct Declaration {
    pub header: String,
    pub binders: Vec<(String, String)>,
    pub output: Option<String>,
    pub separator: usize,
}

fn ident(value: &str) -> bool {
    let mut chars = value.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
}

/// Read a declaration header, stopping at a balanced top-level := or equation |.
/// Bodies and comments never enter header output. Only explicit typed binders.
pub(super) fn declaration(source: &str, name: &str) -> Result<Declaration> {
    let lexed = lex(source)?;
    let masked = &lexed.code;
    let mut starts = Vec::new();
    let mut offset = 0;
    for line in masked.split_inclusive('\n') {
        let stripped = line.trim_start();
        let def = stripped.strip_prefix("noncomputable ").unwrap_or(stripped);
        if let Some(rest) = def.strip_prefix("def ") {
            if rest.strip_prefix(name).is_some_and(|tail| {
                tail.starts_with(char::is_whitespace)
                    || tail.starts_with('(')
                    || tail.starts_with(':')
            }) {
                starts.push(offset + line.len() - def.len());
            }
        }
        offset += line.len();
    }
    ensure!(starts.len() == 1, "expected exactly one def {name}");
    let start = starts[0];
    let mut pos = start + 4 + name.len();
    let mut binders = Vec::new();
    while {
        pos = skip_space(masked, pos);
        masked.as_bytes().get(pos) == Some(&b'(')
    } {
        let end = balanced_end(masked, pos)?;
        let binder = &masked[pos + 1..end - 1];
        let (names, typ) = binder.split_once(':').context("untyped Lean binder")?;
        ensure!(!typ.trim().is_empty(), "empty binder type");
        for name in names.split_whitespace() {
            ensure!(ident(name), "unsupported binder name");
            ensure!(
                !binders.iter().any(|(prior, _)| prior == name),
                "duplicate binder name"
            );
            binders.push((name.into(), typ.trim().into()));
        }
        ensure!(!names.trim().is_empty(), "empty binder names");
        pos = end;
    }
    let type_start = if masked[pos..].starts_with(":=") {
        None
    } else {
        ensure!(
            masked[pos..].starts_with(':'),
            "missing explicit Lean return type"
        );
        pos += 1;
        Some(pos)
    };
    let mut stack = Vec::new();
    let mut separator = None;
    for (relative, ch) in masked[pos..].char_indices() {
        let index = pos + relative;
        if stack.is_empty() && (masked[index..].starts_with(":=") || ch == '|') {
            separator = Some(index);
            break;
        }
        match ch {
            '(' | '[' | '{' => stack.push(ch),
            ')' | ']' | '}' => ensure!(stack.pop() == Some(matching(ch)), "unbalanced Lean header"),
            _ => {}
        }
    }
    let separator = separator.context("missing Lean definition body separator")?;
    ensure!(
        !lexed
            .literal_spans
            .iter()
            .any(|span| span.start < separator && span.end > start),
        "unsupported literal in Lean declaration header"
    );
    let output = type_start.map(|start| masked[start..separator].trim().to_owned());
    ensure!(
        output.as_ref().is_none_or(|typ| !typ.is_empty()),
        "empty Lean return type"
    );
    // Return only masked code: even comments placed inside a header cannot carry gold.
    let line_start = masked[..start].rfind('\n').map_or(0, |index| index + 1);
    let header_start = if masked[line_start..start].trim() == "noncomputable" {
        line_start
    } else {
        start
    };
    let header = masked[header_start..separator].trim().to_owned();
    ensure!(!header.contains('\"'), "unsupported string in Lean header");
    Ok(Declaration {
        header,
        binders,
        output,
        separator,
    })
}

fn skip_space(code: &str, mut pos: usize) -> usize {
    while code
        .as_bytes()
        .get(pos)
        .is_some_and(u8::is_ascii_whitespace)
    {
        pos += 1;
    }
    pos
}

fn matching(close: char) -> char {
    match close {
        ')' => '(',
        ']' => '[',
        '}' => '{',
        _ => unreachable!(),
    }
}

fn balanced_end(code: &str, start: usize) -> Result<usize> {
    let mut stack = Vec::new();
    for (index, ch) in code[start..].char_indices() {
        match ch {
            '(' | '[' | '{' => stack.push(ch),
            ')' | ']' | '}' => {
                ensure!(stack.pop() == Some(matching(ch)), "unbalanced Lean binder");
                if stack.is_empty() {
                    return Ok(start + index + ch.len_utf8());
                }
            }
            _ => {}
        }
    }
    bail!("unterminated Lean binder")
}

/// The public reader shares the interop registry and executable value fragment.
pub(super) type Type = crate::interop::LeanType;

pub(super) fn parse_type(source: &str) -> Result<Type> {
    let typ = Type::parse(source)?;
    typ.validate()?;
    Ok(typ)
}

fn protected_name(name: &str) -> bool {
    matches!(
        name.rsplit('.').next().unwrap_or(name),
        "Nat"
            | "Int"
            | "Rat"
            | "Float"
            | "UInt8"
            | "Bool"
            | "Char"
            | "String"
            | "Unit"
            | "Prop"
            | "Type"
            | "List"
            | "Array"
            | "Option"
            | "Prod"
            | "Set"
            | "Subtype"
            | "Fin"
            | "Map"
            | "HashMap"
            | "Std.HashMap"
            | "ℕ"
            | "ℤ"
            | "ℚ"
            | "true"
            | "false"
            | "none"
            | "some"
            | "True"
            | "False"
            | "Exists"
            | "And"
            | "Or"
            | "Not"
            | "Eq"
            | "nil"
            | "cons"
            | "mk"
            | "zero"
            | "succ"
    )
}

fn check_binders(declaration: &Declaration) -> Result<()> {
    for (name, _) in &declaration.binders {
        ensure!(
            !protected_name(name),
            "binder shadows registered type or constructor: {name}"
        );
    }
    Ok(())
}

fn value_type(source: &str) -> Result<Type> {
    let typ = parse_type(source)?;
    // Normalize codec aliases (Prod/product and HashMap/Std.HashMap) before comparison.
    function_value_type(&typ)
}

pub(super) fn function_type(declaration: &Declaration) -> Result<Type> {
    check_binders(declaration)?;
    let mut typ = value_type(
        declaration
            .output
            .as_deref()
            .context("missing implementation return type")?,
    )?;
    for (_, input) in declaration.binders.iter().rev() {
        typ = Type::Arrow {
            left: Box::new(value_type(input)?),
            right: Box::new(typ),
        };
    }
    typ.validate()?;
    Ok(typ)
}

fn function_value_type(typ: &Type) -> Result<Type> {
    match typ {
        Type::Arrow { left, right } => Ok(Type::Arrow {
            left: Box::new(function_value_type(left)?),
            right: Box::new(function_value_type(right)?),
        }),
        _ => Ok(crate::interop::ValueType::try_from(typ)?.to_ast()),
    }
}

pub(super) fn check_contract(implementation: &Declaration, spec: &Declaration) -> Result<()> {
    check_binders(spec)?;
    ensure!(
        spec.output.as_deref().map(parse_type).transpose()?
            == Some(Type::Name {
                name: "Prop".into()
            }),
        "specification result must be Prop"
    );
    let (_, contract) = spec
        .binders
        .first()
        .context("missing specification function binder")?;
    let expected = function_value_type(&parse_type(contract)?)?;
    ensure!(
        function_type(implementation)? == expected,
        "implementation/specification type mismatch"
    );
    let mut rest = &expected;
    for (_, input) in &spec.binders[1..] {
        let Type::Arrow { left, right } = rest else {
            bail!("specification input arity mismatch");
        };
        ensure!(
            **left == value_type(input)?,
            "specification input type mismatch"
        );
        rest = right;
    }
    ensure!(
        !matches!(rest, Type::Arrow { .. }),
        "specification input arity mismatch"
    );
    Ok(())
}

/// Legacy source bodies use local lets followed by a column-zero quantifier.
/// This recognizes only an outer proposition, not arbitrary inferred Lean terms.
pub(super) fn legacy_proposition(source: &str, declaration: &Declaration) -> Result<()> {
    let lexed = lex(source)?;
    let body = lexed.code[declaration.separator..]
        .strip_prefix(":=")
        .context("unsupported legacy spec separator")?
        .trim();
    if matches!(body, "True" | "False") {
        return Ok(());
    }
    let candidate = if body.starts_with(['∃', '∀']) {
        Some(body)
    } else if body.starts_with("let ") {
        body.lines()
            .scan(0usize, |offset, line| {
                let start = *offset;
                *offset += line.len() + 1;
                Some((start, line))
            })
            .filter(|(_, line)| line.starts_with(['∃', '∀']))
            .map(|(start, _)| &body[start..])
            .last()
    } else {
        None
    }
    .context("legacy specification result is not a recognized proposition")?;
    let mut depth = 0usize;
    for ch in candidate.chars() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth = depth
                    .checked_sub(1)
                    .context("unbalanced legacy proposition")?
            }
            ';' if depth == 0 => bail!("legacy quantifier is not the final expression"),
            _ => {}
        }
    }
    ensure!(
        depth == 0 && candidate.contains(','),
        "unsupported legacy proposition"
    );
    Ok(())
}

/// Check only environments visible to the selected declarations. Ordinary helper
/// definitions are private and may remain, but cannot redefine registered names.
pub(super) fn audit_environment(code: &str, targets: &[&str]) -> Result<()> {
    let mut stack = Vec::new();
    let mut pending_declaration = false;
    for line in code.lines() {
        let line = if let Some(rest) = line.trim_start().strip_prefix("@[simp]") {
            rest
        } else {
            line
        };
        let mut words = line.split_whitespace();
        let Some(mut command) = words.next() else {
            continue;
        };
        if command == "namespace" {
            let name = words.next().context("missing namespace name")?;
            stack.push(name);
            continue;
        }
        if command == "end" {
            stack.pop();
            continue;
        }
        let path = stack.join(".");
        let visible = targets.iter().any(|target| {
            path.is_empty() || *target == path || target.starts_with(&format!("{path}."))
        });
        // Global declarations and notation may escape a sibling namespace.
        // `open` and variables are scoped, so proof-only uses remain private.
        ensure!(
            !matches!(
                command,
                "notation"
                    | "infix"
                    | "infixl"
                    | "infixr"
                    | "prefix"
                    | "postfix"
                    | "macro"
                    | "macro_rules"
                    | "syntax"
                    | "elab"
                    | "elab_rules"
                    | "initialize"
                    | "builtin_initialize"
                    | "register_option"
                    | "run_cmd"
                    | "declare_syntax_cat"
            ),
            "unsupported global Lean environment command: {command}"
        );
        ensure!(
            !visible
                || !matches!(
                    command,
                    "section"
                        | "open"
                        | "export"
                        | "local"
                        | "scoped"
                        | "notation"
                        | "infix"
                        | "infixl"
                        | "infixr"
                        | "prefix"
                        | "postfix"
                        | "variable"
                        | "variables"
                        | "universe"
                        | "universes"
                        | "include"
                        | "omit"
                        | "attribute"
                        | "set_option"
                        | "macro"
                        | "syntax"
                        | "elab"
                        | "declare_syntax_cat"
                ),
            "unsupported Lean environment command: {command}"
        );
        while matches!(
            command,
            "noncomputable" | "private" | "protected" | "unsafe" | "partial"
        ) {
            command = words.next().context("incomplete declaration modifier")?;
        }
        if matches!(
            command,
            "def"
                | "abbrev"
                | "axiom"
                | "opaque"
                | "constant"
                | "theorem"
                | "lemma"
                | "inductive"
                | "structure"
                | "class"
        ) {
            if let Some(name) = words.next() {
                let name = name.strip_prefix("_root_.").unwrap_or(name);
                let name = name.split([':', '(', '{', '[']).next().unwrap_or(name);
                ensure!(
                    !protected_name(name) && !name.contains('«'),
                    "local declaration rebinds registered type or constructor: {name}"
                );
            } else {
                pending_declaration = true;
            }
        } else if pending_declaration {
            let name = command.strip_prefix("_root_.").unwrap_or(command);
            let name = name.split([':', '(', '{', '[']).next().unwrap_or(name);
            ensure!(
                !protected_name(name) && !name.contains('«'),
                "local declaration rebinds registered type or constructor: {name}"
            );
            pending_declaration = false;
        }
        ensure!(
            !visible || (!command.starts_with('@') && !command.contains('«')),
            "unsupported Lean command syntax"
        );
    }
    Ok(())
}

/// Remove nested namespaces while preserving source bytes and literal spans for
/// the declaration lexer. A nested decoy cannot supply a direct target symbol.
pub(super) fn direct_namespace(source: &str) -> Result<String> {
    let lexed = lex(source)?;
    let mut result = source.as_bytes().to_vec();
    let mut depth = 0usize;
    let mut offset = 0;
    for line in lexed.code.split_inclusive('\n') {
        let command = line.split_whitespace().next();
        let nested = depth > 0 || command == Some("namespace");
        if command == Some("namespace") {
            depth += 1;
        }
        if command == Some("end") {
            depth = depth.checked_sub(1).context("unexpected namespace end")?;
        }
        if nested {
            for byte in &mut result[offset..offset + line.len()] {
                if !matches!(*byte, b'\n' | b'\r') {
                    *byte = b' ';
                }
            }
        }
        offset += line.len();
    }
    ensure!(depth == 0, "unclosed nested namespace");
    Ok(String::from_utf8(result)?)
}
