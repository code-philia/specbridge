//! Data-only Lean literals. No elaborator, evaluator, or arbitrary expressions.
//! Limits apply to both parsing and printing, including syntactic parentheses.
//! `some` payloads must be parenthesized; maps use `HashMap.ofList` entry lists.
//! Decimal and fractional rationals are exact. Exponent notation and comments
//! are intentionally outside this literal grammar.
use crate::interop::numbers::{BigInt, BigRational, BigUint, FiniteFloat};
use crate::interop::types::ValueType;
use anyhow::{Result, bail, ensure};
use num_traits::{One, Zero};

pub const MAX_LITERAL_BYTES: usize = 1_048_576;
pub const MAX_LITERAL_DEPTH: usize = 64;

use crate::interop::value::{RawValue as Literal, TypedValue};

struct Parser<'a> {
    input: &'a str,
    pos: usize,
}
impl Parser<'_> {
    fn space(&mut self) {
        while let Some(c) = self.input[self.pos..].chars().next() {
            if !c.is_ascii_whitespace() {
                break;
            }
            self.pos += c.len_utf8();
        }
    }
    fn take(&mut self, s: &str) -> bool {
        self.space();
        if self.input[self.pos..].starts_with(s) {
            self.pos += s.len();
            true
        } else {
            false
        }
    }
    fn expect(&mut self, s: &str) -> Result<()> {
        ensure!(self.take(s), "expected {s:?} at byte {}", self.pos);
        Ok(())
    }
    fn word(&mut self, s: &str) -> bool {
        self.space();
        let tail = &self.input[self.pos..];
        if !tail.starts_with(s) {
            return false;
        }
        if tail[s.len()..]
            .starts_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.'))
        {
            return false;
        }
        self.pos += s.len();
        true
    }
    fn quoted(&mut self, quote: char) -> Result<String> {
        self.expect(if quote == '"' { "\"" } else { "'" })?;
        let mut out = String::new();
        loop {
            let c = self.input[self.pos..]
                .chars()
                .next()
                .ok_or_else(|| anyhow::anyhow!("unterminated literal"))?;
            self.pos += c.len_utf8();
            if c == quote {
                break;
            }
            if c != '\\' {
                ensure!(!c.is_control(), "raw control character in literal");
                out.push(c);
                continue;
            }
            let escape = self.input[self.pos..]
                .chars()
                .next()
                .ok_or_else(|| anyhow::anyhow!("truncated escape"))?;
            self.pos += escape.len_utf8();
            out.push(match escape {
                '\\' => '\\',
                '"' => '"',
                '\'' => '\'',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                'x' | 'u' => {
                    let width = if escape == 'x' { 2 } else { 4 };
                    let end = self.pos + width;
                    let digits = self
                        .input
                        .get(self.pos..end)
                        .ok_or_else(|| anyhow::anyhow!("truncated hex escape"))?;
                    ensure!(
                        digits.bytes().all(|b| b.is_ascii_hexdigit()),
                        "invalid hex escape"
                    );
                    let code = u32::from_str_radix(digits, 16)?;
                    self.pos = end;
                    char::from_u32(code)
                        .ok_or_else(|| anyhow::anyhow!("escape is not a Unicode scalar"))?
                }
                _ => bail!("unsupported escape"),
            });
        }
        Ok(out)
    }
    fn number(&mut self) -> Result<&str> {
        self.space();
        let start = self.pos;
        if self.input[self.pos..].starts_with('-') {
            self.pos += 1;
        }
        let digits = self.pos;
        while self
            .input
            .as_bytes()
            .get(self.pos)
            .is_some_and(u8::is_ascii_digit)
        {
            self.pos += 1;
        }
        ensure!(
            self.pos > digits,
            "expected decimal digits at byte {digits}"
        );
        if self.input.as_bytes().get(self.pos) == Some(&b'.') {
            self.pos += 1;
            let fraction = self.pos;
            while self
                .input
                .as_bytes()
                .get(self.pos)
                .is_some_and(u8::is_ascii_digit)
            {
                self.pos += 1;
            }
            ensure!(
                self.pos > fraction,
                "decimal point requires fractional digits"
            );
        }
        Ok(&self.input[start..self.pos])
    }
    fn annotation(&mut self, typ: &ValueType) -> Result<()> {
        // A type annotation ends at the enclosing literal's ')', respecting type parentheses.
        self.space();
        let start = self.pos;
        let mut nesting = 0usize;
        while let Some(c) = self.input[self.pos..].chars().next() {
            if c == ')' && nesting == 0 {
                break;
            }
            if c == '(' {
                nesting += 1;
                ensure!(nesting <= MAX_LITERAL_DEPTH, "annotation too deep");
            }
            if c == ')' {
                nesting -= 1;
            }
            self.pos += c.len_utf8();
        }
        ensure!(
            ValueType::parse(self.input[start..self.pos].trim())? == *typ,
            "literal type annotation mismatch"
        );
        Ok(())
    }
    fn sequence(&mut self, typ: &ValueType, depth: usize) -> Result<Vec<Literal>> {
        let mut values = Vec::new();
        if self.take("]") {
            return Ok(values);
        }
        loop {
            values.push(self.value(typ, depth + 1)?);
            if self.take("]") {
                return Ok(values);
            }
            self.expect(",")?;
        }
    }
    // Classify a product's own parentheses without speculative parsing. This
    // also permits grouped and annotated products, and ignores quoted commas.
    fn product_paren(&self) -> bool {
        let mut nesting = 0usize;
        let mut quote = None;
        let mut escaped = false;
        for c in self.input[self.pos..].chars() {
            if let Some(delimiter) = quote {
                if escaped {
                    escaped = false;
                } else if c == '\\' {
                    escaped = true;
                } else if c == delimiter {
                    quote = None;
                }
                continue;
            }
            match c {
                '\'' | '"' => quote = Some(c),
                '(' | '[' => nesting += 1,
                ')' | ']' => {
                    if nesting == 0 {
                        return false;
                    }
                    nesting -= 1;
                    if nesting == 0 {
                        return false;
                    }
                }
                ',' if nesting == 1 => return true,
                _ => (),
            }
        }
        false
    }
    fn value(&mut self, typ: &ValueType, depth: usize) -> Result<Literal> {
        ensure!(depth <= MAX_LITERAL_DEPTH, "literal depth limit exceeded");
        self.space();
        // Parentheses are grouping except for products and Unit. An optional
        // annotation is accepted only after a complete, typed data literal.
        let own_parens = match typ {
            ValueType::Product(..) => self.product_paren(),
            ValueType::Unit => self.input[self.pos..]
                .strip_prefix('(')
                .is_some_and(|tail| {
                    tail.trim_start_matches(|c: char| c.is_ascii_whitespace())
                        .starts_with(')')
                }),
            _ => false,
        };
        if !own_parens && self.take("(") {
            let value = self.value(typ, depth + 1)?;
            if self.take(":") {
                self.annotation(typ)?;
            }
            self.expect(")")?;
            return Ok(value);
        }
        Ok(match typ {
            ValueType::Bool => {
                if self.word("true") {
                    Literal::Bool(true)
                } else {
                    ensure!(self.word("false"), "expected Bool literal");
                    Literal::Bool(false)
                }
            }
            ValueType::String => Literal::String(self.quoted('"')?),
            ValueType::Char => {
                let text = self.quoted('\'')?;
                let mut chars = text.chars();
                let c = chars.next().ok_or_else(|| anyhow::anyhow!("empty Char"))?;
                ensure!(chars.next().is_none(), "Char requires exactly one scalar");
                Literal::Char(c)
            }
            ValueType::Unit => {
                self.expect("(")?;
                self.expect(")")?;
                Literal::Unit
            }
            ValueType::Nat => Literal::Nat(self.number()?.parse()?),
            ValueType::Int => Literal::Int(self.number()?.parse()?),
            ValueType::UInt8 => Literal::UInt8(self.number()?.parse()?),
            ValueType::Fin(bound) => {
                let n: BigUint = self.number()?.parse()?;
                ensure!(&n < bound, "Fin value outside bound");
                Literal::Fin(n)
            }
            ValueType::Rat => {
                let token = self.number()?.to_owned();
                let mut n = decimal_rational(&token)?;
                if self.take("/") {
                    ensure!(!token.contains('.'), "fraction numerator must be integer");
                    let denominator: BigInt = self.number()?.parse()?;
                    ensure!(!denominator.is_zero(), "zero denominator");
                    n = BigRational::new(token.parse()?, denominator);
                }
                Literal::Rat(n)
            }
            ValueType::Float => Literal::Float(FiniteFloat::new(self.number()?.parse()?)?),
            ValueType::List(t) => {
                self.expect("[")?;
                Literal::List(self.sequence(t, depth)?)
            }
            ValueType::Array(t) => {
                self.expect("#[")?;
                Literal::Array(self.sequence(t, depth)?)
            }
            ValueType::Option(t) => {
                if self.word("none") {
                    Literal::Option(None)
                } else {
                    ensure!(self.word("some"), "expected some or none");
                    self.space();
                    ensure!(
                        self.input[self.pos..].starts_with('('),
                        "some payload must be parenthesized"
                    );
                    Literal::Option(Some(Box::new(self.value(t, depth + 1)?)))
                }
            }
            ValueType::Product(a, b) => {
                self.expect("(")?;
                let a = self.value(a, depth + 1)?;
                self.expect(",")?;
                let b = self.value(b, depth + 1)?;
                self.expect(")")?;
                Literal::Product(Box::new(a), Box::new(b))
            }
            ValueType::HashMap(k, v) => {
                ensure!(
                    self.word("Std.HashMap.ofList") || self.word("HashMap.ofList"),
                    "expected HashMap.ofList"
                );
                self.expect("[")?;
                let mut entries = Vec::new();
                let mut keys = std::collections::BTreeSet::new();
                if !self.take("]") {
                    loop {
                        self.expect("(")?;
                        let key = self.value(k, depth + 1)?;
                        self.expect(",")?;
                        let value = self.value(v, depth + 1)?;
                        self.expect(")")?;
                        ensure!(
                            keys.insert(serde_json::to_string(&key)?),
                            "duplicate HashMap key"
                        );
                        entries.push((key, value));
                        if self.take("]") {
                            break;
                        }
                        self.expect(",")?;
                    }
                }
                Literal::HashMap(entries)
            }
        })
    }
}

fn decimal_rational(token: &str) -> Result<BigRational> {
    if let Some((whole, fraction)) = token.split_once('.') {
        let numerator: BigInt = format!("{whole}{fraction}").parse()?;
        Ok(BigRational::new(
            numerator,
            BigInt::from(10u8).pow(fraction.len() as u32),
        ))
    } else {
        Ok(BigRational::from_integer(token.parse()?))
    }
}

fn parse(input: &str, typ: &ValueType) -> Result<Literal> {
    ensure!(
        input.len() <= MAX_LITERAL_BYTES,
        "literal byte limit exceeded"
    );
    let mut parser = Parser { input, pos: 0 };
    let result = parser.value(typ, 1)?;
    parser.space();
    ensure!(
        parser.pos == input.len(),
        "trailing tokens at byte {}",
        parser.pos
    );
    Ok(result)
}

fn quote(text: &str, delimiter: char) -> String {
    let mut out = String::new();
    out.push(delimiter);
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == delimiter => {
                out.push('\\');
                out.push(c);
            }
            c if c.is_control() && (c as u32) <= 255 => {
                out.push_str(&format!("\\x{:02x}", c as u32))
            }
            c => out.push(c),
        }
    }
    out.push(delimiter);
    out
}

/// Encode a validated Python-protocol value into the restricted Lean fragment.
pub fn python_to_lean(value: &TypedValue) -> Result<String> {
    let mut output = String::new();
    print(value.raw(), value.value_type(), 1, &mut output)?;
    ensure!(
        output.len() <= MAX_LITERAL_BYTES,
        "literal byte limit exceeded"
    );
    Ok(output)
}

/// Decode one complete data literal under an explicit executable type.
pub fn lean_to_value(input: &str, typ: ValueType) -> Result<TypedValue> {
    // Validate programmatically built types before descending into them.
    let mut pending = vec![(&typ, 1usize)];
    let mut nodes = 0usize;
    while let Some((node, depth)) = pending.pop() {
        nodes += 1;
        ensure!(
            depth <= MAX_LITERAL_DEPTH && nodes <= 4096,
            "value type resource limit exceeded"
        );
        match node {
            ValueType::List(t) | ValueType::Array(t) | ValueType::Option(t) => {
                pending.push((t, depth + 1))
            }
            ValueType::Product(a, b) | ValueType::HashMap(a, b) => {
                pending.push((a, depth + 1));
                pending.push((b, depth + 1));
            }
            _ => (),
        }
    }
    typ.check_limits(crate::interop::types::TypeLimits::default())?;
    typ.validate_codec()?;
    let raw = parse(input, &typ)?;
    TypedValue::new(typ, raw)
}

pub fn round_trip(value: &TypedValue) -> Result<TypedValue> {
    lean_to_value(&python_to_lean(value)?, value.value_type().clone())
}

fn print(value: &Literal, typ: &ValueType, depth: usize, out: &mut String) -> Result<()> {
    use std::fmt::Write;
    ensure!(depth <= MAX_LITERAL_DEPTH, "literal depth limit exceeded");
    match (value, typ) {
        (Literal::Nat(v), _) | (Literal::Fin(v), _) => write!(out, "{v}")?,
        (Literal::Int(v), _) => write!(out, "{v}")?,
        (Literal::UInt8(v), _) => write!(out, "{v}")?,
        (Literal::Rat(v), _) => {
            write!(out, "{}", v.numer())?;
            if !v.denom().is_one() {
                write!(out, "/{}", v.denom())?;
            }
        }
        (Literal::Float(v), _) => {
            // Rust's Display uses expanded decimal spelling, including subnormals.
            let text = v.get().to_string();
            out.push_str(&text);
            if !text.contains('.') {
                out.push_str(".0");
            }
        }
        (Literal::Bool(v), _) => out.push_str(if *v { "true" } else { "false" }),
        (Literal::Char(v), _) => out.push_str(&quote(&v.to_string(), '\'')),
        (Literal::String(v), _) => {
            ensure!(v.len() <= MAX_LITERAL_BYTES, "literal byte limit exceeded");
            out.push_str(&quote(v, '"'));
        }
        (Literal::Unit, _) => out.push_str("()"),
        (Literal::List(items), ValueType::List(t))
        | (Literal::Array(items), ValueType::Array(t)) => {
            out.push_str(if matches!(value, Literal::Array(_)) {
                "#["
            } else {
                "["
            });
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                print(item, t, depth + 1, out)?;
            }
            out.push(']');
        }
        (Literal::Option(None), _) => write!(out, "(none : {})", typ.to_lean())?,
        (Literal::Option(Some(item)), ValueType::Option(t)) => {
            out.push_str("some ");
            let group = !matches!(t.as_ref(), ValueType::Product(..) | ValueType::Unit);
            if group {
                out.push('(');
            }
            print(item, t, depth + 1, out)?;
            if group {
                out.push(')');
            }
        }
        (Literal::Product(a, b), ValueType::Product(ta, tb)) => {
            out.push('(');
            print(a, ta, depth + 1, out)?;
            out.push_str(", ");
            print(b, tb, depth + 1, out)?;
            out.push(')');
        }
        (Literal::HashMap(entries), ValueType::HashMap(k, v)) => {
            out.push_str("(Std.HashMap.ofList [");
            for (i, (key, value)) in entries.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push('(');
                print(key, k, depth + 1, out)?;
                out.push_str(", ");
                print(value, v, depth + 1, out)?;
                out.push(')');
            }
            write!(out, "] : {})", typ.to_lean())?;
        }
        _ => bail!("payload/type mismatch"),
    }
    ensure!(
        out.len() <= MAX_LITERAL_BYTES,
        "literal byte limit exceeded"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn decode(text: &str, typ: &str) -> TypedValue {
        lean_to_value(text, ValueType::parse(typ).unwrap()).unwrap()
    }
    fn rejects(text: &str, typ: &str) {
        assert!(
            lean_to_value(text, ValueType::parse(typ).unwrap()).is_err(),
            "accepted {text:?} as {typ}"
        );
    }
    #[test]
    fn legacy_python_examples_and_containers() {
        for (literal, typ, canonical) in [
            ("true", "Bool", "true"),
            ("-2", "Int", "-2"),
            ("2", "Nat", "2"),
            ("255", "UInt8", "255"),
            ("1/2", "Rat", "1/2"),
            (r#""a\\\"b""#, "String", r#""a\\\"b""#),
            ("[1, 2]", "List Int", "[1, 2]"),
            ("(none : Option Int)", "Option Int", "(none : Option Int)"),
            ("((1, true) : Int × Bool)", "Int × Bool", "(1, true)"),
            ("(() : Unit)", "Unit", "()"),
            ("(1, true)", "Int × Bool", "(1, true)"),
            ("#[1, -2]", "Array Int", "#[1, -2]"),
            ("some (1)", "Option Int", "some (1)"),
            ("()", "Unit", "()"),
        ] {
            let value = decode(literal, typ);
            assert_eq!(python_to_lean(&value).unwrap(), canonical);
            assert_eq!(round_trip(&value).unwrap(), value);
        }
    }
    #[test]
    fn exact_rationals_negative_values_and_fin() {
        assert_eq!(
            decode("-0.125", "Rat").raw(),
            &Literal::Rat(BigRational::new((-1).into(), 8.into()))
        );
        assert_eq!(
            decode("123456789012345678901234567890/3", "Rat").raw(),
            &Literal::Rat(BigRational::new(
                "123456789012345678901234567890".parse().unwrap(),
                3.into()
            ))
        );
        assert_eq!(python_to_lean(&decode("1/-3", "Rat")).unwrap(), "-1/3");
        assert_eq!(
            round_trip(&decode("2", "Fin 3")).unwrap(),
            decode("2", "Fin 3")
        );
        for (text, typ) in [
            ("3", "Fin 3"),
            ("0", "Fin 0"),
            ("-1", "Nat"),
            ("256", "UInt8"),
            ("1/0", "Rat"),
        ] {
            rejects(text, typ);
        }
    }
    #[test]
    fn nested_commas_options_and_maps() {
        for (text, typ) in [
            (
                r#"[("a,b", some ([1, -2])), ("x", none)]"#,
                "List (String × Option (List Int))",
            ),
            ("some (none : Option Int)", "Option (Option Int)"),
            ("some ()", "Option Unit"),
            ("some (1, false)", "Option (Int × Bool)"),
            (
                r#"(Std.HashMap.ofList [("a,b", some (1)), ("x", none)] : Std.HashMap String (Option Int))"#,
                "HashMap String (Option Int)",
            ),
            (
                "(Std.HashMap.ofList [] : Std.HashMap Nat Bool)",
                "HashMap Nat Bool",
            ),
        ] {
            let value = decode(text, typ);
            assert_eq!(round_trip(&value).unwrap(), value);
        }
        rejects("Std.HashMap.ofList [(1/2, 1), (2/4, 2)]", "HashMap Rat Int");
        rejects(
            "(Std.HashMap.ofList [] : Std.HashMap String Bool)",
            "HashMap Nat Bool",
        );
        rejects("[]", "HashMap Nat Bool");
    }
    #[test]
    fn escapes_all_controls_and_unicode() {
        let mut text: String = (0..=159).filter_map(char::from_u32).collect();
        text.push_str("'\"\\中文🦀\u{2028}\u{10ffff}");
        let value = TypedValue::new(ValueType::String, Literal::String(text.clone())).unwrap();
        assert_eq!(round_trip(&value).unwrap(), value);
        for c in text.chars() {
            let value = TypedValue::new(ValueType::Char, Literal::Char(c)).unwrap();
            assert_eq!(round_trip(&value).unwrap(), value);
        }
        for text in [
            r#""\0""#,
            r#""\uD800""#,
            r#""\x0""#,
            r#""\q""#,
            "'ab'",
            "''",
        ] {
            rejects(
                text,
                if text.starts_with('\'') {
                    "Char"
                } else {
                    "String"
                },
            );
        }
    }
    #[test]
    fn reject_code_trailing_tokens_and_truncation() {
        for (text, typ) in [
            ("by decide", "Bool"),
            ("true; false", "Bool"),
            ("true -- comment", "Bool"),
            ("let x := 1; x", "Nat"),
            ("1 + 2", "Int"),
            ("(1 : Int) garbage", "Int"),
            ("(1 : Nat)", "Int"),
            ("noneOther", "Option Int"),
            ("Option.some 1", "Option Int"),
            ("some some (1)", "Option (Option Int)"),
            ("some-1", "Option Int"),
            ("none (by sorry)", "Option Int"),
            ("[1,]", "List Int"),
            ("[1,,2]", "List Int"),
            ("NaN", "Float"),
            ("1e999", "Float"),
            ("1.2", "Int"),
        ] {
            rejects(text, typ);
        }
        let text = r#"(Std.HashMap.ofList [("a", some ([1, 2]))] : Std.HashMap String (Option (List Int)))"#;
        for (end, _) in text.char_indices().skip(1) {
            rejects(&text[..end], "HashMap String (Option (List Int))");
        }
        rejects(&format!("{}1{}", "(".repeat(65), ")".repeat(65)), "Int");
        rejects(&" ".repeat(MAX_LITERAL_BYTES + 1), "Int");
    }
    #[test]
    fn deterministic_roundtrip_properties() {
        // Reproducible generated properties without a new dev dependency.
        let mut state = 0x3a0c_82f9_1122_3344u64;
        for _ in 0..1000 {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            let integer = Literal::Int(BigInt::from(state as i64));
            let value = TypedValue::new(
                ValueType::List(Box::new(ValueType::Int)),
                Literal::List(vec![integer]),
            )
            .unwrap();
            assert_eq!(round_trip(&value).unwrap(), value);
            let rat = TypedValue::new(
                ValueType::Rat,
                Literal::Rat(BigRational::new(
                    BigInt::from(state as i64),
                    BigInt::from((state >> 32) + 1),
                )),
            )
            .unwrap();
            assert_eq!(round_trip(&rat).unwrap(), rat);
            let f = f64::from_bits(state);
            if f.is_finite() {
                let value = TypedValue::new(
                    ValueType::Float,
                    Literal::Float(FiniteFloat::new(f).unwrap()),
                )
                .unwrap();
                let restored = round_trip(&value).unwrap();
                let Literal::Float(restored) = restored.raw() else {
                    unreachable!()
                };
                assert_eq!(restored.get().to_bits(), f.to_bits());
            }
        }
        for f in [0.0, -0.0, f64::MAX, f64::MIN, f64::from_bits(1)] {
            let value = TypedValue::new(
                ValueType::Float,
                Literal::Float(FiniteFloat::new(f).unwrap()),
            )
            .unwrap();
            let restored = round_trip(&value).unwrap();
            let Literal::Float(restored) = restored.raw() else {
                unreachable!()
            };
            assert_eq!(restored.get().to_bits(), f.to_bits());
        }
    }
}
