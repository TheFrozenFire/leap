//! Preserve the export's object and number syntax before serde_json builds a
//! Value. Duplicate keys must not erase declarations or replace checked fields.
use crate::error::Error;
use std::borrow::Cow;

type Result<T> = std::result::Result<T, Error>;

// Format keys get a stack bit instead of allocating a set for every object.
// Unknown keys still receive decoded-string duplicate detection.
fn field_bit(key: &str) -> Option<u128> {
    const KEYS: &[&str] = &[
        "meta",
        "exporter",
        "lean",
        "format",
        "name",
        "version",
        "githash",
        "in",
        "str",
        "pre",
        "num",
        "i",
        "il",
        "succ",
        "param",
        "max",
        "imax",
        "ie",
        "bvar",
        "sort",
        "const",
        "us",
        "app",
        "fn",
        "arg",
        "lam",
        "forallE",
        "type",
        "body",
        "binderInfo",
        "letE",
        "value",
        "nondep",
        "proj",
        "typeName",
        "idx",
        "struct",
        "natVal",
        "strVal",
        "mdata",
        "expr",
        "axiom",
        "def",
        "opaque",
        "thm",
        "quot",
        "inductive",
        "levelParams",
        "isUnsafe",
        "all",
        "hints",
        "regular",
        "safety",
        "types",
        "ctors",
        "recs",
        "numParams",
        "numIndices",
        "numNested",
        "isRec",
        "isReflexive",
        "induct",
        "cidx",
        "numFields",
        "numMotives",
        "numMinors",
        "k",
        "rules",
        "ctor",
        "nfields",
        "rhs",
        "kind",
    ];
    KEYS.iter()
        .position(|&candidate| candidate == key)
        .map(|i| 1u128 << i)
}

fn whitespace(bytes: &[u8], cursor: &mut usize) {
    while bytes.get(*cursor).is_some_and(u8::is_ascii_whitespace) {
        *cursor += 1;
    }
}

fn string_end(bytes: &[u8], cursor: &mut usize) -> Result<()> {
    debug_assert_eq!(bytes.get(*cursor), Some(&b'"'));
    *cursor += 1;
    while let Some(&byte) = bytes.get(*cursor) {
        *cursor += 1;
        if byte == b'"' {
            return Ok(());
        }
        if byte == b'\\' {
            if *cursor == bytes.len() {
                break;
            }
            *cursor += 1;
        }
    }
    Err("unterminated JSON string".into())
}

fn value(text: &str, cursor: &mut usize, depth: usize) -> Result<()> {
    let bytes = text.as_bytes();
    whitespace(bytes, cursor);
    match bytes.get(*cursor).copied() {
        Some(b'{') => {
            if depth >= 128 {
                return Err("JSON nesting limit exceeded".into());
            }
            *cursor += 1;
            let mut known = 0u128;
            let mut unknown = Vec::<Cow<'_, str>>::new();
            whitespace(bytes, cursor);
            if bytes.get(*cursor) == Some(&b'}') {
                *cursor += 1;
                return Ok(());
            }
            loop {
                whitespace(bytes, cursor);
                if bytes.get(*cursor) != Some(&b'"') {
                    return Err("expected JSON object key".into());
                }
                let start = *cursor;
                string_end(bytes, cursor)?;
                let raw = &text[start..*cursor];
                let key = if raw.as_bytes().contains(&b'\\') {
                    Cow::Owned(serde_json::from_str::<String>(raw).map_err(|e| e.to_string())?)
                } else {
                    Cow::Borrowed(&raw[1..raw.len() - 1])
                };
                // arbitrary_precision uses this private map key internally for
                // genuine number tokens. A written object with that key must
                // not turn into a numeric export index during Value decoding.
                if key == "$serde_json::private::Number" {
                    return Err("private JSON number object is not an export number".into());
                }
                if let Some(bit) = field_bit(&key) {
                    if known & bit != 0 {
                        return Err(format!("duplicate JSON key {key}").into());
                    }
                    known |= bit;
                } else {
                    if unknown.iter().any(|previous| previous == &key) {
                        return Err(format!("duplicate JSON key {key}").into());
                    }
                    unknown.push(key);
                }
                whitespace(bytes, cursor);
                if bytes.get(*cursor) != Some(&b':') {
                    return Err("expected JSON key separator".into());
                }
                *cursor += 1;
                value(text, cursor, depth + 1)?;
                whitespace(bytes, cursor);
                match bytes.get(*cursor) {
                    Some(b'}') => {
                        *cursor += 1;
                        return Ok(());
                    }
                    Some(b',') => *cursor += 1,
                    _ => return Err("expected JSON object separator".into()),
                }
            }
        }
        Some(b'[') => {
            if depth >= 128 {
                return Err("JSON nesting limit exceeded".into());
            }
            *cursor += 1;
            whitespace(bytes, cursor);
            if bytes.get(*cursor) == Some(&b']') {
                *cursor += 1;
                return Ok(());
            }
            loop {
                value(text, cursor, depth + 1)?;
                whitespace(bytes, cursor);
                match bytes.get(*cursor) {
                    Some(b']') => {
                        *cursor += 1;
                        return Ok(());
                    }
                    Some(b',') => *cursor += 1,
                    _ => return Err("expected JSON array separator".into()),
                }
            }
        }
        Some(b'"') => string_end(bytes, cursor),
        Some(_) => {
            let start = *cursor;
            while bytes.get(*cursor).is_some_and(|byte| {
                !byte.is_ascii_whitespace() && !matches!(byte, b',' | b'}' | b']')
            }) {
                *cursor += 1;
            }
            if *cursor == start {
                return Err("missing JSON value".into());
            }
            // serde_json validates the complete number/literal syntax next.
            Ok(())
        }
        None => Err("missing JSON value".into()),
    }
}

pub fn check(text: &str) -> Result<()> {
    let mut cursor = 0;
    value(text, &mut cursor, 0)?;
    whitespace(text.as_bytes(), &mut cursor);
    if cursor != text.len() {
        return Err("trailing JSON content".into());
    }
    Ok(())
}
