//! Parallel decoding of export lines into typed records.
//!
//! A reader thread cuts the input into line-aligned chunks, decoder threads
//! turn each line into a [`Record`], and the caller consumes the records in
//! input order. Name, universe and expression records (nearly all lines) are
//! decoded completely here; declaration records are passed on as text.
use crate::{error::Error, json};
use num_bigint::BigUint;
use std::collections::BTreeMap;
use std::io::Read;
use std::sync::{Mutex, mpsc};

type Result<T> = std::result::Result<T, Error>;

const CHUNK_BYTES: usize = 4 << 20;

/// An export index: almost always a small natural, but the format allows any.
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub enum Index {
    Small(u64),
    Big(Box<BigUint>),
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub enum NamePart {
    Str(Box<str>),
    Num(BigUint),
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub enum LevelRecord {
    Succ(Index),
    Param(Index),
    Max(Index, Index),
    IMax(Index, Index),
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub enum ExprRecord {
    BVar(u32),
    Sort(Index),
    Const(Index, Box<[Index]>),
    App(Index, Index),
    /// A binder: its name, whether it is a lambda, domain and body.
    Binder(Index, bool, Index, Index),
    /// A let: its name, type, value and body.
    Let(Index, Index, Index, Index),
    Proj(Index, u32, Index),
    Nat(BigUint),
    Str(Box<str>),
    MData(Index),
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub enum Record {
    Name(Index, Index, NamePart),
    Level(Index, LevelRecord),
    Expr(Index, ExprRecord),
    /// Any other record (metadata or a declaration), parsed after its line
    /// passed the strict reader.
    Other(Box<serde_json::Value>),
}

fn index(v: json::Value<'_>) -> Result<Index> {
    Ok(match v.as_natural()? {
        Ok(n) => Index::Small(n),
        Err(n) => Index::Big(Box::new(n)),
    })
}

fn index_field(v: json::Value<'_>, key: &str) -> Result<Index> {
    index(v.field(key)?)
}

fn pair(v: json::Value<'_>) -> Result<(Index, Index)> {
    let elements: Vec<_> = v.elements()?.collect();
    let [a, b] = elements[..] else {
        return Err("expected a pair of universe indices".into());
    };
    Ok((index(a)?, index(b)?))
}

/// Decode one line. Records other than names, universes and expressions are
/// returned as [`Record::Other`] for the caller to interpret.
pub fn decode(doc: &mut json::Document, line: &str) -> Result<Record> {
    match decode_common(line.as_bytes()) {
        Some(record) => Ok(record),
        None => decode_general(doc, line),
    }
}

fn decode_general(doc: &mut json::Document, line: &str) -> Result<Record> {
    let v = doc.parse(line)?;
    let key = |k: &str| v.get(k);
    let (Some(id), kind) = (
        key("in").or(key("il")).or(key("ie")),
        if key("in").is_some() {
            0
        } else if key("il").is_some() {
            1
        } else {
            2
        },
    ) else {
        let value = serde_json::from_str(line).map_err(|e| e.to_string())?;
        return Ok(Record::Other(Box::new(value)));
    };
    if v.len() != 2 {
        return Err("record must contain exactly one constructor and its index".into());
    }
    let id = index(id)?;
    match kind {
        0 => {
            let (prefix, part) = if let Some(s) = key("str") {
                (
                    s.field("pre")?,
                    NamePart::Str(s.field("str")?.as_str()?.into()),
                )
            } else if let Some(s) = key("num") {
                let i = match s.field("i")?.as_natural()? {
                    Ok(n) => BigUint::from(n),
                    Err(n) => n,
                };
                (s.field("pre")?, NamePart::Num(i))
            } else {
                return Err("unknown name constructor".into());
            };
            Ok(Record::Name(id, index(prefix)?, part))
        }
        1 => {
            let level = if let Some(a) = key("succ") {
                LevelRecord::Succ(index(a)?)
            } else if let Some(a) = key("param") {
                LevelRecord::Param(index(a)?)
            } else if let Some(a) = key("max") {
                let (x, y) = pair(a)?;
                LevelRecord::Max(x, y)
            } else if let Some(a) = key("imax") {
                let (x, y) = pair(a)?;
                LevelRecord::IMax(x, y)
            } else {
                return Err("unknown universe constructor".into());
            };
            Ok(Record::Level(id, level))
        }
        _ => Ok(Record::Expr(id, expression(v)?)),
    }
}

fn expression(v: json::Value<'_>) -> Result<ExprRecord> {
    let binder = |a: json::Value<'_>, lambda: bool| -> Result<ExprRecord> {
        let info = a.field("binderInfo")?.as_str()?;
        if !matches!(
            &*info,
            "default" | "implicit" | "strictImplicit" | "instImplicit"
        ) {
            return Err("unknown binder info".into());
        }
        Ok(ExprRecord::Binder(
            index_field(a, "name")?,
            lambda,
            index_field(a, "type")?,
            index_field(a, "body")?,
        ))
    };
    Ok(if let Some(a) = v.get("bvar") {
        ExprRecord::BVar(u32::try_from(a.as_u64()?).map_err(|_| "bound variable too large")?)
    } else if let Some(a) = v.get("sort") {
        ExprRecord::Sort(index(a)?)
    } else if let Some(a) = v.get("const") {
        let us = a
            .field("us")?
            .elements()?
            .map(index)
            .collect::<Result<_>>()?;
        ExprRecord::Const(index_field(a, "name")?, us)
    } else if let Some(a) = v.get("app") {
        ExprRecord::App(index_field(a, "fn")?, index_field(a, "arg")?)
    } else if let Some(a) = v.get("lam") {
        binder(a, true)?
    } else if let Some(a) = v.get("forallE") {
        binder(a, false)?
    } else if let Some(a) = v.get("letE") {
        a.field("nondep")?.as_bool()?;
        ExprRecord::Let(
            index_field(a, "name")?,
            index_field(a, "type")?,
            index_field(a, "value")?,
            index_field(a, "body")?,
        )
    } else if let Some(a) = v.get("proj") {
        let idx = u32::try_from(a.field("idx")?.as_u64()?)
            .map_err(|_| "projection index exceeds 32 bits")?;
        ExprRecord::Proj(index_field(a, "typeName")?, idx, index_field(a, "struct")?)
    } else if let Some(a) = v.get("natVal") {
        let s = a.as_str()?;
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return Err("invalid Nat literal".into());
        }
        ExprRecord::Nat(s.parse().map_err(|_| "invalid Nat literal")?)
    } else if let Some(a) = v.get("strVal") {
        ExprRecord::Str(a.as_str()?.into())
    } else if let Some(a) = v.get("mdata") {
        ExprRecord::MData(index_field(a, "expr")?)
    } else {
        return Err("unknown expression constructor".into());
    })
}

/// A cursor over the bytes of a line in exactly the layout lean4export
/// writes. It recognizes only plain JSON (no whitespace, escapes or unusual
/// numbers); anything else goes to the general reader.
struct Exact<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Exact<'_> {
    #[inline]
    fn literal(&mut self, s: &[u8]) -> Option<()> {
        let end = self.at + s.len();
        (self.bytes.get(self.at..end)? == s).then(|| self.at = end)
    }
    /// A natural number of at most 19 digits, without leading zeros.
    #[inline]
    fn natural(&mut self) -> Option<u64> {
        let rest = &self.bytes[self.at..];
        let (mut n, mut len) = (0u64, 0);
        for &b in rest.iter().take(20) {
            let d = b.wrapping_sub(b'0');
            if d > 9 {
                break;
            }
            // Nineteen digits stay below 2^64.
            n = n.wrapping_mul(10).wrapping_add(u64::from(d));
            len += 1;
        }
        if len == 0 || len > 19 || (len > 1 && rest[0] == b'0') {
            return None;
        }
        self.at += len;
        Some(n)
    }
    fn index(&mut self) -> Option<Index> {
        self.natural().map(Index::Small)
    }
    /// A string without escapes or control characters.
    fn plain_string(&mut self) -> Option<&str> {
        self.literal(b"\"")?;
        let start = self.at;
        while let Some(&b) = self.bytes.get(self.at) {
            match b {
                b'"' => {
                    let s = std::str::from_utf8(&self.bytes[start..self.at]).ok()?;
                    self.at += 1;
                    return Some(s);
                }
                b'\\' | 0..0x20 => return None,
                _ => self.at += 1,
            }
        }
        None
    }
    fn binder_info(&mut self) -> Option<()> {
        let start = self.at;
        for info in [
            &b"\"default\""[..],
            b"\"implicit\"",
            b"\"instImplicit\"",
            b"\"strictImplicit\"",
        ] {
            self.at = start;
            if self.literal(info).is_some() {
                return Some(());
            }
        }
        None
    }
    fn end(&self) -> Option<()> {
        (self.at == self.bytes.len()).then_some(())
    }
}

/// The record of a line in one of the layouts that make up nearly all of an
/// export, if it is in one.
fn decode_common(line: &[u8]) -> Option<Record> {
    let mut c = Exact { bytes: line, at: 0 };
    let r = match line.get(2)? {
        b'a' => {
            c.literal(b"{\"app\":{\"arg\":")?;
            let arg = c.index()?;
            c.literal(b",\"fn\":")?;
            let f = c.index()?;
            c.literal(b"},\"ie\":")?;
            Record::Expr(c.index()?, ExprRecord::App(f, arg))
        }
        b'f' => {
            c.literal(b"{\"forallE\":{\"binderInfo\":")?;
            c.binder_info()?;
            let (body, name, ty) = binder_fields(&mut c)?;
            c.literal(b",\"ie\":")?;
            Record::Expr(c.index()?, ExprRecord::Binder(name, false, ty, body))
        }
        b'c' => {
            c.literal(b"{\"const\":{\"name\":")?;
            let name = c.index()?;
            c.literal(b",\"us\":[")?;
            let mut us = Vec::new();
            if c.literal(b"]").is_none() {
                loop {
                    us.push(c.index()?);
                    if c.literal(b"]").is_some() {
                        break;
                    }
                    c.literal(b",")?;
                }
            }
            c.literal(b"},\"ie\":")?;
            Record::Expr(c.index()?, ExprRecord::Const(name, us.into()))
        }
        b'i' if line.get(3) == Some(&b'e') => {
            c.literal(b"{\"ie\":")?;
            let id = c.index()?;
            c.literal(b",\"lam\":{\"binderInfo\":")?;
            c.binder_info()?;
            let (body, name, ty) = binder_fields(&mut c)?;
            Record::Expr(id, ExprRecord::Binder(name, true, ty, body))
        }
        b'i' if line.get(3) == Some(&b'n') => {
            c.literal(b"{\"in\":")?;
            let id = c.index()?;
            if c.literal(b",\"str\":{\"pre\":").is_some() {
                let pre = c.index()?;
                c.literal(b",\"str\":")?;
                let part = c.plain_string()?.into();
                c.literal(b"}")?;
                Record::Name(id, pre, NamePart::Str(part))
            } else {
                c.literal(b",\"num\":{\"i\":")?;
                let i = c.natural()?;
                c.literal(b",\"pre\":")?;
                let pre = c.index()?;
                c.literal(b"}")?;
                Record::Name(id, pre, NamePart::Num(BigUint::from(i)))
            }
        }
        _ => return None,
    };
    c.literal(b"}")?;
    c.end()?;
    Some(r)
}

/// The `,"body":…,"name":…,"type":…}` tail of a binder.
fn binder_fields(c: &mut Exact<'_>) -> Option<(Index, Index, Index)> {
    c.literal(b",\"body\":")?;
    let body = c.index()?;
    c.literal(b",\"name\":")?;
    let name = c.index()?;
    c.literal(b",\"type\":")?;
    let ty = c.index()?;
    c.literal(b"}")?;
    Some((body, name, ty))
}

/// A chunk of whole lines and the number of its first line.
struct Chunk {
    seq: usize,
    first_line: u64,
    bytes: Vec<u8>,
}

/// Decoded records of one chunk, each with its line number.
type Decoded = (usize, Result<Vec<(u64, Record)>>);

fn decode_chunk(doc: &mut json::Document, chunk: &Chunk) -> Result<Vec<(u64, Record)>> {
    let mut records = Vec::new();
    let mut line_no = chunk.first_line;
    let bytes = chunk.bytes.strip_suffix(b"\n").unwrap_or(&chunk.bytes);
    let mut start = 0;
    while start <= bytes.len() {
        let end = memchr::memchr(b'\n', &bytes[start..]).map_or(bytes.len(), |i| start + i);
        let line = &bytes[start..end];
        start = end + 1;
        let record = match decode_common(line) {
            Some(record) => Ok(record),
            None => std::str::from_utf8(line)
                .map_err(|_| Error::from("input is not valid UTF-8"))
                .and_then(|line| decode_general(doc, line)),
        };
        records.push((
            line_no,
            record.map_err(|e| e.context(&format!("line {line_no}")))?,
        ));
        line_no += 1;
    }
    Ok(records)
}

impl Chunk {
    /// The number of complete lines: every line but the input's last ends
    /// with a newline.
    fn lines(&self) -> u64 {
        memchr::memchr_iter(b'\n', &self.bytes).count() as u64
    }
}

/// Read `input`, decode its lines on `threads` threads, and pass every record
/// to `consume` in input order with its line number. Stops at the first
/// error, from decoding or from `consume`.
pub fn records(
    input: impl Read + Send,
    threads: usize,
    mut consume: impl FnMut(u64, Record) -> Result<()>,
) -> Result<()> {
    let threads = threads.max(1);
    let (chunk_tx, chunk_rx) = mpsc::sync_channel::<Chunk>(2 * threads);
    let chunk_rx = Mutex::new(chunk_rx);
    let (decoded_tx, decoded_rx) = mpsc::sync_channel::<Decoded>(2 * threads);
    std::thread::scope(|scope| {
        let reader = std::thread::Builder::new()
            .name("read".into())
            .spawn_scoped(scope, move || read_chunks(input, chunk_tx))
            .map_err(|e| e.to_string())?;
        for _ in 0..threads {
            let decoded_tx = decoded_tx.clone();
            let chunk_rx = &chunk_rx;
            let decoder = std::thread::Builder::new().name("decode".into());
            decoder
                .spawn_scoped(scope, move || {
                    let mut doc = json::Document::default();
                    loop {
                        let next = chunk_rx.lock().map(|rx| rx.recv());
                        let Ok(Ok(chunk)) = next else { break };
                        let decoded = decode_chunk(&mut doc, &chunk);
                        if decoded_tx.send((chunk.seq, decoded)).is_err() {
                            break;
                        }
                    }
                })
                .map_err(|e| e.to_string())?;
        }
        drop(decoded_tx);
        let mut pending = BTreeMap::new();
        let mut next = 0;
        let result = (|| {
            for (seq, decoded) in &decoded_rx {
                pending.insert(seq, decoded);
                while let Some(decoded) = pending.remove(&next) {
                    for (line, record) in decoded? {
                        consume(line, record)?;
                    }
                    next += 1;
                }
            }
            Ok(())
        })();
        drop(decoded_rx);
        let read = reader
            .join()
            .unwrap_or_else(|_| Err("input reader panicked".into()));
        result.and(read)
    })
}

fn read_chunks(mut input: impl Read, chunks: mpsc::SyncSender<Chunk>) -> Result<()> {
    let mut carry = Vec::new();
    let mut first_line = 1;
    for seq in 0.. {
        let mut bytes = std::mem::take(&mut carry);
        let mut filled = bytes.len();
        let mut eof = false;
        // Fill a chunk, then cut it after its last newline; a line longer
        // than a chunk keeps the chunk growing until the line ends.
        loop {
            if filled >= CHUNK_BYTES
                && let Some(last) = memchr::memrchr(b'\n', &bytes[..filled])
            {
                bytes.truncate(filled);
                carry = bytes.split_off(last + 1);
                break;
            }
            if bytes.len() < filled + CHUNK_BYTES / 4 {
                bytes.resize(filled + CHUNK_BYTES, 0);
            }
            let n = input
                .read(&mut bytes[filled..])
                .map_err(|e| e.to_string())?;
            filled += n;
            if n == 0 {
                bytes.truncate(filled);
                eof = true;
                break;
            }
        }
        if bytes.is_empty() {
            return Ok(());
        }
        let chunk = Chunk {
            seq,
            first_line,
            bytes,
        };
        first_line += chunk.lines();
        if chunks.send(chunk).is_err() || eof {
            return Ok(());
        }
    }
    unreachable!()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn general(line: &str) -> Result<Record> {
        decode_general(&mut json::Document::default(), line)
    }

    #[test]
    fn exact_layouts_decode_as_the_general_reader_does() {
        let lines = [
            r#"{"app":{"arg":12,"fn":0},"ie":345}"#,
            r#"{"forallE":{"binderInfo":"instImplicit","body":3,"name":2,"type":1},"ie":4}"#,
            r#"{"ie":7,"lam":{"binderInfo":"default","body":3,"name":2,"type":1}}"#,
            r#"{"ie":7,"lam":{"binderInfo":"strictImplicit","body":3,"name":2,"type":1}}"#,
            r#"{"const":{"name":5,"us":[]},"ie":9}"#,
            r#"{"const":{"name":5,"us":[1,2,3]},"ie":9}"#,
            r#"{"in":3,"str":{"pre":1,"str":"Nat.Linear é"}}"#,
            r#"{"in":3,"num":{"i":9999999999999999999,"pre":1}}"#,
        ];
        for line in lines {
            let fast = decode_common(line.as_bytes()).expect(line);
            assert_eq!(fast, general(line).unwrap(), "{line}");
        }
    }

    #[test]
    fn other_layouts_go_to_the_general_reader() {
        for line in [
            r#"{"app":{"arg":012,"fn":0},"ie":345}"#,
            r#"{"app":{"arg":1, "fn":0},"ie":345}"#,
            r#"{"app":{"arg":1,"fn":0},"ie":345} "#,
            r#"{"app":{"arg":1,"fn":0,"fn":0},"ie":345}"#,
            r#"{"app":{"arg":12345678901234567890,"fn":0},"ie":345}"#,
            r#"{"in":3,"str":{"pre":1,"str":"a\"b"}}"#,
            r#"{"forallE":{"binderInfo":"other","body":3,"name":2,"type":1},"ie":4}"#,
            r#"{"ie":7,"lam":{"binderInfo":"default","body":3,"name":2,"type":1}}}"#,
        ] {
            assert!(decode_common(line.as_bytes()).is_none(), "{line}");
        }
    }
}
