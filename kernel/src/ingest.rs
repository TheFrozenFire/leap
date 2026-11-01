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

pub enum NamePart {
    Str(Box<str>),
    Num(BigUint),
}

pub enum LevelRecord {
    Succ(Index),
    Param(Index),
    Max(Index, Index),
    IMax(Index, Index),
}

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

pub enum Record {
    Name(Index, Index, NamePart),
    Level(Index, LevelRecord),
    Expr(Index, ExprRecord),
    /// Any other record (metadata or a declaration), as its line text.
    Other(String),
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
        return Ok(Record::Other(line.to_owned()));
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
    let last = chunk.first_line + chunk.lines();
    for line in chunk.bytes.split(|&b| b == b'\n') {
        if line.is_empty() && line_no == last {
            break;
        }
        let record = std::str::from_utf8(line)
            .map_err(|_| Error::from("input is not valid UTF-8"))
            .and_then(|line| decode(doc, line));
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
        self.bytes.iter().filter(|&&b| b == b'\n').count() as u64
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
        let mut eof = false;
        // Fill a chunk, then cut it after its last newline; a line longer
        // than a chunk keeps the chunk growing until the line ends.
        loop {
            if bytes.len() >= CHUNK_BYTES
                && let Some(last) = bytes.iter().rposition(|&b| b == b'\n')
            {
                carry = bytes.split_off(last + 1);
                break;
            }
            let start = bytes.len();
            bytes.resize(start + CHUNK_BYTES, 0);
            let n = input.read(&mut bytes[start..]).map_err(|e| e.to_string())?;
            bytes.truncate(start + n);
            if n == 0 {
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
