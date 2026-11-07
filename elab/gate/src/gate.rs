//! The gate of the term-elab benchmark (bench/term-elab.md).
//!
//! Reads Mathlib's export, trusting it (through its snapshot, `snapshot.rs`), then one block per corpus
//! declaration from the elaborator's fragments: a header line
//! `{"leapGate":{"index":I,"target":NAME,"error":null|STRING}}` and three parts, each
//! introduced by `{"leapPart":"decl"|"ty"|"val"}` and holding export records:
//!
//! - `decl`: the elaborated declaration `leap.gate.I`;
//! - `ty`: `leap.gate.I.ty : T := @X.{us}`, which checks that the elaborated type `T` is
//!   definitionally equal to the type of the stock declaration `X`;
//! - `val` (not for theorems): `leap.gate.I.val : ∀ P : T → Prop, P X → P v := fun _ h => h`,
//!   which checks that the elaborated value `v` is definitionally equal to `X`'s value.
//!
//! A declaration passes when the kernel accepts all parts, the universe parameters of
//! `leap.gate.I` are those of `X`, and the `decl` part mentions neither `X` nor an auxiliary
//! declaration Lean makes for `X` (`is_hidden`). Writes one verdict line per block.
use crate::parse::Input;
use serde_json::Value;
use std::collections::HashMap;
use std::io::{BufRead, Write};

const META: &str = "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n";

/// Whether `c` is `target` or an auxiliary declaration Lean makes for it: a name under it with an
/// internal component, a matcher, an abstracted proof, an equation lemma, or a functional
/// induction or cases principle.
fn is_hidden(target: &str, c: &str) -> bool {
    if c == target {
        return true;
    }
    let Some(rest) = c.strip_prefix(target).and_then(|r| r.strip_prefix('.')) else { return false };
    let first = rest.split('.').next().unwrap_or("");
    let numbered = |p: &str| first.strip_prefix(p).is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()));
    rest.split('.').any(|p| p.starts_with('_') || p.bytes().all(|b| b.is_ascii_digit()))
        || numbered("match_")
        || numbered("proof_")
        || numbered("eq_")
        || matches!(
            first,
            "eq_def" | "eq_unfold" | "induct" | "induct_unfolding" | "mutual_induct" | "mutual_induct_unfolding" | "fun_cases" | "fun_cases_unfolding" | "congr_simp"
        )
}

fn name_str(v: &Value) -> String {
    v.as_array()
        .expect("name")
        .iter()
        .map(|c| match c {
            Value::String(s) => s.clone(),
            n => n.to_string(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

struct Block {
    index: u64,
    target: String,
    target_parts: Vec<Value>,
    error: Option<String>,
    parts: Vec<(String, String)>,
}

fn blocks(path: &str) -> Vec<Block> {
    let f = std::fs::File::open(path).expect("fragments");
    let mut out: Vec<Block> = Vec::new();
    for line in std::io::BufReader::new(f).lines() {
        let line = line.expect("read fragments");
        if line.starts_with("{\"leapGate\"") {
            let v: Value = serde_json::from_str(&line).expect("header");
            let h = &v["leapGate"];
            out.push(Block {
                index: h["index"].as_u64().expect("index"),
                target: name_str(&h["target"]),
                target_parts: h["target"].as_array().expect("name").clone(),
                error: h["error"].as_str().map(String::from),
                parts: Vec::new(),
            });
        } else if line.starts_with("{\"leapPart\"") {
            let v: Value = serde_json::from_str(&line).expect("part");
            let b = out.last_mut().expect("part before header");
            b.parts.push((v["leapPart"].as_str().unwrap().to_string(), String::new()));
        } else if !line.is_empty() {
            let b = out.last_mut().expect("record before header");
            let p = b.parts.last_mut().expect("record before part");
            p.1.push_str(&line);
            p.1.push('\n');
        }
    }
    out
}

/// Names defined by a part's name records, and the constants and universe
/// parameters of its declaration records.
struct Scan {
    names: HashMap<u64, String>,
}

impl Scan {
    fn add(&mut self, records: &str) -> (Vec<String>, Option<Vec<String>>) {
        let mut consts = Vec::new();
        let mut params = None;
        for line in records.lines() {
            let v: Value = serde_json::from_str(line).expect("record");
            if let Some(i) = v.get("in") {
                let (pre, part) = if let Some(s) = v.get("str") {
                    (s["pre"].as_u64().unwrap(), s["str"].as_str().unwrap().to_string())
                } else {
                    let s = &v["num"];
                    (s["pre"].as_u64().unwrap(), s["i"].to_string())
                };
                let n = if pre == 0 { part } else { format!("{}.{}", self.names[&pre], part) };
                self.names.insert(i.as_u64().unwrap(), n);
            } else if let Some(c) = v.get("const") {
                consts.push(self.names[&c["name"].as_u64().unwrap()].clone());
            } else if let Some(d) = v.get("def").or(v.get("thm")) {
                params = Some(
                    d["levelParams"].as_array().unwrap().iter().map(|p| self.names[&p.as_u64().unwrap()].clone()).collect(),
                );
            }
        }
        (consts, params)
    }
}

fn feed(input: &mut Input, records: &str) -> Result<(), String> {
    let text = format!("{META}{records}");
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| input.read(text.as_bytes(), None)))
        .map_err(|_| "kernel panic".to_string())?
        .map_err(|e| e.to_string())
}

pub fn run(export: &str, fragments: &str, out: &str) -> i32 {
    let threads = std::env::var("KERNEL_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(4);
    let blocks = blocks(fragments);
    let mut input = match crate::snapshot::environment(export, threads) {
        Ok(i) => i,
        Err(e) => {
            eprintln!("{e}");
            return 1;
        }
    };
    eprintln!("export read: {} declarations", input.count);
    let mut w = std::io::BufWriter::new(std::fs::File::create(out).expect("out"));
    let mut pass = 0;
    for b in &blocks {
        let verdict = check(&mut input, b);
        if verdict.is_ok() {
            pass += 1;
        }
        let (ok, stage, reason) = match verdict {
            Ok(()) => (true, "", String::new()),
            Err((s, r)) => (false, s, r),
        };
        let line = serde_json::json!({"index": b.index, "name": b.target, "pass": ok, "stage": stage, "reason": reason});
        writeln!(w, "{line}").unwrap();
        w.flush().unwrap();
    }
    eprintln!("gate: {pass} of {} pass", blocks.len());
    // The process ends here; tearing the environment down would only cost time.
    std::mem::forget(input);
    0
}

fn check(input: &mut Input, b: &Block) -> Result<(), (&'static str, String)> {
    if let Some(e) = &b.error {
        return Err(("elab", e.clone()));
    }
    let stock = {
        let mut n = 0;
        for c in &b.target_parts {
            n = match c {
                Value::String(s) => input.env.str_name(n, s),
                c => input.env.num_name(n, c.as_u64().expect("name component").into()),
            };
        }
        input.env.get(n).map_err(|e| ("stock", e.to_string()))?.clone()
    };
    let stock_params: Vec<String> = stock.params.iter().map(|p| input.env.names[*p as usize].to_string()).collect();
    let mut scan = Scan { names: HashMap::new() };
    let mut seen_decl = false;
    for (part, records) in &b.parts {
        let (consts, params) = scan.add(records);
        if part == "decl" {
            seen_decl = true;
            let params = params.ok_or(("decl", "no declaration record".to_string()))?;
            if params != stock_params {
                return Err(("lparams", format!("{params:?} vs stock {stock_params:?}")));
            }
            if let Some(c) = consts.iter().find(|c| is_hidden(&b.target, c)) {
                return Err(("hidden", format!("mentions {c}")));
            }
        }
        let stage: &'static str = match part.as_str() {
            "decl" => "decl",
            "ty" => "ty",
            _ => "val",
        };
        feed(input, records).map_err(|e| (stage, e))?;
    }
    if !seen_decl {
        return Err(("decl", "no decl part".to_string()));
    }
    Ok(())
}
