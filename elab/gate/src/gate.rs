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
//! declaration Lean makes for `X` (`is_hidden`). Writes one verdict line per block, with the CPU
//! seconds its check took.
//!
//! A block whose check takes more than `BUDGET_SECS` CPU seconds gets the verdict stage `timeout`:
//! a watchdog writes it and re-executes the gate with `LEAP_GATE_FROM` set to the next block, which
//! appends the remaining verdicts.
use crate::parse::Input;
use serde_json::Value;
use std::collections::HashMap;
use std::io::{BufRead, Write};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// The CPU seconds one declaration's check may take. Every declaration that passes takes far less.
const BUDGET_SECS: u64 = 120;
/// `/proc` reports CPU time in these ticks per second on Linux.
const TICKS_PER_SEC: u64 = 100;
const NONE: usize = usize::MAX;

/// The process's CPU time in ticks (`utime + stime` of `/proc/self/stat`).
fn cpu_ticks() -> u64 {
    let stat = std::fs::read_to_string("/proc/self/stat").expect("/proc/self/stat");
    let fields: Vec<&str> = stat[stat.rfind(')').expect("stat") + 2..].split(' ').collect();
    // Fields 14 and 15 of the line, counted from the state, the third.
    fields[11].parse::<u64>().expect("utime") + fields[12].parse::<u64>().expect("stime")
}

/// The block being checked (its position, or `NONE`) and the CPU ticks when its check began.
struct Watch {
    current: AtomicUsize,
    start: AtomicU64,
}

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
    let threads = std::env::var("KERNEL_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(std::num::NonZeroUsize::new(4).expect("4 is positive"));
    let from: usize = std::env::var("LEAP_GATE_FROM").ok().map_or(0, |v| v.parse().expect("LEAP_GATE_FROM"));
    let blocks = blocks(fragments);
    let mut input = match crate::snapshot::environment(export, threads) {
        Ok(i) => i,
        Err(e) => {
            eprintln!("{e}");
            return 1;
        }
    };
    eprintln!("export read: {} declarations", input.count);
    let file = if from == 0 { std::fs::File::create(out) } else { std::fs::OpenOptions::new().append(true).open(out) };
    let w = Arc::new(Mutex::new(std::io::BufWriter::new(file.expect("out"))));
    let watch = Arc::new(Watch { current: AtomicUsize::new(NONE), start: AtomicU64::new(0) });
    watchdog(watch.clone(), w.clone(), &blocks);
    for (i, b) in blocks.iter().enumerate().skip(from) {
        watch.start.store(cpu_ticks(), Ordering::SeqCst);
        watch.current.store(i, Ordering::SeqCst);
        let verdict = check(&mut input, b);
        let secs = (cpu_ticks() - watch.start.load(Ordering::SeqCst)) as f64 / TICKS_PER_SEC as f64;
        // The watchdog may have claimed this block already.
        if watch.current.compare_exchange(i, NONE, Ordering::SeqCst, Ordering::SeqCst).is_err() {
            loop {
                std::thread::park();
            }
        }
        let (ok, stage, reason) = match verdict {
            Ok(()) => (true, "", String::new()),
            Err((s, r)) => (false, s, r),
        };
        verdict_line(&w, b.index, &b.target, ok, stage, &reason, secs);
    }
    let (mut pass, mut timeouts) = (0, 0);
    for line in std::fs::read_to_string(out).expect("out").lines() {
        let v: Value = serde_json::from_str(line).expect("verdict");
        pass += (v["pass"].as_bool() == Some(true)) as usize;
        timeouts += (v["stage"] == "timeout") as usize;
    }
    eprintln!("gate: {pass} of {} pass, {timeouts} timeouts", blocks.len());
    // The process ends here; tearing the environment down would only cost time.
    std::mem::forget(input);
    0
}

fn verdict_line(w: &Mutex<std::io::BufWriter<std::fs::File>>, index: u64, name: &str, ok: bool, stage: &str, reason: &str, secs: f64) {
    let line = serde_json::json!({"index": index, "name": name, "pass": ok, "stage": stage, "reason": reason, "cpu": secs});
    let mut w = w.lock().unwrap();
    writeln!(w, "{line}").unwrap();
    w.flush().unwrap();
}

/// Checks once a second whether the current block's check is over budget; if so, writes its
/// `timeout` verdict and re-executes the gate from the next block.
fn watchdog(watch: Arc<Watch>, w: Arc<Mutex<std::io::BufWriter<std::fs::File>>>, blocks: &[Block]) {
    let heads: Vec<(u64, String)> = blocks.iter().map(|b| (b.index, b.target.clone())).collect();
    std::thread::spawn(move || loop {
        std::thread::sleep(std::time::Duration::from_secs(1));
        let i = watch.current.load(Ordering::SeqCst);
        if i == NONE || cpu_ticks() - watch.start.load(Ordering::SeqCst) <= BUDGET_SECS * TICKS_PER_SEC {
            continue;
        }
        if watch.current.compare_exchange(i, NONE, Ordering::SeqCst, Ordering::SeqCst).is_err() {
            continue;
        }
        verdict_line(&w, heads[i].0, &heads[i].1, false, "timeout", &format!("gate timeout: over {BUDGET_SECS} CPU seconds"), BUDGET_SECS as f64);
        use std::os::unix::process::CommandExt;
        let e = std::process::Command::new(std::env::current_exe().expect("gate executable"))
            .args(std::env::args().skip(1))
            .env("LEAP_GATE_FROM", (i + 1).to_string())
            .exec();
        panic!("re-executing the gate: {e}");
    });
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
