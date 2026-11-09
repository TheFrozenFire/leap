//! The gate of the term-elab benchmark (bench/term-elab.md).
//!
//! Reads Mathlib's export, trusting it (through its snapshot, `snapshot.rs`), then one block per corpus
//! declaration from the elaborator's fragments: a header line
//! `{"leapGate":{"index":I,"target":NAME,"aux":[NAME...],"error":null|STRING}}` and parts, each
//! introduced by `{"leapPart":KIND}` and holding export records. `aux` lists the constants the command
//! that declared the target added besides it. Each auxiliary declaration the elaborator made comes as
//! three parts (the last for definitions only), with `"stock":NAME` naming the stock constant it
//! stands for:
//!
//! - `aux`: the auxiliary declaration, under a name of its own that the later parts mention;
//! - `auxty`: the check that its type is definitionally equal to the stock constant's;
//! - `auxval`: the check that its value is definitionally equal to the stock constant's.
//!
//! The target's parts come where the command added the target among its auxiliary declarations, and
//! the later parts mention it as `leap.gate.I`:
//!
//! - `decl`: the elaborated declaration `leap.gate.I`;
//! - `ty`: `leap.gate.I.ty : T := @X.{us}`, which checks that the elaborated type `T` is
//!   definitionally equal to the type of the stock declaration `X`;
//! - `val` (not for theorems and opaque constants): `leap.gate.I.val : ∀ P : T → Prop, P X → P v :=
//!   fun _ h => h`, which checks that the elaborated value `v` is definitionally equal to `X`'s value.
//!
//! An auxiliary declaration whose stock constant is not in the environment (the environment holds the closure
//! of the targets, so a matcher used only in a theorem's proof can be missing) is checked by the kernel alone:
//! its `auxty` and `auxval` parts are skipped. Only a theorem's proof can need such a constant, and for theorems
//! only the type is compared.
//!
//! An opaque constant (a `partial def`) is checked like a theorem: its value can influence nothing
//! definitionally, and the kernel keeps no value of the stock one to compare with.
//!
//! A declaration passes when the kernel accepts all parts, the universe parameters of
//! `leap.gate.I` and of each auxiliary declaration are those of the stock constant, each auxiliary
//! declaration stands for a constant the command added, and neither the `decl` nor an `aux` part
//! mentions `X` or a constant the command added (`is_hidden`, `aux`). Writes one verdict line per
//! block, with the CPU seconds its check took.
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
pub(crate) const TICKS_PER_SEC: u64 = 100;
const NONE: usize = usize::MAX;

/// The process's CPU time in ticks (`utime + stime` of `/proc/self/stat`).
pub(crate) fn cpu_ticks() -> u64 {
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
    /// The constants the target's command added besides it.
    aux: Vec<String>,
    error: Option<String>,
    parts: Vec<Part>,
}

struct Part {
    kind: String,
    /// The stock constant an auxiliary declaration stands for.
    stock: Option<Value>,
    records: String,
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
                aux: h["aux"].as_array().expect("aux").iter().map(name_str).collect(),
                error: h["error"].as_str().map(String::from),
                parts: Vec::new(),
            });
        } else if line.starts_with("{\"leapPart\"") {
            let v: Value = serde_json::from_str(&line).expect("part");
            let b = out.last_mut().expect("part before header");
            b.parts.push(Part { kind: v["leapPart"].as_str().unwrap().to_string(), stock: v.get("stock").cloned(), records: String::new() });
        } else if !line.is_empty() {
            let b = out.last_mut().expect("record before header");
            let p = b.parts.last_mut().expect("record before part");
            p.records.push_str(&line);
            p.records.push('\n');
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
            } else if let Some(d) = v.get("def").or(v.get("thm")).or(v.get("opaque")) {
                params = Some(
                    d["levelParams"].as_array().unwrap().iter().map(|p| self.names[&p.as_u64().unwrap()].clone()).collect(),
                );
            }
        }
        (consts, params)
    }
}

pub(crate) fn feed(input: &mut Input, records: &str) -> Result<(), String> {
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
        let verdict = check_transaction(&mut input, b);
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

/// The universe parameters of the stock constant named by the components `parts`, `None` when the gate's
/// environment does not have it.
fn stock_params(input: &mut Input, parts: &[Value]) -> Option<Vec<String>> {
    let mut n = 0;
    for c in parts {
        n = match c {
            Value::String(s) => input.env.str_name(n, s),
            c => input.env.num_name(n, c.as_u64().expect("name component").into()),
        };
    }
    let stock = input.env.get(n).ok()?.clone();
    Some(stock.params.iter().map(|p| input.env.names[*p as usize].to_string()).collect())
}

fn check_transaction(input: &mut Input, b: &Block) -> Result<(), (&'static str, String)> {
    let checkpoint = input.checkpoint().map_err(|e| ("decl", e.to_string()))?;
    let verdict = check(input, b)
        .and_then(|()| input.commit_checkpoint(&checkpoint).map_err(|e| ("decl", e.to_string())));
    if verdict.is_err() {
        input.rollback(checkpoint).map_err(|e| ("decl", e.to_string()))?;
    }
    verdict
}

fn check(input: &mut Input, b: &Block) -> Result<(), (&'static str, String)> {
    if let Some(e) = &b.error {
        return Err(("elab", e.clone()));
    }
    let target_params = stock_params(input, &b.target_parts).ok_or(("stock", format!("unknown constant {}", b.target)))?;
    let hidden = |c: &str| is_hidden(&b.target, c) || b.aux.iter().any(|a| a == c);
    let mut scan = Scan { names: HashMap::new() };
    let mut seen_decl = false;
    // Whether the last `aux` part's stock constant is outside the environment: its checks against it are skipped.
    let mut unchecked = false;
    for part in &b.parts {
        let (consts, params) = scan.add(&part.records);
        let stage: &'static str = match part.kind.as_str() {
            "decl" => "decl",
            "ty" => "ty",
            "val" => "val",
            "aux" => "aux",
            "auxty" => "auxty",
            "auxval" => "auxval",
            k => return Err(("parts", format!("unknown part {k}"))),
        };
        if unchecked && (stage == "auxty" || stage == "auxval") {
            continue;
        }
        if stage == "decl" || stage == "aux" {
            let params = params.ok_or((stage, "no declaration record".to_string()))?;
            let expected = if stage == "decl" {
                seen_decl = true;
                target_params.clone()
            } else {
                let stock = part.stock.as_ref().ok_or(("aux", "no stock constant".to_string()))?;
                let name = name_str(stock);
                if !b.aux.contains(&name) {
                    return Err(("aux", format!("{name} is not a constant the command added")));
                }
                match stock_params(input, stock.as_array().expect("name")) {
                    Some(ps) => {
                        unchecked = false;
                        ps
                    }
                    None => {
                        unchecked = true;
                        params.clone()
                    }
                }
            };
            if params != expected {
                return Err(("lparams", format!("{params:?} vs stock {expected:?}")));
            }
            if let Some(c) = consts.iter().find(|c| hidden(c)) {
                return Err(("hidden", format!("mentions {c}")));
            }
        }
        feed(input, &part.records).map_err(|e| (stage, e))?;
    }
    if !seen_decl {
        return Err(("decl", "no decl part".to_string()));
    }
    Ok(())
}
