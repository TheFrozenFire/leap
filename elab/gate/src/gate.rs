//! The gate of the term-elab benchmark (bench/term-elab.md).
//!
//! Reads the stock export, trusting it (through its snapshot, `snapshot.rs`), and the corpus the elaborator ran
//! on, trusting the replays it records, then one block per corpus declaration (its line `I` of the corpus) from
//! the elaborator's fragments: a header line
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
//! The stock constant an auxiliary declaration stands for is the one stock's replay of the corpus line added under
//! that name, when the line carries the replay's auxiliary constants (`replayAux`): the gate adds them first, each
//! under the gate name `leap.gate.dI.replayK` (K its position in `aux`), and the `auxty` and `auxval` parts mention
//! them by those names. The original build can number them otherwise (a matcher `match_3` of the replay can be
//! the original's `match_5`), so the export's constant of the same name need not be the one the line's
//! elaboration makes. For a line without them it is the export's constant of that name. An auxiliary declaration
//! whose export constant is not in the environment (the environment holds the closure of the targets, so a
//! matcher used only in a theorem's proof can be missing) is checked by the kernel alone: its `auxty` and `auxval`
//! parts are skipped. Only a theorem's proof can need such a constant, and for theorems only the type is compared.
//!
//! An opaque constant (a `partial def`) is checked like a theorem: its value can influence nothing
//! definitionally, and the kernel keeps no value of the stock one to compare with.
//!
//! A declaration passes when the kernel accepts all parts, the universe parameters of
//! `leap.gate.I` and of each auxiliary declaration are those of the stock constant, each auxiliary
//! declaration stands for a constant the command added, and neither the `decl` nor an `aux` part
//! mentions `X`, a constant the command added (`is_hidden`, `aux`) or one of the replay's. Writes one verdict line
//! per block, with the CPU seconds its check took.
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
    /// The corpus line's `replayAux`, if it has one.
    replay: Option<Vec<Value>>,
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
                replay: None,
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

/// The records of a corpus line's `replayAux` (lean4export records numbered from 1) numbered from `base`, with
/// each constant of `aux` under its gate name `leap.gate.dI.replayK`, and the universe parameters of each of
/// them by its name in `aux`.
fn replay_records(recs: &[Value], aux: &[String], index: u64) -> Result<(String, HashMap<String, Vec<String>>), String> {
    let base = (1u64 << 41) + (index << 28);
    let fresh = base + (1 << 27);
    let mut names: HashMap<u64, String> = HashMap::new();
    let mut out = String::new();
    // The gate names, as name records after the ones the line numbers.
    let mut renamed: HashMap<u64, u64> = HashMap::new();
    let gate_name = |out: &mut String, k: usize| -> u64 {
        let parts = ["leap".to_string(), "gate".to_string(), format!("d{index}"), format!("replay{k}")];
        let mut pre = 0;
        for (j, p) in parts.iter().enumerate() {
            let id = fresh + (k * parts.len() + j) as u64;
            out.push_str(&serde_json::json!({"in": id, "str": {"pre": pre, "str": p}}).to_string());
            out.push('\n');
            pre = id;
        }
        pre
    };
    for r in recs {
        if let (Some(i), Some(c)) = (r.get("in"), r.get("str").or(r.get("num"))) {
            let i = i.as_u64().ok_or("name index")?;
            let part = c.get("str").and_then(|s| s.as_str()).map_or_else(|| c["i"].to_string(), String::from);
            let pre = c["pre"].as_u64().ok_or("name prefix")?;
            let n = if pre == 0 { part } else { format!("{}.{}", names[&pre], part) };
            if let Some(k) = aux.iter().position(|a| *a == n) {
                renamed.insert(i, gate_name(&mut out, k));
            }
            names.insert(i, n);
        }
    }
    let shift = |v: &mut Value| -> Result<(), String> {
        let i = v.as_u64().ok_or("index")?;
        if i >= 1 << 27 {
            return Err(format!("replay index {i} out of range"));
        }
        *v = (if i == 0 { 0 } else { base + i }).into();
        Ok(())
    };
    let name = |v: &mut Value| -> Result<(), String> {
        let i = v.as_u64().ok_or("name index")?;
        match renamed.get(&i) {
            Some(&j) => {
                *v = j.into();
                Ok(())
            }
            None => shift(v),
        }
    };
    let mut params = HashMap::new();
    for r in recs {
        let mut r = r.clone();
        let o = r.as_object_mut().ok_or("record")?;
        if o.contains_key("in") {
            shift(o.get_mut("in").unwrap())?;
            let key = if o.contains_key("str") { "str" } else { "num" };
            let c = o.get_mut(key).ok_or("name record")?;
            shift(c.get_mut("pre").ok_or("name prefix")?)?;
        } else if o.contains_key("il") {
            shift(o.get_mut("il").unwrap())?;
            for (k, v) in o.iter_mut() {
                match k.as_str() {
                    "succ" => shift(v)?,
                    "max" | "imax" => v.as_array_mut().ok_or("levels")?.iter_mut().try_for_each(shift)?,
                    "param" => name(v)?,
                    _ => {}
                }
            }
        } else if o.contains_key("ie") {
            shift(o.get_mut("ie").unwrap())?;
            for (k, v) in o.iter_mut() {
                match k.as_str() {
                    "sort" => shift(v)?,
                    "const" => {
                        name(v.get_mut("name").ok_or("const name")?)?;
                        v.get_mut("us").and_then(|u| u.as_array_mut()).ok_or("const levels")?.iter_mut().try_for_each(shift)?;
                    }
                    "app" | "lam" | "forallE" | "letE" | "proj" => {
                        let b = v.as_object_mut().ok_or("term")?;
                        for (f, x) in b.iter_mut() {
                            match f.as_str() {
                                "fn" | "arg" | "type" | "body" | "value" | "struct" => shift(x)?,
                                "name" | "typeName" => name(x)?,
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        } else if let Some((kind, d)) = o.iter_mut().find(|(k, _)| matches!(k.as_str(), "def" | "thm" | "opaque" | "axiom")) {
            let d = d.as_object_mut().ok_or("declaration")?;
            let n = d["name"].as_u64().and_then(|i| names.get(&i)).cloned().ok_or("declaration name")?;
            let ps: Vec<String> = d["levelParams"].as_array().ok_or("levelParams")?.iter().map(|p| p.as_u64().and_then(|i| names.get(&i)).cloned().ok_or("level parameter")).collect::<Result<_, _>>()?;
            if !aux.contains(&n) {
                return Err(format!("the replay's {kind} {n} is not a constant the command added"));
            }
            params.insert(n, ps);
            for (f, x) in d.iter_mut() {
                match f.as_str() {
                    "name" => name(x)?,
                    "type" | "value" => shift(x)?,
                    "levelParams" | "all" => x.as_array_mut().ok_or("names")?.iter_mut().try_for_each(name)?,
                    _ => {}
                }
            }
        } else {
            return Err(format!("unexpected replay record {r}"));
        }
        out.push_str(&r.to_string());
        out.push('\n');
    }
    Ok((out, params))
}

pub(crate) fn feed(input: &mut Input, records: &str) -> Result<(), String> {
    let text = format!("{META}{records}");
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| input.read(text.as_bytes(), None)))
        .map_err(|_| "kernel panic".to_string())?
        .map_err(|e| e.to_string())
}

pub fn run(export: &str, corpus: &str, fragments: &str, out: &str) -> i32 {
    let threads = std::env::var("KERNEL_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(std::num::NonZeroUsize::new(4).expect("4 is positive"));
    let from: usize = std::env::var("LEAP_GATE_FROM").ok().map_or(0, |v| v.parse().expect("LEAP_GATE_FROM"));
    let mut blocks = blocks(fragments);
    // The replays' auxiliary constants of the corpus lines the blocks are for.
    let lines: Vec<String> = std::fs::read_to_string(corpus).expect("corpus").lines().map(String::from).collect();
    for b in &mut blocks {
        let line: Value = serde_json::from_str(&lines[b.index as usize]).expect("corpus line");
        assert_eq!(name_str(&line["name"]), b.target, "fragments of another corpus");
        b.replay = line.get("replayAux").map(|r| r.as_array().expect("replayAux").clone());
    }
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
    let replay_prefix = format!("leap.gate.d{}.replay", b.index);
    let hidden = |c: &str| is_hidden(&b.target, c) || b.aux.iter().any(|a| a == c) || c.starts_with(&replay_prefix);
    let replay_params = match &b.replay {
        Some(recs) => {
            let (records, params) = replay_records(recs, &b.aux, b.index).map_err(|e| ("replay", e))?;
            feed(input, &records).map_err(|e| ("replay", e))?;
            Some(params)
        }
        None => None,
    };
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
                let reference = match &replay_params {
                    Some(ps) => Some(ps.get(&name).cloned().ok_or(("aux", format!("{name} is not a constant the replay added")))?),
                    None => stock_params(input, stock.as_array().expect("name")),
                };
                match reference {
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
