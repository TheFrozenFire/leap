//! The gate of the term-elab benchmark (bench/term-elab.md), in the corpus driver's process: leap-kernel checks each
//! elaborated declaration against Mathlib, its terms converted through the kernel's typed interface
//! (`crate::kernel`).
//!
//! The kernel's base is stock's export, trusted (its snapshot); the corpus line's replay records are trusted too. A
//! block is one corpus declaration (its line `I`): the target, the constants its command added besides it (`aux`),
//! the elaboration's error if it failed, and its parts, each one declaration. Each auxiliary declaration the
//! elaborator made comes as three parts (the last for definitions only), with the stock constant it stands for:
//!
//! - `aux`: the auxiliary declaration, under a name of its own that the later parts mention;
//! - `auxty`: the check that its type is definitionally equal to the stock constant's;
//! - `auxval`: the check that its value is definitionally equal to the stock constant's.
//!
//! The target's parts come where the command added the target among its auxiliary declarations, and the later parts
//! mention it as `leap.gate.dI`:
//!
//! - `decl`: the elaborated declaration `leap.gate.dI`;
//! - `ty`: `leap.gate.dI.ty : T := @X.{us}`, which checks that the elaborated type `T` is definitionally equal to
//!   the type of the stock declaration `X`;
//! - `val` (not for theorems and opaque constants): `leap.gate.dI.val : ∀ P : T → Prop, P X → P v := fun _ h => h`,
//!   which checks that the elaborated value `v` is definitionally equal to `X`'s value.
//!
//! When the corpus line carries the auxiliary constants stock's replay of it added (`replayAux`), those are the
//! constants the command added, and the one an auxiliary declaration stands for is the replay's of that name: the gate
//! adds them first, each `X` under the gate name `leap.gate.dI.replay ++ X`, and the `auxty` and `auxval` parts
//! mention them by those names. The original build can name them otherwise (a matcher `match_3` of the replay can be
//! the original's `match_5`, and the original can lack one the replay made), so the export's constant of the same
//! name need not be the one the line's elaboration makes. For a line without them, the constants the command added
//! are `aux` and the one an auxiliary declaration stands for is the export's constant of that name. An auxiliary
//! declaration whose export constant is not in the environment (the environment holds the closure of the targets, so
//! a matcher used only in a theorem's proof can be missing) is checked by the kernel alone: its `auxty` and `auxval`
//! parts are skipped. Only a theorem's proof can need such a constant, and for theorems only the type is compared.
//!
//! An opaque constant (a `partial def`) is checked like a theorem: its value can influence nothing definitionally,
//! and the kernel keeps no value of the stock one to compare with.
//!
//! A declaration passes when the kernel accepts all parts, the universe parameters of `leap.gate.dI` and of each
//! auxiliary declaration are those of the stock constant, each auxiliary declaration stands for a constant the
//! command added, and neither the `decl` nor an `aux` part mentions `X`, a constant the command added (`is_hidden`,
//! `aux`) or one of the replay's. A block is one transaction of the kernel's input: a declaration that fails leaves
//! nothing behind. The driver writes one verdict line per block, with the CPU seconds its check took.
//!
//! A block whose check takes more than `BUDGET_SECS` CPU seconds gets the verdict stage `timeout`, and one whose
//! check panics the stage of the part it was at with the reason `kernel panic`: the watchdog or the panic hook
//! writes it and re-executes the driver with `LEAP_RUN_FROM` set to the next corpus line, which appends the remaining
//! lines' results. The lines after a restart are elaborated without the cross-declaration caches the earlier lines
//! filled. A crash the process cannot outlive (a stack overflow, running out of memory) ends the elaboration of the
//! remaining lines too.
use crate::env::{Const, Hints, Kind, Store};
use crate::expr::{E, Expr};
use crate::level::LNode;
use crate::name::Name;
use serde_json::Value;
use std::collections::HashMap;
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// The CPU seconds one declaration's check may take. Every declaration that passes takes far less.
const BUDGET_SECS: u64 = 120;
/// `/proc` reports CPU time in these ticks per second on Linux.
const TICKS_PER_SEC: u64 = 100;
const NONE: usize = usize::MAX;
/// The stages a block's check goes through, by number for the watch: the stock target's lookup, the replay's
/// records, then the parts'.
const STAGES: [&str; 8] = ["stock", "replay", "decl", "ty", "val", "aux", "auxty", "auxval"];

/// The process's CPU time in ticks (`utime + stime` of `/proc/self/stat`).
fn cpu_ticks() -> u64 {
    let stat = std::fs::read_to_string("/proc/self/stat").expect("/proc/self/stat");
    let fields: Vec<&str> = stat[stat.rfind(')').expect("stat") + 2..].split(' ').collect();
    // Fields 14 and 15 of the line, counted from the state, the third.
    fields[11].parse::<u64>().expect("utime") + fields[12].parse::<u64>().expect("stime")
}

/// One step of a block, as the driver makes it.
pub enum Step {
    /// A part begins: its stage (one of `STAGES`), and for an `aux` part the stock constant it stands for.
    Part(&'static str, Option<Name>),
    /// The part's declaration.
    Decl(Const),
    /// The constant `from` is declared as `to` in the later parts.
    Rename(Name, Name),
}

/// A corpus line's block.
pub struct Block<'a> {
    pub index: usize,
    pub target: Name,
    /// The constants the target's command added besides it.
    pub aux: &'a [Name],
    pub error: Option<String>,
    pub steps: Vec<Step>,
    /// The corpus line's `replayAux`, if it has one.
    pub replay: Option<&'a [Value]>,
}

/// The block being checked (its corpus line, or `NONE`), the stage it is at, and the CPU ticks when its check began.
struct Watch {
    current: AtomicUsize,
    name: Mutex<String>,
    stage: AtomicUsize,
    start: AtomicU64,
}

pub struct Gate {
    kernel: crate::kernel::Kernel,
    out: Arc<Mutex<std::io::BufWriter<std::fs::File>>>,
    watch: Arc<Watch>,
}

/// Whether `c` is `target` or an auxiliary declaration Lean makes for it: a name under it with an internal
/// component, a matcher, an abstracted proof, an equation lemma, or a functional induction or cases principle.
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

/// The constants term `e` mentions, each under the name the renames give it.
fn constants(st: &Store, renames: &HashMap<Name, Name>, e: Expr, out: &mut Vec<Name>) {
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !seen.insert(x) {
            continue;
        }
        match st.get(x) {
            E::Const(c, _) => out.push(renames.get(&c).copied().unwrap_or(c)),
            E::App(f, a) => todo.extend([f, a]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
            E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
            _ => {}
        }
    }
}

/// Whether term `e` is the constant `name` at the universe parameters `params`, in order.
fn is_const(st: &Store, renames: &HashMap<Name, Name>, e: Expr, name: &str, params: &[Name]) -> bool {
    let E::Const(c, us) = st.get(e) else { return false };
    let us = st.lv.list_get(us);
    st.names.display(renames.get(&c).copied().unwrap_or(c)) == name
        && us.len() == params.len()
        && us.iter().zip(params).all(|(&u, p)| matches!(st.lv.get(u), LNode::Param(n) if n == *p))
}

/// Whether a `ty` or `auxty` declaration compares with `name`: its value is the constant at its universe parameters.
fn checks_type(st: &Store, renames: &HashMap<Name, Name>, d: &Const, name: &str) -> bool {
    d.value().is_some_and(|v| is_const(st, renames, v, name, &d.lparams))
}

/// Whether a `val` or `auxval` declaration compares with `name`: its type is `∀ P, P X → P v` with `X` the constant
/// at its universe parameters.
fn checks_value(st: &Store, renames: &HashMap<Name, Name>, d: &Const, name: &str) -> bool {
    let E::Pi(_, _, _, inner) = st.get(d.ty) else { return false };
    let E::Pi(_, _, px, _) = st.get(inner) else { return false };
    let E::App(p, x) = st.get(px) else { return false };
    matches!(st.get(p), E::BVar(0)) && is_const(st, renames, x, name, &d.lparams)
}

/// The records of a corpus line's `replayAux` (lean4export records numbered from 1) numbered from `base`, with each
/// constant `X` they declare under its gate name `leap.gate.dI.replay ++ X`, and the universe parameters of each
/// constant by its name.
fn replay_records(recs: &[Value], index: u64) -> Result<(String, HashMap<String, Vec<String>>), String> {
    let base = (1u64 << 41) + (index << 28);
    let mut fresh = base + (1 << 27);
    let mut names: HashMap<u64, String> = HashMap::new();
    // Each name's last component, as the field of its name record (`str` or `num`), and its prefix.
    let mut parts: HashMap<u64, (&'static str, Value, u64)> = HashMap::new();
    let mut out = String::new();
    for r in recs {
        if let Some(i) = r.get("in") {
            let i = i.as_u64().ok_or("name index")?;
            let (field, c) = if let Some(c) = r.get("str") { ("str", c) } else { ("num", r.get("num").ok_or("name record")?) };
            let part = c.get("str").and_then(|s| s.as_str()).map_or_else(|| c["i"].to_string(), String::from);
            let pre = c["pre"].as_u64().ok_or("name prefix")?;
            let n = if pre == 0 { part } else { format!("{}.{}", names[&pre], part) };
            names.insert(i, n);
            parts.insert(i, (field, c.get(if field == "str" { "str" } else { "i" }).cloned().unwrap_or(Value::Null), pre));
        }
    }
    // The gate names of the declared constants, as name records after the ones the line numbers.
    let mut new_name = |out: &mut String, field: &str, part: Value, pre: u64| -> u64 {
        let id = fresh;
        fresh += 1;
        let c = if field == "str" { serde_json::json!({"pre": pre, "str": part}) } else { serde_json::json!({"pre": pre, "i": part}) };
        out.push_str(&serde_json::json!({"in": id, field: c}).to_string());
        out.push('\n');
        id
    };
    let mut prefix = 0;
    for p in ["leap".to_string(), "gate".to_string(), format!("d{index}"), "replay".to_string()] {
        prefix = new_name(&mut out, "str", p.into(), prefix);
    }
    let mut renamed: HashMap<u64, u64> = HashMap::new();
    for r in recs {
        let Some((_, d)) = r.as_object().and_then(|o| o.iter().find(|(k, _)| matches!(k.as_str(), "def" | "thm" | "opaque" | "axiom"))) else { continue };
        let i = d["name"].as_u64().ok_or("declaration name")?;
        let mut chain = Vec::new();
        let mut j = i;
        while j != 0 {
            chain.push(j);
            j = parts.get(&j).ok_or("declaration name")?.2;
        }
        let mut pre = prefix;
        for &j in chain.iter().rev() {
            let (field, part, _) = parts[&j].clone();
            pre = new_name(&mut out, field, part, pre);
        }
        renamed.insert(i, pre);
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
        } else if let Some((_, d)) = o.iter_mut().find(|(k, _)| matches!(k.as_str(), "def" | "thm" | "opaque" | "axiom")) {
            let d = d.as_object_mut().ok_or("declaration")?;
            let n = d["name"].as_u64().and_then(|i| names.get(&i)).cloned().ok_or("declaration name")?;
            let ps: Vec<String> = d["levelParams"].as_array().ok_or("levelParams")?.iter().map(|p| p.as_u64().and_then(|i| names.get(&i)).cloned().ok_or("level parameter")).collect::<Result<_, _>>()?;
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

/// One block's verdict line.
fn verdict_line(w: &Mutex<std::io::BufWriter<std::fs::File>>, index: usize, name: &str, ok: bool, stage: &str, reason: &str, secs: f64) {
    let line = serde_json::json!({"index": index, "name": name, "pass": ok, "stage": stage, "reason": reason, "cpu": secs});
    let mut w = w.lock().unwrap();
    writeln!(w, "{line}").unwrap();
    w.flush().unwrap();
}

/// Re-execute the driver from corpus line `from`.
fn restart(from: usize) -> ! {
    use std::os::unix::process::CommandExt;
    let e = std::process::Command::new(std::env::current_exe().expect("the driver's executable"))
        .args(std::env::args().skip(1))
        .env("LEAP_RUN_FROM", from.to_string())
        .exec();
    panic!("re-executing the driver: {e}");
}

impl Gate {
    /// The gate on the kernel's snapshot of stock's export `export`, with `KERNEL_THREADS` worker threads (4 by
    /// default), its verdicts written to `out`, appended to when `append`.
    pub fn new(export: &std::path::Path, out: &std::path::Path, append: bool) -> Gate {
        let threads = std::env::var("KERNEL_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(std::num::NonZeroUsize::new(4).expect("4 is positive"));
        let kernel = crate::kernel::Kernel::load(export, threads).unwrap_or_else(|e| panic!("{e}"));
        let file = if append { std::fs::OpenOptions::new().append(true).open(out) } else { std::fs::File::create(out) };
        let out = Arc::new(Mutex::new(std::io::BufWriter::new(file.expect("the gate's verdicts"))));
        let watch = Arc::new(Watch { current: AtomicUsize::new(NONE), name: Mutex::new(String::new()), stage: AtomicUsize::new(0), start: AtomicU64::new(0) });
        // Writes the verdict of a block over budget, or of one whose check panicked, then goes on from the next line.
        let claim = {
            let (watch, out) = (watch.clone(), out.clone());
            move |i: usize, stage: &str, reason: &str, secs: f64| {
                if i == NONE || watch.current.compare_exchange(i, NONE, Ordering::SeqCst, Ordering::SeqCst).is_err() {
                    return;
                }
                let name = watch.name.lock().map(|n| n.clone()).unwrap_or_default();
                verdict_line(&out, i, &name, false, stage, reason, secs);
                restart(i + 1);
            }
        };
        let on_panic = claim.clone();
        let w = watch.clone();
        let default = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let secs = (cpu_ticks().saturating_sub(w.start.load(Ordering::SeqCst))) as f64 / TICKS_PER_SEC as f64;
            on_panic(w.current.load(Ordering::SeqCst), STAGES[w.stage.load(Ordering::SeqCst)], &format!("kernel panic: {info}"), secs);
            default(info);
        }));
        let w = watch.clone();
        std::thread::spawn(move || loop {
            std::thread::sleep(std::time::Duration::from_secs(1));
            let i = w.current.load(Ordering::SeqCst);
            let start = w.start.load(Ordering::SeqCst);
            if i != NONE && cpu_ticks().saturating_sub(start) > BUDGET_SECS * TICKS_PER_SEC {
                claim(i, "timeout", &format!("gate timeout: over {BUDGET_SECS} CPU seconds"), BUDGET_SECS as f64);
            }
        });
        Gate { kernel, out, watch }
    }

    /// Check block `b` and write its verdict.
    pub fn check(&mut self, st: &Store, b: &Block) {
        let name = st.names.display(b.target);
        *self.watch.name.lock().unwrap() = name.clone();
        self.watch.stage.store(0, Ordering::SeqCst);
        self.watch.start.store(cpu_ticks(), Ordering::SeqCst);
        self.watch.current.store(b.index, Ordering::SeqCst);
        let watch = self.watch.clone();
        let verdict = self.kernel.block(|k| check(k, st, b, &watch), |e| ("decl", e));
        let start = self.watch.start.load(Ordering::SeqCst);
        let secs = cpu_ticks().saturating_sub(start) as f64 / TICKS_PER_SEC as f64;
        // The watchdog may have claimed this block already.
        if self.watch.current.compare_exchange(b.index, NONE, Ordering::SeqCst, Ordering::SeqCst).is_err() {
            loop {
                std::thread::park();
            }
        }
        let (ok, stage, reason) = match verdict {
            Ok(()) => (true, "", String::new()),
            Err((s, r)) => (false, s, r),
        };
        verdict_line(&self.out, b.index, &name, ok, stage, &reason, secs);
    }
}

/// A block's checks, in the kernel's transaction for it.
fn check(k: &mut crate::kernel::Kernel, st: &Store, b: &Block, watch: &Watch) -> Result<(), (&'static str, String)> {
    if let Some(e) = &b.error {
        return Err(("elab", e.clone()));
    }
    let target = st.names.display(b.target);
    let target_params = k.params(st, b.target).ok_or(("stock", format!("unknown constant {target}")))?;
    let aux: Vec<String> = b.aux.iter().map(|&a| st.names.display(a)).collect();
    // The gate constants a declaration may mention: the target's (`leap.gate.dI`) and the line's auxiliary
    // declarations (`leap.gate.dI.auxK`), not the replay's or another line's.
    let me = format!("leap.gate.d{}", b.index);
    let own_aux = format!("{me}.aux");
    let hidden = |c: &str| is_hidden(&target, c) || aux.iter().any(|a| a == c) || (c.starts_with("leap.gate.") && c != me && !c.starts_with(&own_aux));
    let at = |stage: &str| watch.stage.store(STAGES.iter().position(|t| *t == stage).expect("a stage"), Ordering::SeqCst);
    at("replay");
    let replay_params = match b.replay {
        Some(recs) => {
            let (records, params) = replay_records(recs, b.index as u64).map_err(|e| ("replay", e))?;
            k.read(&records).map_err(|e| ("replay", e))?;
            Some(params)
        }
        None => None,
    };
    let mut renames: HashMap<Name, Name> = HashMap::new();
    // The constant the last `aux` part's declaration is compared with.
    let mut reference = String::new();
    let mut seen_decl = false;
    // Whether the last `aux` part's stock constant is outside the environment: its checks against it are skipped.
    let mut unchecked = false;
    // The current part's stage and stock constant, and whether it has its declaration.
    let (mut stage, mut stock, mut declared) = ("", None, true);
    for step in &b.steps {
        let d = match step {
            Step::Rename(from, to) => {
                renames.insert(*from, *to);
                k.rename(*from, *to);
                continue;
            }
            Step::Part(s, x) => {
                if !declared {
                    return Err((stage, "no declaration record".to_string()));
                }
                if !STAGES[2..].contains(s) {
                    return Err(("parts", format!("unknown part {s}")));
                }
                (stage, stock, declared) = (*s, *x, false);
                at(s);
                continue;
            }
            Step::Decl(_) if declared => return Err(("parts", "a declaration outside a part of its own".to_string())),
            Step::Decl(d) => d,
        };
        declared = true;
        if unchecked && (stage == "auxty" || stage == "auxval") {
            continue;
        }
        // A comparison part compares with its reference: the stock target, or the constant the last `aux` part's
        // declaration stands for.
        let compares = match stage {
            "ty" => checks_type(st, &renames, d, &target),
            "val" => checks_value(st, &renames, d, &target),
            "auxty" => checks_type(st, &renames, d, &reference),
            "auxval" => checks_value(st, &renames, d, &reference),
            _ => true,
        };
        if !compares {
            return Err((stage, "not a comparison with its reference".to_string()));
        }
        if stage == "decl" || stage == "aux" {
            let params: Vec<String> = d.lparams.iter().map(|&p| st.names.display(p)).collect();
            let expected = if stage == "decl" {
                seen_decl = true;
                target_params.clone()
            } else {
                let stock = stock.ok_or(("aux", "no stock constant".to_string()))?;
                let name = st.names.display(stock);
                let stock_ps = match &replay_params {
                    Some(ps) => {
                        reference = format!("{me}.replay.{name}");
                        Some(ps.get(&name).cloned().ok_or_else(|| {
                            let ours: Vec<String> = b.steps.iter().filter_map(|s| match s {
                                Step::Part("aux", Some(a)) => Some(st.names.display(*a)),
                                _ => None,
                            }).collect();
                            let mut replay: Vec<&String> = ps.keys().collect();
                            replay.sort();
                            ("aux", format!("{name} is not a constant the command added (ours: {ours:?}; the replay's: {replay:?})"))
                        })?)
                    }
                    None => {
                        if !aux.contains(&name) {
                            return Err(("aux", format!("{name} is not a constant the command added")));
                        }
                        reference = name.clone();
                        k.params(st, stock)
                    }
                };
                match stock_ps {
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
            let mut consts = Vec::new();
            constants(st, &renames, d.ty, &mut consts);
            if let Some(v) = d.value() {
                constants(st, &renames, v, &mut consts);
            }
            if let Some(c) = consts.iter().map(|&c| st.names.display(c)).find(|c| hidden(c)) {
                return Err(("hidden", format!("mentions {c}")));
            }
        }
        k.part(st, d).map_err(|e| (stage, e))?;
    }
    if !declared {
        return Err((stage, "no declaration record".to_string()));
    }
    if !seen_decl {
        return Err(("decl", "no decl part".to_string()));
    }
    Ok(())
}

/// A gate part's declaration, as the export writes them: a definition with regular hints, a theorem or an opaque
/// constant, all safe.
pub fn decl(name: Name, lparams: &[Name], ty: Expr, value: Expr, kind: Part) -> Const {
    let kind = match kind {
        Part::Def => Kind::Def { value, hints: Hints::Regular(1) },
        Part::Thm => Kind::Thm { value },
        Part::Opaque => Kind::Opaque { value },
    };
    Const { name, lparams: lparams.to_vec(), ty, kind, unsafe_: false }
}

/// The kinds of a part's declaration.
pub enum Part {
    Def,
    Thm,
    Opaque,
}
