//! The gate of the term-elab benchmark (bench/term-elab.md), in the corpus driver's process: leap-kernel checks each
//! elaborated declaration against Mathlib, its terms converted through the kernel's typed interface
//! (`crate::kernel`), and the declaration is compared with stock's under the compatibility contract.
//!
//! The kernel's base is stock's export, trusted (its snapshot). A block is one corpus declaration (its line `I`): the
//! target, the constants its command added besides it (`aux`), the elaboration's error if it failed, and its parts,
//! each one declaration the kernel checks:
//!
//! - `aux`: an auxiliary declaration the elaborator made, under a name of its own (`leap.gate.dI.auxK`) that the
//!   later parts mention;
//! - `decl`: the elaborated declaration, as `leap.gate.dI`.
//!
//! Once the kernel accepts the parts, the declaration is compared with the stock constant (the export's, as the
//! elaborator's environment holds it; the kernel's copy has its levels simplified) under the contract: its type exactly, and unless it is a theorem or an opaque constant its value
//! exactly, both up to a renaming of auxiliary declarations. Exactly is Lean's `==` on terms: binder names and kinds
//! and metadata do not count. An auxiliary declaration is one whose name is internal (`Name.isInternal`: a component
//! starting with `_`), names a matcher or a declaration under one (a component `match_N`) or has macro scopes; a constant of ours of such a name corresponds to the stock constant at the
//! same place, one stock constant to each of ours, and each such pair is compared in turn (its type, and its value
//! when stock's is a definition). The other constants the command added are compared with stock's of their name, when the
//! environment has one. A theorem's proof is checked by the kernel only.
//!
//! A declaration passes when the kernel accepts all parts, the comparisons hold, the universe parameters of each
//! compared declaration are those of the stock constant, and neither the `decl` nor an `aux` part mentions the stock
//! target or a constant the command added (`is_hidden`, `aux`). A block is one transaction of the kernel's input: a
//! declaration that fails leaves nothing behind. The driver writes one verdict line per block, with the CPU seconds
//! its check took.
//!
//! A block whose check takes more than `BUDGET_SECS` CPU seconds gets the verdict stage `timeout`, and one whose
//! check panics the stage of the part it was at with the reason `kernel panic`: the watchdog or the panic hook
//! writes it and re-executes the driver with `LEAP_RUN_FROM` set to the next corpus line, which appends the remaining
//! lines' results. The lines after a restart are elaborated without the cross-declaration caches the earlier lines
//! filled. A crash the process cannot outlive (a stack overflow, running out of memory) ends the elaboration of the
//! remaining lines too.
use crate::env::{Const, Env, Hints, Kind, Store};
use crate::expr::{E, Expr};
use crate::name::Name;
use std::collections::HashMap;
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// The CPU seconds one declaration's check may take. Every declaration that passes takes far less.
const BUDGET_SECS: u64 = 120;
/// `/proc` reports CPU time in these ticks per second on Linux.
const TICKS_PER_SEC: u64 = 100;
const NONE: usize = usize::MAX;
/// The stages a block's check goes through, by number for the watch: the stock target's lookup, the parts', then
/// the comparisons with stock.
const STAGES: [&str; 7] = ["stock", "decl", "aux", "ty", "val", "auxty", "auxval"];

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

/// Whether `n` names an auxiliary declaration, matched by renaming: internal, a matcher's or macro-scoped.
fn renamable(st: &Store, n: Name) -> bool {
    crate::build::equiv::auxiliary(&st.names, n)
}

/// The comparison of a block's declarations with stock's: our constants by their own names, the renaming of our
/// auxiliary declarations to stock's (both ways), and the pairs still to compare.
struct Compare<'a> {
    ours: HashMap<Name, &'a Const>,
    map: HashMap<Name, Name>,
    back: HashMap<Name, Name>,
    todo: Vec<(Name, Name)>,
    seen: rustc_hash::FxHashSet<(Expr, Expr)>,
}

impl Compare<'_> {
    /// Whether our constant `a` stands for stock's `b`: by name, or for an auxiliary declaration of ours by the
    /// renaming, extended (and the pair queued) at its first occurrence.
    fn name(&mut self, st: &Store, a: Name, b: Name) -> bool {
        if let Some(&m) = self.map.get(&a) {
            return m == b;
        }
        if !self.ours.contains_key(&a) || !(renamable(st, a) && renamable(st, b)) {
            return a == b;
        }
        if self.back.get(&b).is_some_and(|&x| x != a) {
            return false;
        }
        self.map.insert(a, b);
        self.back.insert(b, a);
        self.todo.push((a, b));
        true
    }

    /// The first pair of differing subterms of our `a` and stock's `b` under Lean's `==` (binder names and kinds and
    /// metadata ignored) and the renaming, with the pairs of terms that enclose it, innermost first; `None` when they
    /// agree.
    fn diff(&mut self, st: &Store, a: Expr, b: Expr) -> Option<((Expr, Expr), Vec<(Expr, Expr)>)> {
        // The pairs met, each with the index of the pair enclosing it and whether it is that application's function.
        let mut nodes: Vec<((Expr, Expr), usize, bool)> = Vec::new();
        let mut todo = vec![((a, b), usize::MAX, false)];
        // The enclosing pairs, but for an application's function part (the applications' spines collapse).
        let ancestors = |nodes: &[((Expr, Expr), usize, bool)], mut i: usize| {
            let mut out = Vec::new();
            while i != usize::MAX {
                if !nodes[i].2 {
                    out.push(nodes[i].0);
                }
                i = nodes[i].1;
            }
            out
        };
        while let Some(((a, b), parent, is_fn)) = todo.pop() {
            if !self.seen.insert((a, b)) {
                continue;
            }
            nodes.push(((a, b), parent, is_fn));
            let at = nodes.len() - 1;
            let mut push = |todo: &mut Vec<_>, xs: &[(Expr, Expr)]| todo.extend(xs.iter().map(|&x| (x, at, false)));
            let ex = &st.ex;
            let same = match (ex.get(a), ex.get(b)) {
                (E::MData(_, x), _) => {
                    todo.push(((x, b), parent, is_fn));
                    true
                }
                (_, E::MData(_, y)) => {
                    todo.push(((a, y), parent, is_fn));
                    true
                }
                (E::BVar(i), E::BVar(j)) | (E::FVar(i), E::FVar(j)) | (E::MVar(i), E::MVar(j)) => i == j,
                (E::Sort(u), E::Sort(v)) => u == v,
                (E::Const(c, us), E::Const(d, vs)) => st.lv.list_get(us) == st.lv.list_get(vs) && self.name(st, c, d),
                (E::App(f, x), E::App(g, y)) => {
                    todo.push(((f, g), at, true));
                    push(&mut todo, &[(x, y)]);
                    true
                }
                (E::Lam(_, _, t, e), E::Lam(_, _, s, f)) | (E::Pi(_, _, t, e), E::Pi(_, _, s, f)) => {
                    push(&mut todo, &[(t, s), (e, f)]);
                    true
                }
                (E::Let(_, t, v, e, _), E::Let(_, s, w, f, _)) => {
                    push(&mut todo, &[(t, s), (v, w), (e, f)]);
                    true
                }
                (E::Proj(n, i, x), E::Proj(m, j, y)) => {
                    push(&mut todo, &[(x, y)]);
                    n == m && ex.proj_index_eq(i, j)
                }
                (E::Nat(x), E::Nat(y)) => x == y,
                (E::BigNat(i), E::BigNat(j)) => ex.bignats[i as usize] == ex.bignats[j as usize],
                (E::Str(i), E::Str(j)) => ex.strs[i as usize] == ex.strs[j as usize],
                _ => false,
            };
            if !same {
                return Some(((a, b), ancestors(&nodes, parent)));
            }
        }
        None
    }

    /// Our declaration `c` against stock's `stock` in `env`: universe parameters, the type, and the value when stock's
    /// is a definition (stock adds an instance of a proposition as a theorem, whose value is a proof). A stock constant
    /// outside the environment is not compared (the kernel checked ours).
    fn decl(&mut self, env: &Env, st: &Store, c: &Const, stock: Name, stages: (&'static str, &'static str)) -> Result<(), (&'static str, String)> {
        let Some(s) = env.get(st, stock) else { return Ok(()) };
        let (params, ty) = (s.lparams.clone(), s.ty);
        let value = match s.kind {
            Kind::Def { value, .. } => Some(value),
            _ => None,
        };
        if c.lparams != params {
            let show = |ps: &[Name]| ps.iter().map(|&p| st.names.display(p)).collect::<Vec<_>>();
            return Err(("lparams", format!("{} {:?} vs stock {:?}", st.names.display(stock), show(&c.lparams), show(&params))));
        }
        let at = |st: &Store, what: &str, ((x, y), up): ((Expr, Expr), Vec<(Expr, Expr)>)| {
            let show = |e, d| crate::build::equiv::show_expr(st, e, d);
            let mut r = format!("{} {what}: ours {} vs stock {}", st.names.display(stock), show(x, 6), show(y, 6));
            // The enclosing applications that differ in their arguments, a few levels up.
            for (px, py) in up.into_iter().take(3) {
                r.push_str(&format!(" in ours {} vs stock {}", show(px, 3), show(py, 3)));
            }
            r
        };
        if let Some(d) = self.diff(st, c.ty, ty) {
            return Err((stages.0, at(st, "type", d)));
        }
        if matches!(c.kind, Kind::Thm { .. } | Kind::Opaque { .. }) {
            return Ok(());
        }
        match (env.value(st, c), value) {
            (Some(v), Some(w)) => match self.diff(st, v, w) {
                Some(d) => Err((stages.1, at(st, "value", d))),
                None => Ok(()),
            },
            _ => Ok(()),
        }
    }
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
    pub fn check(&mut self, st: &Store, env: &Env, b: &Block) {
        let name = st.names.display(b.target);
        *self.watch.name.lock().unwrap() = name.clone();
        self.watch.stage.store(0, Ordering::SeqCst);
        self.watch.start.store(cpu_ticks(), Ordering::SeqCst);
        self.watch.current.store(b.index, Ordering::SeqCst);
        let watch = self.watch.clone();
        let verdict = self.kernel.block(|k| check(k, st, env, b, &watch), |e| ("decl", e));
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
fn check(k: &mut crate::kernel::Kernel, st: &Store, env: &Env, b: &Block, watch: &Watch) -> Result<(), (&'static str, String)> {
    if let Some(e) = &b.error {
        return Err(("elab", e.clone()));
    }
    let target = st.names.display(b.target);
    if k.params(st, b.target).is_none() {
        return Err(("stock", format!("unknown constant {target}")));
    }
    let aux: Vec<String> = b.aux.iter().map(|&a| st.names.display(a)).collect();
    // The gate constants a declaration may mention: the target's (`leap.gate.dI`) and the line's auxiliary
    // declarations (`leap.gate.dI.auxK`), not another line's.
    let me = format!("leap.gate.d{}", b.index);
    let own_aux = format!("{me}.aux");
    let hidden = |c: &str| is_hidden(&target, c) || aux.iter().any(|a| a == c) || (c.starts_with("leap.gate.") && c != me && !c.starts_with(&own_aux));
    let at = |stage: &str| watch.stage.store(STAGES.iter().position(|t| *t == stage).expect("a stage"), Ordering::SeqCst);
    let mut renames: HashMap<Name, Name> = HashMap::new();
    // Our declarations under their own names: the target's and the auxiliary ones'.
    let mut ours: Vec<(Name, &Const)> = Vec::new();
    // The current part's stage and the constant its declaration stands for, and whether it has its declaration.
    let (mut stage, mut own, mut declared) = ("", None, true);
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
                (stage, own, declared) = match *s {
                    "decl" => ("decl", Some(b.target), false),
                    "aux" => ("aux", Some(x.ok_or(("aux", "no name".to_string()))?), false),
                    _ => return Err(("parts", format!("unknown part {s}"))),
                };
                at(stage);
                continue;
            }
            Step::Decl(_) if declared => return Err(("parts", "a declaration outside a part of its own".to_string())),
            Step::Decl(d) => d,
        };
        declared = true;
        let mut consts = Vec::new();
        constants(st, &renames, d.ty, &mut consts);
        if let Some(v) = d.ready_value() {
            constants(st, &renames, v, &mut consts);
        }
        if let Some(c) = consts.iter().map(|&c| st.names.display(c)).find(|c| hidden(c)) {
            return Err(("hidden", format!("mentions {c}")));
        }
        ours.push((own.expect("a part's constant"), d));
        k.part(st, d).map_err(|e| (stage, e))?;
    }
    if !declared {
        return Err((stage, "no declaration record".to_string()));
    }
    let Some(&(_, decl)) = ours.iter().find(|(n, _)| *n == b.target) else { return Err(("decl", "no decl part".to_string())) };
    // The comparisons with stock: the target, the auxiliary declarations it leads to, then the other constants the
    // command added by their names.
    let mut cmp = Compare { ours: ours.iter().copied().collect(), map: HashMap::new(), back: HashMap::new(), todo: Vec::new(), seen: Default::default() };
    cmp.map.insert(b.target, b.target);
    at("ty");
    cmp.decl(env, st, decl, b.target, ("ty", "val"))?;
    at("auxty");
    loop {
        while let Some((a, s)) = cmp.todo.pop() {
            let c = cmp.ours[&a];
            cmp.decl(env, st, c, s, ("auxty", "auxval"))?;
        }
        let Some(&(a, c)) = ours.iter().find(|(a, _)| !cmp.map.contains_key(a) && !renamable(st, *a)) else { break };
        cmp.map.insert(a, a);
        cmp.back.insert(a, a);
        cmp.decl(env, st, c, a, ("auxty", "auxval"))?;
    }
    Ok(())
}

/// A gate part's declaration, as the export writes them: a definition with regular hints, a theorem, an opaque
/// constant or an axiom, all safe.
pub fn decl(name: Name, lparams: &[Name], ty: Expr, value: Expr, kind: Part) -> Const {
    let kind = match kind {
        Part::Def => Kind::Def { value, hints: Hints::Regular(1), all: crate::env::Block::Alone, partial: false },
        Part::Thm => Kind::Thm { value: value.into(), all: crate::env::Block::Alone },
        Part::Opaque => Kind::Opaque { value, all: crate::env::Block::Alone },
        Part::Axiom => Kind::Axiom,
    };
    Const { name, lparams: lparams.to_vec(), ty, kind, unsafe_: false }
}

/// The kinds of a part's declaration.
pub enum Part {
    Def,
    Thm,
    Opaque,
    Axiom,
}
