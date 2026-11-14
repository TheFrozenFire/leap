//! Lean's `Simp.mainCore` on the native simp. The simp context Lean code hands it maps onto a native one: its
//! simp sets are the extensions' states with theorems added and erased, found by comparing persistent maps with
//! the sets' states (shared subtrees skipped by identity); the simprocs and the discharger of `Simp.mkMethods`
//! that the native simp does not implement are Lean functions it calls back. A context that does not map (other
//! methods, a configuration the native simp lacks) runs from IR, and the run log counts why.
use super::handles::{expr, to_expr};
use super::syntax::native_name;
use super::phm::{phm_all, phm_diff, phm_empty};
use super::{MetaHost, boundary, env, state};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::simp::{SRes, SimpCfg, SimpCtx, Step};
use crate::meta::discr::Key;
use crate::name::Name;
use lean_rt::interp::{Own, R, Rt, trap};
use lean_rt::name::{NameKey, name_eq};
use lean_rt::obj::*;
use rustc_hash::FxHashMap;
use std::rc::Rc;
use std::hash::{Hash, Hasher};

type H<C> = MetaHost<C>;

pub(super) mod trie;

/// A Lean function of a `mainCore` call (a closure, one reference held) with the call's `SimpM` and `MetaM`
/// context: methods, `Simp.Context`, `Simp.State` reference, `Meta.Context`, `Meta.State` reference,
/// `Core.Context`, `Core.State` reference (references held), and the number of synchronized versions at entry.
pub struct LeanFn {
    f: O,
    env: Rc<SimpEnv>,
}

struct SimpEnv {
    objs: [O; 7],
    versions: usize,
    /// Pin the entry checkpoint while callbacks refer to its version index.
    mctx: O,
}

impl Drop for SimpEnv {
    fn drop(&mut self) {
        dec(self.mctx);
        for &o in &self.objs {
            dec(o);
        }
    }
}

impl Drop for LeanFn {
    fn drop(&mut self) {
        dec(self.f);
    }
}

/// A discharger written in Lean.
#[derive(Clone)]
pub struct LeanDisch(Rc<LeanFn>);

/// A simproc (or `dsimproc`) written in Lean, with the keys it is indexed by.
#[derive(Clone)]
pub struct LeanSimproc {
    pub name: Name,
    pub post: bool,
    pub dsimp: bool,
    pub keys: Vec<Key>,
    pub h: Rc<LeanFn>,
}

/// Why `mainCore` calls ran from IR, and how many ran on the native simp.
#[derive(Default)]
pub struct Counts {
    /// Calls and instructions (those of callbacks included), and the instructions mapping took.
    pub native: (u64, u64),
    pub mapping: u64,
    /// Callbacks: calls, instructions before (the contexts), in Lean code, after (synchronization).
    pub callbacks: (u64, u64, u64, u64),
    pub fallback: FxHashMap<String, (u64, u64)>,
}

/// Lean's `BEq Origin`: declarations by name and direction, the others by key.
fn origin_eq(a: O, b: O) -> bool {
    unsafe {
        if tag(a) != tag(b) {
            return false;
        }
        if tag(a) == 0 {
            return name_eq(ctor_get(a, 0), ctor_get(b, 0)) && *ctor_scalar(a, 1, 1) == *ctor_scalar(b, 1, 1);
        }
        name_eq(ctor_get(a, 0), ctor_get(b, 0))
    }
}

/// `DiscrTree.Key` equality.
fn key_eq(a: O, b: O) -> bool {
    unsafe {
        if is_scalar(a) || is_scalar(b) {
            return a == b;
        }
        if tag(a) != tag(b) {
            return false;
        }
        match tag(a) {
            2 => {
                let (la, lb) = (ctor_get(a, 0), ctor_get(b, 0));
                tag(la) == tag(lb) && lit_eq(ctor_get(la, 0), ctor_get(lb, 0))
            }
            3 | 4 => name_eq(ctor_get(a, 0), ctor_get(b, 0)) && nat_eq(ctor_get(a, 1), ctor_get(b, 1)),
            _ => name_eq(ctor_get(a, 0), ctor_get(b, 0)) && nat_eq(ctor_get(a, 1), ctor_get(b, 1)) && nat_eq(ctor_get(a, 2), ctor_get(b, 2)),
        }
    }
}

/// Borrowed discrimination-tree keys, with the same equality as the Lean-object comparison.
#[derive(Clone, Copy)]
struct TreeKey(O);

impl PartialEq for TreeKey {
    fn eq(&self, other: &Self) -> bool { key_eq(self.0, other.0) }
}
impl Eq for TreeKey {}
impl Hash for TreeKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        unsafe {
            let k = self.0;
            is_scalar(k).hash(state);
            if is_scalar(k) {
                k.hash(state);
                return;
            }
            tag(k).hash(state);
            match tag(k) {
                2 => {
                    let literal = ctor_get(k, 0);
                    tag(literal).hash(state);
                    let value = ctor_get(literal, 0);
                    let string = !is_scalar(value) && tag(value) == STRING;
                    string.hash(state);
                    if string { str_bytes(value).hash(state); } else { nat_value(value).hash(state); }
                }
                3 | 4 => {
                    NameKey(ctor_get(k, 0)).hash(state);
                    nat_value(ctor_get(k, 1)).hash(state);
                }
                _ => {
                    NameKey(ctor_get(k, 0)).hash(state);
                    nat_value(ctor_get(k, 1)).hash(state);
                    nat_value(ctor_get(k, 2)).hash(state);
                }
            }
        }
    }
}

/// A `Nat` object's value, when it fits `u64`.
fn nat_value(o: O) -> Option<u64> {
    if is_scalar(o) {
        return Some(unbx(o) as u64);
    }
    u64::try_from(unsafe { mpz_value(o) }).ok()
}

fn nat_eq(a: O, b: O) -> bool {
    a == b || nat_value(a) == nat_value(b)
}

fn lit_eq(a: O, b: O) -> bool {
    unsafe {
        if !is_scalar(a) && tag(a) == STRING {
            return !is_scalar(b) && tag(b) == STRING && str_bytes(a) == str_bytes(b);
        }
    }
    nat_eq(a, b)
}

/// The values a `DiscrTree` trie node `new` has that `old` lacks (by identity), children matched by key.
unsafe fn trie_added(old: Option<O>, new: O, out: &mut Vec<O>) {
    unsafe {
        if old == Some(new) {
            return;
        }
        let vs = ctor_get(new, 0);
        let ovs = old.map(|o| ctor_get(o, 0));
        if ovs != Some(vs) {
            for i in 0..array_size(vs) {
                let v = array_get(vs, i);
                if !ovs.is_some_and(|ovs| (0..array_size(ovs)).any(|j| array_get(ovs, j) == v)) {
                    out.push(v);
                }
            }
        }
        let cs = ctor_get(new, 1);
        if array_size(cs) == 0 { return; }
        let mut old_children = FxHashMap::default();
        if let Some(old) = old {
            let ocs = ctor_get(old, 1);
            for i in 0..array_size(ocs) {
                let child = array_get(ocs, i);
                old_children.entry(TreeKey(ctor_get(child, 0))).or_insert(ctor_get(child, 1));
            }
        }
        for i in 0..array_size(cs) {
            let c = array_get(cs, i);
            let (k, t) = (ctor_get(c, 0), ctor_get(c, 1));
            trie_added(old_children.get(&TreeKey(k)).copied(), t, out);
        }
    }
}

/// The values a `DiscrTree` (its root map) has that `old` lacks.
unsafe fn discr_added(old: Option<O>, new: O, out: &mut Vec<O>) {
    unsafe {
        let mut ch = Vec::new();
        let mut removed = false;
        phm_diff(old, new, &key_eq, &mut ch, &mut removed);
        for (_, t, ot) in ch {
            trie_added(ot, t, out);
        }
    }
}

/// The keys of a `Std.TreeSet` (`Impl.inner size k v l r`, or `leaf`, a scalar).
unsafe fn tree_keys(t: O, out: &mut Vec<O>) {
    unsafe {
        if is_scalar(t) {
            return;
        }
        tree_keys(ctor_get(t, 3), out);
        out.push(ctor_get(t, 1));
        tree_keys(ctor_get(t, 4), out);
    }
}

/// The entries of a `Std.HashMap` (`size`, `buckets` of `AssocList`s).
unsafe fn hashmap_entries(m: O) -> Vec<(O, O)> {
    let mut v = Vec::new();
    unsafe {
        let bs = ctor_get(m, 1);
        for i in 0..array_size(bs) {
            let mut l = array_get(bs, i);
            while !is_scalar(l) {
                v.push((ctor_get(l, 0), ctor_get(l, 1)));
                l = ctor_get(l, 2);
            }
        }
    }
    v
}

/// The state `σ` of a `ScopedEnvExtension` in `env`, when built: `PersistentEnvExtensionState.state` is the
/// `StateStack`, whose first `State` holds it.
fn scoped_state<C: Core>(rt: &mut Rt<H<C>>, sext: O, env: O) -> R<Option<env::State>> {
    let ext = unsafe { ctor_get(ctor_get(sext, 1), 0) };
    let Some(ps) = env::built_state(rt, ext, env)? else { return Ok(None) };
    unsafe {
        let stack = ctor_get(ctor_get(ps.0, 1), 0);
        if is_scalar(stack) {
            return Ok(None);
        }
        Ok(Some(env::State::retain(ctor_get(ctor_get(stack, 0), 0))))
    }
}

/// The value of the `IO.Ref` constant `n`.
fn ref_const<C: Core>(rt: &mut Rt<H<C>>, n: &str) -> R<O> {
    let Some(f) = rt.find(lean_rt::images::mk_name(n)) else { return trap(format!("no constant {n}")) };
    let r = rt.call(f, &[])? as O;
    Ok(unsafe { *cell_val(r) })
}

/// The built states of the extensions in the `IO.Ref (Std.HashMap Name ScopedEnvExtension)` constant `map`.
fn bases<C: Core>(rt: &mut Rt<H<C>>, map: &str, env: O) -> R<Vec<(O, env::State)>> {
    let m = ref_const(rt, map)?;
    let mut v = Vec::new();
    for (n, ext) in unsafe { hashmap_entries(m) } {
        if let Some(s) = scoped_state(rt, ext, env)? {
            v.push((n, s));
        }
    }
    Ok(v)
}

/// The base among `bases` that `t` extends with the fewest additions to the persistent map at field `set`:
/// its index (`None` for none) and the additions.
fn closest(bases: &[(O, env::State)], t: O, set: usize, eq: &impl Fn(O, O) -> bool) -> (Option<usize>, Vec<(O, O, Option<O>)>) {
    if let Some(i) = bases.iter().position(|(_, b)| b.0 == t) {
        return (Some(i), Vec::new());
    }
    let mut best: (Option<usize>, Vec<(O, O, Option<O>)>) = (None, Vec::new());
    unsafe {
        for (i, (_, b)) in bases.iter().enumerate() {
            let mut d = Vec::new();
            let mut removed = false;
            phm_diff(Some(ctor_get(b.0, set)), ctor_get(t, set), eq, &mut d, &mut removed);
            if !removed && d.is_empty() {
                return (Some(i), d);
            }
            if !removed && (best.0.is_none() || d.len() < best.1.len()) {
                best = (Some(i), d);
            }
        }
        if best.0.is_none() {
            let mut removed = false;
            phm_diff(None, ctor_get(t, set), eq, &mut best.1, &mut removed);
        }
    }
    best
}

/// What a `Simp.Context` and `Methods` map to, or why they do not.
struct Mapped {
    ctx: SimpCtx,
    /// Declarations: name, direction, whether post, priority.
    decls: Vec<(Name, bool, bool, u32)>,
    /// Theorem terms (references held), whether post, the key of their origin (what erases them), priority.
    terms: Vec<(O, bool, Name, u32)>,
}

fn unmapped<T>(why: &str) -> Result<T, String> {
    Err(why.to_string())
}

/// `Simp.Config` (three object fields, then a byte per `Bool` field): the native configuration.
fn config(cfg: O, max_discharge: u32) -> Result<SimpCfg, String> {
    let b = |i: usize| unsafe { *ctor_scalar(cfg, 3, i) };
    // Fields the native simp has no counterpart for, at their defaults.
    for (i, d, n) in [(2, 0, "singlePass"), (6, 0, "etaStruct"), (11, 0, "autoUnfold"), (14, 0, "ground"), (17, 1, "index"), (23, 1, "congrConsts"), (24, 1, "bitVecOfNat")] {
        if b(i) != d {
            return Err(format!("config {n}"));
        }
    }
    let reductions = [3, 4, 5, 7, 8].map(b);
    let neutral = match reductions {
        [1, 1, 1, 1, 1] => {
            if b(19) != 1 || b(21) != 1 || b(22) != 1 {
                return unmapped("config zetaUnused, zetaHave or letToHave");
            }
            false
        }
        [0, 0, 0, 0, 0] => true,
        _ => return unmapped("config reductions"),
    };
    let max_steps = nat_value(unsafe { ctor_get(cfg, 0) }).and_then(|n| u32::try_from(n).ok()).unwrap_or(u32::MAX);
    Ok(SimpCfg { max_steps, max_discharge_depth: max_discharge, dsimp: b(12) == 1, fail_if_unchanged: b(13) == 1, zeta_delta: b(16) == 1, neutral, iota: b(7) == 1, contextual: b(0) == 1, unfold_partial_app: b(15) == 1, decide: b(9) == 1, arith: b(10) == 1 })
}

/// The closure's function name, when `c` is one with `fixed` arguments.
fn closure_of<C: Core>(rt: &Rt<H<C>>, c: O, fixed: usize) -> Option<String> {
    unsafe {
        if is_scalar(c) || tag(c) != CLOSURE || closure_fixed(c) != fixed {
            return None;
        }
        Some(rt.name_of(closure_fun(c) as u32))
    }
}

/// Lean's `DiscrTree.Key` as the native one.
fn native_key<C: Core>(rt: &mut Rt<H<C>>, k: O) -> Result<Key, String> {
    unsafe {
        if is_scalar(k) {
            return Ok(match unbx(k) {
                0 => Key::Star,
                1 => Key::Other,
                _ => Key::Arrow,
            });
        }
        let n = |o: O| nat_value(o).and_then(|n| u32::try_from(n).ok()).ok_or("key arity".to_string());
        Ok(match tag(k) {
            2 => {
                let l = ctor_get(k, 0);
                if tag(l) == 1 {
                    Key::Str
                } else {
                    match nat_value(ctor_get(l, 0)) {
                        Some(v) => Key::Lit(v),
                        None => return unmapped("a key literal beyond u64"),
                    }
                }
            }
            3 => return unmapped("a key of a free variable"),
            4 => Key::Const(native_name(&mut rt.host, ctor_get(k, 0)), n(ctor_get(k, 1))?),
            _ => Key::Proj(native_name(&mut rt.host, ctor_get(k, 0)), n(ctor_get(k, 1))?, n(ctor_get(k, 2))?),
        })
    }
}

/// The simprocs a native simp does not run itself: Lean's `reduceIte` and `reduceDIte` simplify the condition
/// with Lean's simp, which the native ones do natively.
fn native_simproc(name: &str) -> bool {
    matches!(name, "reduceIte" | "reduceDIte")
}

fn map<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], senv: &Rc<SimpEnv>) -> Result<Mapped, String> {
    let (lctx_ctx, methods) = (a[1] as O, a[3] as O);
    let env = unsafe { ctor_get(*cell_val(a[7] as O), 0) };
    let tr = |t: lean_rt::interp::Trap| format!("meta layer: {}", t.0);
    unsafe {
        if *ctor_scalar(lctx_ctx, 10, 8) != 0 {
            return unmapped("inDSimp");
        }
    }
    let max_discharge = unsafe { *(ctor_scalar(lctx_ctx, 10, 0) as *const u32) };
    let cfg = config(unsafe { ctor_get(lctx_ctx, 0) }, max_discharge)?;
    // `Simp.mkMethods`: the default procedures over one simprocs array, and a discharger.
    let pre = closure_of(rt, unsafe { ctor_get(methods, 0) }, 1);
    let post = closure_of(rt, unsafe { ctor_get(methods, 1) }, 1);
    let dpre = closure_of(rt, unsafe { ctor_get(methods, 2) }, 1);
    let dpost = closure_of(rt, unsafe { ctor_get(methods, 3) }, 1);
    let defaults = ["Lean.Meta.Simp.preDefault._boxed", "Lean.Meta.Simp.postDefault._boxed", "Lean.Meta.Simp.dpreDefault._boxed", "Lean.Meta.Simp.dpostDefault._boxed"];
    if [pre, post, dpre, dpost].iter().zip(defaults).any(|(c, d)| c.as_deref() != Some(d)) {
        return unmapped("methods other than mkMethods'");
    }
    let simprocs = unsafe { *closure_args(ctor_get(methods, 0)) };
    if (1..4).any(|i| unsafe { *closure_args(ctor_get(methods, i)) } != simprocs) {
        return unmapped("methods over different simprocs");
    }
    let mut ctx = SimpCtx::new(Vec::new(), cfg);
    // The native simprocs run only as the simprocs array has them: all with the default set, else the ones listed.
    ctx.simprocs = false;
    ctx.discharge_depth = unsafe { *(ctor_scalar(lctx_ctx, 10, 4) as *const u32) };
    // Simp sets: the base set, theorems added (to the first set only, as the native simp has them) and erased,
    // declarations to unfold.
    let thms = unsafe { ctor_get(lctx_ctx, 6) };
    let simp_bases = bases(rt, "Lean.Meta.simpExtensionMapRef", env).map_err(tr)?;
    let (mut decls, mut terms) = (Vec::new(), Vec::new());
    for i in 0..unsafe { array_size(thms) } {
        let t = unsafe { array_get(thms, i) };
        let (base, _) = closest(&simp_bases, t, 2, &origin_eq);
        let b = base.map(|j| simp_bases[j].1.0);
        if let Some(j) = base {
            let n = native_name(&mut rt.host, simp_bases[j].0);
            // A set without theorems or declarations to unfold has no native index (the export has no entries).
            if rt.host.elab().m.info().simp_set(n).is_some() {
                ctx.sets.push(n);
            } else if !unsafe { phm_empty(ctor_get(simp_bases[j].1.0, 2)) && phm_empty(ctor_get(simp_bases[j].1.0, 3)) } {
                return Err(format!("simp set {} with no native index", rt.host.elab().m.st_ref().names.display(n)));
            }
        }
        let mut added = Vec::new();
        unsafe {
            discr_added(b.map(|b| ctor_get(b, 0)), ctor_get(t, 0), &mut added);
            discr_added(b.map(|b| ctor_get(b, 1)), ctor_get(t, 1), &mut added);
        }
        if !added.is_empty() && i > 0 {
            return unmapped("theorems added to a later simp set");
        }
        for th in added {
            let (prio, post, origin, lps, proof) = unsafe { (ctor_get(th, 3), *ctor_scalar(th, 5, 0) != 0, ctor_get(th, 4), ctor_get(th, 1), ctor_get(th, 2)) };
            let Some(prio) = nat_value(prio).and_then(|p| u32::try_from(p).ok()) else {
                return unmapped("a theorem priority beyond u32");
            };
            if unsafe { tag(origin) } == 0 {
                let n = native_name(&mut rt.host, unsafe { ctor_get(origin, 0) });
                let inv = unsafe { *ctor_scalar(origin, 1, 1) != 0 };
                if !decls.iter().any(|&(m, i, p, _)| (m, i, p) == (n, inv, post)) {
                    decls.push((n, inv, post, prio));
                }
            } else {
                if unsafe { array_size(lps) } > 0 {
                    return unmapped("a theorem term with universe parameters");
                }
                inc(proof);
                let key = native_name(&mut rt.host, unsafe { ctor_get(origin, 0) });
                terms.push((proof, post, key, prio));
            }
        }
        let mut erased = Vec::new();
        let mut removed = false;
        unsafe { phm_diff(b.map(|b| ctor_get(b, 4)), ctor_get(t, 4), &origin_eq, &mut erased, &mut removed) };
        for (o, _, _) in erased {
            // `Origin.key`: a declaration with its direction, a hypothesis or term by its name.
            let n = native_name(&mut rt.host, unsafe { ctor_get(o, 0) });
            if unsafe { tag(o) } == 0 {
                ctx.erased_dir.insert((n, unsafe { *ctor_scalar(o, 1, 1) != 0 }));
            } else {
                ctx.erased.insert(n);
            }
        }
        let mut unfold = Vec::new();
        let mut removed = false;
        unsafe { phm_diff(b.map(|b| ctor_get(b, 3)), ctor_get(t, 3), &|x, y| name_eq(x, y), &mut unfold, &mut removed) };
        for (n, _, _) in unfold {
            let n = native_name(&mut rt.host, n);
            ctx.unfold.insert(n);
        }
    }
    // `zetaDeltaSet`: `let` variables to unfold.
    let mut zd = Vec::new();
    unsafe { tree_keys(ctor_get(lctx_ctx, 2), &mut zd) };
    for x in zd {
        match rt.host.hs.fvar_of.get(&NameKey(x)) {
            Some(&id) => {
                ctx.unfold_fvars.insert(id);
            }
            None => return unmapped("an unknown zetaDelta variable"),
        }
    }
    // The congruence theorems are the extension's.
    let congr_ext = rt.find(lean_rt::images::mk_name("Lean.Meta.congrExtension")).ok_or("no congrExtension")?;
    let congr_ext = rt.call(congr_ext, &[]).map_err(tr)? as O;
    if scoped_state(rt, congr_ext, env).map_err(tr)?.as_ref().map(|s| s.0) != Some(unsafe { ctor_get(lctx_ctx, 7) }) {
        return unmapped("congruence theorems other than the extension's");
    }
    // Simprocs: the default set turns the native ones on; the Lean ones the native simp does not run are called
    // back.
    let sp_bases = bases(rt, "Lean.Meta.Simp.simprocExtensionMapRef", env).map_err(tr)?;
    let default_n = lean_rt::images::mk_name("simprocAttr");
    for i in 0..unsafe { array_size(simprocs) } {
        let sp = unsafe { array_get(simprocs, i) };
        let (base, _) = closest(&sp_bases, sp, 2, &|x, y| unsafe { name_eq(x, y) });
        if base.is_some_and(|j| unsafe { name_eq(sp_bases[j].0, default_n) }) {
            ctx.simprocs = true;
        }
        let mut erased = Vec::new();
        let mut removed = false;
        unsafe { phm_all(ctor_get(sp, 3), &mut erased) };
        for (n, _) in erased {
            let n = native_name(&mut rt.host, n);
            ctx.erased_simprocs.insert(n);
        }
        let mut entries = Vec::new();
        unsafe {
            trie_entries(ctor_get(sp, 0), &mut entries);
            trie_entries(ctor_get(sp, 1), &mut entries);
        }
        let _ = &mut removed;
        for e in entries {
            let (ole, proc_) = unsafe { (ctor_get(e, 0), ctor_get(e, 1)) };
            let name = native_name(&mut rt.host, unsafe { ctor_get(ole, 0) });
            let display = rt.host.elab().m.st_ref().names.display(name);
            if ctx.erased_simprocs.contains(&name) {
                continue;
            }
            if native_simproc(&display) {
                ctx.listed_simprocs.insert(name);
                continue;
            }
            let post = unsafe { *ctor_scalar(ole, 2, 0) != 0 };
            let ks = unsafe { ctor_get(ole, 1) };
            let mut keys = Vec::new();
            for j in 0..unsafe { array_size(ks) } {
                keys.push(native_key(rt, unsafe { array_get(ks, j) })?);
            }
            let (dsimp, f) = unsafe { (tag(proc_) == 1, ctor_get(proc_, 0)) };
            inc(f);
            let h = Rc::new(LeanFn { f, env: senv.clone() });
            ctx.add_lean_simproc(LeanSimproc { name, post, dsimp, keys, h });
        }
    }
    let disch = unsafe { ctor_get(methods, 4) };
    if closure_of(rt, disch, 0).as_deref() != Some("Lean.Meta.Simp.dischargeDefault?._boxed") {
        inc(disch);
        ctx.lean_disch = Some(LeanDisch(Rc::new(LeanFn { f: disch, env: senv.clone() })));
    }
    Ok(Mapped { ctx, decls, terms })
}

/// The entries of every node of a `DiscrTree` (its root map).
unsafe fn trie_entries(root: O, out: &mut Vec<O>) {
    unsafe {
        let mut ts = Vec::new();
        phm_all(root, &mut ts);
        let mut stack: Vec<O> = ts.into_iter().map(|(_, t)| t).collect();
        while let Some(t) = stack.pop() {
            let vs = ctor_get(t, 0);
            for i in 0..array_size(vs) {
                out.push(array_get(vs, i));
            }
            let cs = ctor_get(t, 1);
            for i in 0..array_size(cs) {
                stack.push(ctor_get(array_get(cs, i), 1));
            }
        }
    }
}

// `mainCore (e) (ctx) (s) (methods)` in `MetaM` (all borrowed: the interpreter releases the owned ones).
fn main_core<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    // The context shared by the callbacks: `Simp.State` for them is a fresh reference to `s`.
    let sref = unsafe {
        inc(a[2] as O);
        alloc_cell(REF, a[2] as O, bx(0))
    };
    // The callbacks run as `SimpM.run`'s `withSimpContext` runs them: at reducible transparency.
    let meta_ctx = unsafe {
        let cfg = ctor_get(a[4] as O, 0);
        inc(cfg);
        let f = rt.host.fns.config_set_transparency;
        let cfg2 = rt.call(f, &[2, cfg as u64])? as O;
        let m = copy_ctor(a[4] as O);
        dec(ctor_get(m, 0));
        ctor_set(m, 0, cfg2);
        m
    };
    let objs = [a[3] as O, a[1] as O, sref, meta_ctx, a[5] as O, a[6] as O, a[7] as O];
    for &o in &objs[..2] {
        inc(o);
    }
    for &o in &objs[4..] {
        inc(o);
    }
    let old = boundary::enter(rt, a[4] as O, a[5] as O)?;
    let mctx = rt.host.sync.versions.last().expect("simp's entry state").obj;
    inc(mctx);
    let senv = Rc::new(SimpEnv { objs, versions: rt.host.sync.versions.len(), mctx });
    let t0 = crate::instr::count();
    let mapped = map(rt, a, &senv);
    rt.host.simp_counts.mapping += crate::instr::count() - t0;
    let mut m = match mapped {
        Ok(m) => m,
        Err(why) => {
            drop(senv);
            rt.host.elab().m.set_transparency(old);
            for i in 0..4 {
                inc(a[i] as O);
            }
            let f = rt.current();
            let t = crate::instr::count();
            let calls = rt.calls;
            let r = rt.call_ir(f, a);
            let d = crate::instr::count() - t;

            if std::env::var_os("LEAP_TRACE_META").is_some() {
                eprintln!("[simp] IR {why}: {:.1} M, {} calls", d as f64 / 1e6, rt.calls - calls);
            }
            let c = rt.host.simp_counts.fallback.entry(why).or_default();
            c.0 += 1;
            c.1 += d;
            return r;
        }
    };
    let t = crate::instr::count();
    let r = native_simp(rt, &mut m, a[0] as O);
    let t_simp = crate::instr::count();
    for &(p, _, _, _) in &m.terms {
        dec(p);
    }
    drop(m);
    // Lean's metavariable context from the version synchronized at entry and what the engine added since.
    let n = senv.versions;
    drop(senv);
    state::truncate(rt, n);
    let v0 = rt.host.sync.versions[n - 1].obj;
    inc(v0);
    let roots: Vec<Expr> = match &r {
        Ok(res) => std::iter::once(res.expr).chain(res.proof).collect(),
        Err(_) => Vec::new(),
    };
    let mctx = state::write_back(rt, v0, &roots)?;
    set_mctx(a[5] as O, mctx);
    rt.host.elab().m.set_transparency(old);
    rt.host.simp_counts.native.0 += 1;
    let d = crate::instr::count() - t;
    rt.host.simp_counts.native.1 += d;
    if std::env::var_os("LEAP_TRACE_META").is_some() {
        eprintln!("[simp] native {}: {:.1} M ({:.1} M in the native simp)", if r.is_ok() { "ok" } else { "error" }, d as f64 / 1e6, (t_simp - t) as f64 / 1e6);
    }
    match r {
        Ok(res) => unsafe {
            let ro = alloc_ctor(0, 2, 1);
            ctor_set(ro, 0, expr(&mut rt.host, res.expr));
            ctor_set(ro, 1, opt(res.proof.map(|p| expr(&mut rt.host, p))));
            *ctor_scalar(ro, 2, 0) = 1;
            let pair = alloc_ctor(0, 2, 0);
            ctor_set(pair, 0, ro);
            inc(a[2] as O);
            ctor_set(pair, 1, a[2] as O);
            Ok(io_ok(pair) as u64)
        },
        Err(crate::meta::Ex::Error(s)) => boundary::meta_error(rt, &s),
        Err(e) => boundary::meta_error(rt, &format!("{e:?}")),
    }
}

/// The native simp of `e` (borrowed) with the theorems `m` adds.
fn native_simp<C: Core>(rt: &mut Rt<H<C>>, m: &mut Mapped, e: O) -> crate::meta::R<SRes> {
    let tr = |t: lean_rt::interp::Trap| crate::meta::Ex::Error(format!("meta layer: {}", t.0));
    for &(n, inv, post, prio) in &m.decls {
        rt.host.elab().add_local_thm(&mut m.ctx, n, inv, !post, Some(n), prio)?;
    }
    for &(p, post, key, prio) in &m.terms {
        let h = to_expr(&mut rt.host, p).map_err(tr)?;
        rt.host.elab().add_hyp_thm_as(&mut m.ctx, h, false, !post, Some(key), prio)?;
    }
    let e = to_expr(&mut rt.host, e).map_err(tr)?;
    rt.host.elab().simp(&mut m.ctx, e)
}

fn opt(o: Option<O>) -> O {
    match o {
        None => bx(0),
        Some(v) => unsafe {
            let s = alloc_ctor(1, 1, 0);
            ctor_set(s, 0, v);
            s
        },
    }
}

fn io_ok(v: O) -> O {
    lean_rt::prims::sys::io_ok(v)
}

/// Set the metavariable context of the `Meta.State` in reference `ms_ref` to `m` (consumed).
fn set_mctx(ms_ref: O, m: O) {
    unsafe {
        let st = *cell_val(ms_ref);
        let st2 = if is_exclusive(st) { st } else { copy_ctor(st) };
        if st2 != st {
            dec(st);
        }
        dec(ctor_get(st2, 0));
        ctor_set(st2, 0, m);
        *cell_val(ms_ref) = st2;
    }
}

/// Call `h` on `arg` (borrowed) with its `SimpM` context, the engine's local context, metavariable context and
/// discharge depth: the value of its result.
fn callback<C: Core>(rt: &mut Rt<H<C>>, h: &LeanFn, depth: u32, root: Expr) -> R<Result<O, String>> {
    let arg = expr(&mut rt.host, root);
    let e = &h.env;
    let t0 = crate::instr::count();
    let [methods, sctx, sref, meta_ctx, ms_ref, core_ctx, cs_ref] = e.objs;
    state::truncate(rt, e.versions);
    let v0 = rt.host.sync.versions[e.versions - 1].obj;
    inc(v0);
    let mctx = state::hand_over(rt, v0, &[root])?;
    set_mctx(ms_ref, mctx);
    let c = rt.host.elab().m.lctx();
    let lctx = state::lean_lctx(rt, c)?;
    let insts = state::lean_insts(rt, c)?;
    let meta_ctx2 = unsafe {
        let m = copy_ctor(meta_ctx);
        dec(ctor_get(m, 2));
        dec(ctor_get(m, 3));
        inc(lctx);
        inc(insts);
        ctor_set(m, 2, lctx);
        ctor_set(m, 3, insts);
        m
    };
    let sctx2 = unsafe {
        let s = copy_ctor(sctx);
        *(ctor_scalar(s, 10, 4) as *mut u32) = depth;
        s
    };
    for o in [h.f, arg, methods, sref, ms_ref, core_ctx, cs_ref] {
        inc(o);
    }
    let t1 = crate::instr::count();
    let r = rt.apply(h.f, &[arg, methods, sctx2, sref, meta_ctx2, ms_ref, core_ctx, cs_ref, bx(0)])?;
    let t2 = crate::instr::count();
    let st = unsafe { *cell_val(ms_ref) };
    state::sync(rt, unsafe { ctor_get(st, 0) })?;
    rt.host.elab().m.set_lctx(c);
    let cb = &mut rt.host.simp_counts.callbacks;
    cb.0 += 1;
    cb.1 += t1 - t0;
    cb.2 += t2 - t1;
    cb.3 += crate::instr::count() - t2;
    unsafe {
        let v = ctor_get(r, 0);
        inc(v);
        let failed = tag(r) != 0;
        dec(r);
        if failed {
            let s = rt.call(rt.host.fns.exception_to_string, &[v as u64, bx(0) as u64])? as O;
            let msg = if tag(s) == 0 { str_ref(ctor_get(s, 0)).to_string() } else { "a Lean simproc or discharger failed".to_string() };
            dec(s);
            return Ok(Err(msg));
        }
        Ok(Ok(v))
    }
}

fn engine<C: Core, T>(r: R<Result<T, String>>) -> crate::meta::R<T> {
    match r {
        Ok(Ok(v)) => Ok(v),
        Ok(Err(m)) => Err(crate::meta::Ex::Error(m)),
        Err(t) => Err(crate::meta::Ex::Error(format!("meta layer: {}", t.0))),
    }
}

fn get<'a, C: Core>() -> &'a mut Rt<H<C>> {
    &mut super::Meta::<C>::get().expect("the meta layer runs the simp that calls back").rt
}

impl<C: Core> Elab<C> {
    pub(crate) fn lean_meta_discharge(&mut self, h: &LeanDisch, depth: u32, ty: Expr) -> crate::meta::R<Option<Expr>> {
        let rt = get::<C>();
        let r = engine::<C, _>(callback(rt, &h.0, depth, ty))?;
        let out = if is_scalar(r) {
            None
        } else {
            Some(engine::<C, _>(to_expr(&mut rt.host, unsafe { ctor_get(r, 0) }).map(Ok))?)
        };
        dec(r);
        Ok(out)
    }

    pub(crate) fn lean_meta_simproc(&mut self, h: &LeanSimproc, depth: u32, e: Expr) -> crate::meta::R<Step> {
        let rt = get::<C>();
        if std::env::var_os("LEAP_TRACE_META").is_some() {
            eprintln!("[simp] simproc {}", rt.host.elab().m.st_ref().names.display(h.name));
        }
        let r = engine::<C, _>(callback(rt, &h.h, depth, e))?;
        if h.dsimp {
            let s = transform_step(rt, r);
            dec(r);
            return engine::<C, _>(s.map(Ok));
        }
        let s = (|| -> R<Step> {
            unsafe {
                let res = |o: O, rt: &mut Rt<H<C>>| -> R<SRes> {
                    let ex = to_expr(&mut rt.host, ctor_get(o, 0))?;
                    let p = ctor_get(o, 1);
                    let proof = if is_scalar(p) { None } else { Some(to_expr(&mut rt.host, ctor_get(p, 0))?) };
                    Ok(SRes { expr: ex, proof })
                };
                Ok(match tag(r) {
                    0 => Step::Done(res(ctor_get(r, 0), rt)?),
                    1 => Step::Visit(res(ctor_get(r, 0), rt)?),
                    _ => {
                        let o = ctor_get(r, 0);
                        Step::Continue(if is_scalar(o) { None } else { Some(res(ctor_get(o, 0), rt)?) })
                    }
                })
            }
        })();
        dec(r);
        engine::<C, _>(s.map(Ok))
    }

    pub(crate) fn lean_meta_dsimproc(&mut self, h: &LeanSimproc, depth: u32, e: Expr) -> crate::meta::R<Step> {
        let rt = get::<C>();
        let r = engine::<C, _>(callback(rt, &h.h, depth, e))?;
        let s = transform_step(rt, r);
        dec(r);
        engine::<C, _>(s.map(Ok))
    }
}

/// A `TransformStep` (borrowed) as a step without proofs.
fn transform_step<C: Core>(rt: &mut Rt<H<C>>, r: O) -> R<Step> {
    unsafe {
        Ok(match tag(r) {
            0 => Step::Done(SRes::same(to_expr(&mut rt.host, ctor_get(r, 0))?)),
            1 => Step::Visit(SRes::same(to_expr(&mut rt.host, ctor_get(r, 0))?)),
            _ => {
                let o = ctor_get(r, 0);
                Step::Continue(if is_scalar(o) { None } else { Some(SRes::same(to_expr(&mut rt.host, ctor_get(o, 0))?)) })
            }
        })
    }
}

use crate::expr::Expr;

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    trie::register(rt);
    rt.over("Lean.Meta.Simp.mainCore", main_core, Own::Borrow);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn state(keys: &[usize]) -> O {
        unsafe {
            let ks = lean_rt::prims::array::mk_array(&keys.iter().map(|&k| bx(k)).collect::<Vec<_>>());
            let vs = lean_rt::prims::array::mk_array(&keys.iter().map(|&k| bx(k + 10)).collect::<Vec<_>>());
            let root = alloc_ctor(1, 2, 0);
            ctor_set(root, 0, ks);
            ctor_set(root, 1, vs);
            let state = alloc_ctor(0, 3, 0);
            ctor_set(state, 0, bx(0));
            ctor_set(state, 1, bx(0));
            ctor_set(state, 2, root);
            state
        }
    }

    #[test]
    fn shared_simp_state_takes_precedence_over_an_earlier_equal_map() {
        let (a, b, t) = (state(&[1]), state(&[1]), state(&[1]));
        let bases = [(bx(0), env::State::retain(a)), (bx(1), env::State::retain(b))];
        assert_eq!(closest(&bases, b, 2, &|x, y| x == y), (Some(1), Vec::new()));
        assert_eq!(closest(&bases, t, 2, &|x, y| x == y), (Some(0), Vec::new()));
        for o in [a, b, t] { dec(o); }
    }

    #[test]
    fn simp_base_minimizes_additions_and_rejects_removed_keys() {
        let (a, b, c, t) = (state(&[1]), state(&[1, 2]), state(&[9]), state(&[1, 2, 3]));
        let bases = [(bx(0), env::State::retain(a)), (bx(1), env::State::retain(c)), (bx(2), env::State::retain(b))];
        assert_eq!(closest(&bases, t, 2, &|x, y| x == y), (Some(2), vec![(bx(3), bx(13), None)]));
        assert_eq!(closest(&[(bx(0), env::State::retain(c))], t, 2, &|x, y| x == y), (None, vec![(bx(1), bx(11), None), (bx(2), bx(12), None), (bx(3), bx(13), None)]));
        for o in [a, b, c, t] { dec(o); }
    }

    fn key(name: &str) -> O {
        unsafe {
            let key = alloc_ctor(4, 2, 0);
            ctor_set(key, 0, lean_rt::images::mk_name(name));
            ctor_set(key, 1, bx(0));
            key
        }
    }
    fn trie(values: &[O], children: &[O]) -> O {
        unsafe {
            let trie = alloc_ctor(0, 2, 0);
            ctor_set(trie, 0, lean_rt::prims::array::mk_array(values));
            ctor_set(trie, 1, lean_rt::prims::array::mk_array(children));
            trie
        }
    }
    fn child(key: O, trie: O) -> O {
        unsafe {
            let pair = alloc_ctor(0, 2, 0);
            ctor_set(pair, 0, key);
            ctor_set(pair, 1, trie);
            pair
        }
    }

    #[test]
    fn trie_diff_matches_structural_keys_and_keeps_the_first_match() {
        let old = trie(&[], &[
            child(key("Example.a"), trie(&[bx(10)], &[])),
            child(key("Example.b"), trie(&[bx(20)], &[])),
            child(key("Example.a"), trie(&[bx(30)], &[])),
        ]);
        let new = trie(&[], &[
            child(key("Example.b"), trie(&[bx(20), bx(21)], &[])),
            child(key("Example.a"), trie(&[bx(30)], &[])),
            child(key("Example.c"), trie(&[bx(40)], &[])),
        ]);
        let mut added = Vec::new();
        unsafe { trie_added(Some(old), new, &mut added); }
        assert_eq!(added, [bx(21), bx(30), bx(40)]);
        dec(old);
        dec(new);
    }

}
