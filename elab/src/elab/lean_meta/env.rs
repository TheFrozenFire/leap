//! The environment as Lean code sees it: a Lean `Environment` whose header, diagnostics and flags are Lean
//! values and whose constant map and extension states are the engine's. Constants are looked up through the
//! engine (so the hidden target stays hidden from meta code) and become Lean `ConstantInfo`s; extension states
//! live in [`Exts`], versioned so that an environment Lean modifies keeps its own.
use super::MetaHost;
use super::handles::expr;
use super::syntax::{lean_name, native_name};
use crate::core::Core;
use crate::env::{Hints, Kind};
use crate::name::Name;
use lean_rt::interp::{Own, Prim, R, Rt, trap};
use lean_rt::name::NameKey;
use lean_rt::obj::*;
use rustc_hash::FxHashMap;

type H<C> = MetaHost<C>;

/// External objects standing for the parts of an environment the engine keeps.
pub const K_CONSTS: usize = 10;
pub const K_EXTS: usize = 11;
pub const K_OPAQUE: usize = 12;

/// Extension states: those of the environment (built once, shared), and the versions Lean code made by
/// modifying them in this declaration (persistent maps from extension index to state).
#[derive(Default)]
pub struct Exts {
    pub base: FxHashMap<usize, O>,
    pub versions: Vec<im::HashMap<usize, O>>,
    /// Environment objects by module, of the current constants epoch.
    pub envs: FxHashMap<u32, O>,
    /// The constants epoch: how many times Lean code has added constants. An environment object carries the epoch it
    /// was made at, and does not see the constants Lean code added later (Lean's environments are values).
    pub epoch: usize,
    /// The epoch at which Lean code added each constant.
    pub added_at: FxHashMap<u32, usize>,
    /// `ConstantInfo`s by constant name.
    pub consts: FxHashMap<u32, O>,
    /// The extensions in `base` that are not persistent (their state is their initial state).
    pub initial: rustc_hash::FxHashSet<usize>,
    /// Instructions spent building extension states in this declaration (excluded from its count).
    pub excluded: u64,
    /// Each imported constant's first visible module (its image index, as `importedEntries` are), built on first use in a module view.
    pub module_of: Option<FxHashMap<NameKey, usize>>,
    /// The modules (image indices) whose entries Lean code sees, each with whether it sees the private ones (its
    /// `.olean.private` part) rather than the exported ones (its `.olean`); all when the declarations do not see their
    /// modules' environments.
    pub visible: Option<FxHashMap<usize, bool>>,
    /// Why the current module's view is incomplete (a module outside the meta layer's imports, in a run that is no
    /// file build): Lean code does not run in it.
    pub module_error: Option<String>,
    /// The modules of the current view outside the images (a file build's own), each with whether the view sees
    /// its private part, in import order, the current one last: their simp and `grind` entries come from records.
    pub project: Vec<(String, bool)>,
    /// The extensions whose entries `LeapMeta.recordEntriesUnsafe` decodes, on first use.
    pub decoded: Option<rustc_hash::FxHashSet<String>>,
    /// The cached states of those extensions (by index), with their `PersistentEnvExtension` and how many of the
    /// current module's records they hold.
    pub applied: FxHashMap<usize, (O, usize)>,
    /// The persistent Lean names `contains` found in this declaration and module (a constant found stays found
    /// until either changes), by address, and the persistent environment object last checked.
    pub found: rustc_hash::FxHashSet<usize>,
    pub checked_env: usize,
}

impl Exts {
    pub fn end_declaration(&mut self) {
        self.versions.clear();
        // A non-persistent extension's state (often a cache updated in place) starts afresh in each environment
        // stock Lean elaborates in, so each declaration gets its initial state again.
        for i in self.initial.drain() {
            if let Some(s) = self.base.remove(&i) {
                dec(s);
            }
        }
    }
}

fn mk(tag: u8, fields: &[O], scalars: usize) -> O {
    unsafe {
        let o = alloc_ctor(tag, fields.len(), scalars);
        for (i, f) in fields.iter().enumerate() {
            ctor_set(o, i, *f);
        }
        o
    }
}
fn opaque(what: usize) -> O {
    let o = unsafe { alloc_external(K_OPAQUE, what) };
    mark_persistent(o);
    o
}

/// The environment of module `module` (persistent).
pub fn environment<C: Core>(rt: &mut Rt<H<C>>, module: Name) -> R<O> {
    if let Some(&o) = rt.host.exts.envs.get(&module.0) {
        return Ok(o);
    }
    let consts = unsafe { alloc_external(K_CONSTS, rt.host.exts.epoch) };
    let exts = unsafe { alloc_external(K_EXTS, 0) };
    let empty_phm = rt.call(rt.host.fns.phm_empty, &[bx(0) as u64, bx(0) as u64, bx(0) as u64, bx(0) as u64])? as O;
    let diag = mk(0, &[empty_phm], 1);
    let empty = lean_rt::prims::array::mk_array(&[]);
    let main = lean_name(&mut rt.host, module);
    // `EnvironmentHeader`: mainModule, imports, regions, modules, moduleName2Idx, importAllModules, moduleData;
    // trustLevel and isModule.
    let header = mk(0, &[main, empty, empty, empty, opaque(1), empty, empty], 5);
    unsafe {
        *(ctor_scalar(header, 7, 0) as *mut u32) = 1;
        *ctor_scalar(header, 7, 4) = 1;
    }
    for _ in 0..5 {
        inc(empty);
    }
    // `Kernel.Environment`: constants, diagnostics, const2ModIdx, extensions, irBaseExts, header; quotInit.
    let kenv = mk(0, &[consts, diag, opaque(2), exts, opaque(3), header], 1);
    unsafe { *ctor_scalar(kenv, 6, 0) = 1 };
    inc(kenv);
    let base = mk(0, &[kenv, kenv], 0);
    inc(kenv);
    let checked = unsafe { alloc_cell(TASK, kenv, bx(0)) };
    // `Environment`: base, serverBaseExts, checked, asyncConstsMap, asyncCtx?, importRealizationCtx?,
    // localRealizationCtxMap, allRealizations; isExporting. The server-level extension states are the states.
    inc(exts);
    let env = mk(0, &[base, exts, checked, opaque(5), bx(0), bx(0), opaque(6), opaque(7)], 1);
    mark_persistent(env);
    rt.host.exts.envs.insert(module.0, env);
    Ok(env)
}

fn nat(k: u32) -> O {
    bx(k as usize)
}
fn names<C: Core>(h: &mut H<C>, ns: &[Name]) -> O {
    let mut l = bx(0);
    for &n in ns.iter().rev() {
        l = mk(1, &[lean_name(h, n), l], 0);
    }
    l
}

/// The Lean `ConstantInfo` of an engine constant, borrowed from the cache, which holds a reference until the module changes.
fn constant_info<C: Core>(h: &mut H<C>, n: Name) -> Option<O> {
    // The engine's lookup decides visibility (the hidden target) on every access; the cache only keeps objects.
    let c = h.elab().m.find(n)?.clone();
    if let Some(&o) = h.exts.consts.get(&n.0) {
        return Some(o);
    }
    let name = lean_name(h, c.name);
    let lps = names(h, &c.lparams);
    let ty = expr(h, c.ty);
    let cv = mk(0, &[name, lps, ty], 0);
    let all1 = |h: &mut H<C>| names(h, &[c.name]);
    let (tag, val) = match &c.kind {
        Kind::Axiom => {
            let v = mk(0, &[cv], 1);
            unsafe { *ctor_scalar(v, 1, 0) = c.unsafe_ as u8 };
            (0, v)
        }
        Kind::Def { value, hints } => {
            let hints = match hints {
                Hints::Opaque => bx(0),
                Hints::Abbrev => bx(1),
                Hints::Regular(k) => {
                    let o = mk(2, &[], 4);
                    unsafe { *(ctor_scalar(o, 0, 0) as *mut u32) = *k };
                    o
                }
            };
            let v = mk(0, &[cv, expr(h, *value), hints, all1(h)], 1);
            unsafe { *ctor_scalar(v, 4, 0) = if c.unsafe_ { 0 } else { 1 } };
            (1, v)
        }
        Kind::Thm { value } => (2, mk(0, &[cv, expr(h, *value), all1(h)], 0)),
        Kind::Opaque { value } => {
            let v = mk(0, &[cv, expr(h, *value), all1(h)], 1);
            unsafe { *ctor_scalar(v, 3, 0) = c.unsafe_ as u8 };
            (3, v)
        }
        Kind::Quot(k) => {
            let v = mk(0, &[cv], 1);
            unsafe { *ctor_scalar(v, 1, 0) = *k };
            (4, v)
        }
        Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => {
            let v = mk(0, &[cv, nat(*nparams), nat(*nindices), names(h, all), names(h, ctors), nat(*nnested)], 3);
            unsafe {
                *ctor_scalar(v, 6, 0) = *is_rec as u8;
                *ctor_scalar(v, 6, 1) = c.unsafe_ as u8;
                *ctor_scalar(v, 6, 2) = *reflexive as u8;
            }
            (5, v)
        }
        Kind::Ctor { induct, cidx, nparams, nfields } => {
            let v = mk(0, &[cv, lean_name(h, *induct), nat(*cidx), nat(*nparams), nat(*nfields)], 1);
            unsafe { *ctor_scalar(v, 5, 0) = c.unsafe_ as u8 };
            (6, v)
        }
        Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
            let mut rl = bx(0);
            for r in rules.iter().rev() {
                let rr = mk(0, &[lean_name(h, r.ctor), nat(r.nfields), expr(h, r.rhs)], 0);
                rl = mk(1, &[rr, rl], 0);
            }
            let v = mk(0, &[cv, names(h, all), nat(*nparams), nat(*nindices), nat(*nmotives), nat(*nminors), rl], 2);
            unsafe {
                *ctor_scalar(v, 7, 0) = *k as u8;
                *ctor_scalar(v, 7, 1) = c.unsafe_ as u8;
            }
            (7, v)
        }
    };
    let o = mk(tag, &[val], 0);
    // The cache holds a reference; a module change drops it, since a constant's form depends on the module.
    h.exts.consts.insert(n.0, o);
    Some(o)
}

/// That `env` (borrowed) is an `Environment` (8 fields, a base of two kernel environments) or a
/// `Kernel.Environment` (6 fields): a primitive that hands Lean code something else where it expects an environment
/// (a `BaseIO` result wrapped in `EST.Out`, say) traps at the next lookup instead of corrupting later ones.
fn check_env(env: O) -> R<()> {
    unsafe {
        let shaped = |o: O, n: usize| !is_scalar(o) && tag(o) == 0 && ctor_num_objs(o) == n;
        if shaped(env, 6) {
            return Ok(());
        }
        if shaped(env, 8) {
            let b = ctor_get(env, 0);
            if shaped(b, 2) && shaped(ctor_get(b, 0), 6) && shaped(ctor_get(b, 1), 6) {
                return Ok(());
            }
        }
    }
    trap("an environment that is not an Environment object")
}

/// The extension states of environment `env` (borrowed).
fn env_exts(env: O) -> R<O> {
    check_env(env)?;
    unsafe {
        if ctor_num_objs(env) == 6 {
            return Ok(ctor_get(env, 3));
        }
        Ok(ctor_get(ctor_get(ctor_get(env, 0), 0), 3))
    }
}

/// The constants epoch environment `env` was made at: its kernel environment's constants object's.
fn env_epoch(env: O) -> usize {
    unsafe {
        let kenv = if ctor_num_objs(env) == 6 { env } else { ctor_get(ctor_get(env, 0), 0) };
        external_data(ctor_get(kenv, 0))
    }
}

/// Whether environment `env` does not see constant `n`: Lean code added it after `env` was made.
pub(super) fn hidden<C: Core>(rt: &mut Rt<H<C>>, env: O, n: Name) -> bool {
    rt.host.exts.added_at.get(&n.0).is_some_and(|&e| e > env_epoch(env))
}

/// `env` at constants epoch `epoch`: a copy whose kernel environment carries it.
fn with_epoch(env: O, epoch: usize) -> O {
    unsafe {
        let consts = alloc_external(K_CONSTS, epoch);
        let replaced = |o: O, i: usize, v: O| {
            let c = copy_ctor(o);
            dec(ctor_get(c, i));
            ctor_set(c, i, v);
            c
        };
        if ctor_num_objs(env) == 6 {
            return replaced(env, 0, consts);
        }
        let kenv = replaced(ctor_get(ctor_get(env, 0), 0), 0, consts);
        inc(kenv);
        inc(kenv);
        let base = mk(0, &[kenv, kenv], 0);
        let checked = alloc_cell(TASK, kenv, bx(0));
        let e = replaced(env, 0, base);
        dec(ctor_get(e, 2));
        ctor_set(e, 2, checked);
        e
    }
}

/// Lean code added the constants `names` (`addDecl`, `mkAuxTheorem`): a new constants epoch, the environment in the
/// Core state (`state_ref`) at it, as Lean's `addDecl` sets the environment it adds to.
pub fn added_constants<C: Core>(rt: &mut Rt<H<C>>, names: &[Name], state_ref: O) {
    if names.is_empty() {
        return;
    }
    rt.host.exts.epoch += 1;
    let epoch = rt.host.exts.epoch;
    for n in names {
        rt.host.exts.added_at.insert(n.0, epoch);
    }
    rt.host.exts.envs.clear();
    unsafe {
        let st = *cell_val(state_ref);
        let st2 = if is_exclusive(st) { st } else { copy_ctor(st) };
        if st2 != st {
            dec(st);
        }
        let env = ctor_get(st2, 0);
        let env2 = with_epoch(env, epoch);
        dec(env);
        ctor_set(st2, 0, env2);
        *cell_val(state_ref) = st2;
    }
}

fn some(o: O) -> O {
    mk(1, &[o], 0)
}

// `Environment.find? (env) (n) (skipRealize)`, `Kernel.Environment.find? (env) (n)`.
fn find<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    check_env(a[0] as O)?;
    let n = native_name(&mut rt.host, a[1] as O);
    if hidden(rt, a[0] as O, n) {
        return Ok(bx(0) as u64);
    }
    Ok(match constant_info(&mut rt.host, n) {
        Some(c) => {
            inc(c);
            some(c) as u64
        }
        None => bx(0) as u64,
    })
}
/// The `ConstantVal` of a `ConstantInfo` (borrowed).
fn constant_val(ci: O) -> O {
    unsafe { ctor_get(ctor_get(ci, 0), 0) }
}
fn find_const_val<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    check_env(a[0] as O)?;
    let n = native_name(&mut rt.host, a[1] as O);
    if hidden(rt, a[0] as O, n) {
        return Ok(bx(0) as u64);
    }
    Ok(match constant_info(&mut rt.host, n) {
        Some(c) => {
            inc(constant_val(c));
            some(constant_val(c)) as u64
        }
        None => bx(0) as u64,
    })
}
fn find_task<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let r = find(rt, a)? as O;
    Ok(unsafe { alloc_cell(TASK, r, bx(0)) } as u64)
}
/// `findAsync?`: an `AsyncConstantInfo` { name, sig, constInfo; kind } with finished tasks.
fn find_async<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    check_env(a[0] as O)?;
    let n = native_name(&mut rt.host, a[1] as O);
    if hidden(rt, a[0] as O, n) {
        return Ok(bx(0) as u64);
    }
    let Some(c) = constant_info(&mut rt.host, n) else { return Ok(bx(0) as u64) };
    let kind = match unsafe { tag(c) } {
        1 => 0,
        2 => 1,
        0 => 2,
        3 => 3,
        4 => 4,
        5 => 5,
        6 => 6,
        _ => 7,
    };
    let name = unsafe { ctor_get(constant_val(c), 0) };
    for x in [constant_val(c), c, name] {
        inc(x);
    }
    let (sig, ci) = unsafe { (alloc_cell(TASK, constant_val(c), bx(0)), alloc_cell(TASK, c, bx(0))) };
    let o = mk(0, &[name, sig, ci], 1);
    unsafe { *ctor_scalar(o, 3, 0) = kind };
    Ok(some(o) as u64)
}

/// Lean's `ConstantKind` tags, independently of a constant's exported form.
fn constant_kind(kind: &Kind) -> usize {
    match kind {
        Kind::Def { .. } => 0,
        Kind::Thm { .. } => 1,
        Kind::Axiom => 2,
        Kind::Opaque { .. } => 3,
        Kind::Quot(_) => 4,
        Kind::Induct { .. } => 5,
        Kind::Ctor { .. } => 6,
        Kind::Rec { .. } => 7,
    }
}

/// `getOriginalConstKind?`: source imports retain their original declarations in the engine, even when their
/// visible form is an axiom. Other declarations use Lean's extension lookup and asynchronous-kind query.
fn original_kind<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let env = a[0] as O;
    check_env(env)?;
    let n = native_name(&mut rt.host, a[1] as O);
    if hidden(rt, env, n) {
        return Ok(bx(0) as u64);
    }
    let m = &rt.host.elab().m;
    let Some(visible) = m.find(n) else { return Ok(bx(0) as u64) };
    let visible_kind = constant_kind(&visible.kind);
    // A current auxiliary can shadow the hidden stock target; its kind comes only from the auxiliary.
    if m.is_hidden(n) {
        return Ok(some(bx(visible_kind)) as u64);
    }
    if matches!(visible.kind, Kind::Axiom)
        && let Some(original) = m.env().get(n)
    {
        let kind = constant_kind(&original.kind);
        if kind != visible_kind {
            return Ok(some(bx(kind)) as u64);
        }
    }
    inc(env);
    inc(a[1] as O);
    rt.call_ir(rt.host.fns.original_kind, a)
}
fn is_imported<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    contains(rt, a)
}
fn contains<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (env, name) = (a[0] as O, a[1] as O);
    // A persistent environment object checked once stays one.
    if env as usize != rt.host.exts.checked_env {
        check_env(env)?;
        if unsafe { (*env).rc } == 0 {
            rt.host.exts.checked_env = env as usize;
        }
    }
    let persistent = !is_scalar(name) && unsafe { (*name).rc } == 0;
    if persistent && rt.host.exts.found.contains(&(name as usize)) {
        return Ok(1);
    }
    let n = native_name(&mut rt.host, name);
    if rt.host.exts.added_at.contains_key(&n.0) {
        return Ok((!hidden(rt, env, n) && rt.host.elab().m.find(n).is_some()) as u64);
    }
    // Only what is found is kept: `find` notes a miss of the hidden target, and an auxiliary declaration can make
    // a miss a hit.
    let found = rt.host.elab().m.find(n).is_some();
    if found && persistent {
        rt.host.exts.found.insert(name as usize);
    }
    Ok(found as u64)
}
// `getModuleIdxFor? (env) (declName)`: the module that declares a constant, by which Lean code finds the constant's
// entries in an extension's `importedEntries` (reducibility, `@[simp]`, equation lemmas...).
fn module_idx<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    check_env(a[0] as O)?;
    let i = module_of_const(rt, a[1] as O)?;
    Ok(match i {
        Some(i) => some(bx(i)) as u64,
        None => bx(0) as u64,
    })
}

/// The module (image index) that declares the constant named `n` (a Lean name, borrowed), when an image does.
pub fn module_of_const<C: Core>(rt: &mut Rt<H<C>>, n: O) -> R<Option<usize>> {
    if rt.host.exts.module_of.is_none() {
        let (m, d) = crate::instr::excluding(|| module_map(rt));
        rt.host.exts.excluded += d;
        rt.host.exts.module_of = Some(m?);
    }
    Ok(rt.host.exts.module_of.as_ref().unwrap().get(&NameKey(n)).copied())
}

/// Each imported constant's first visible owner, in image import order. The selected module part is the
/// same one used for extension entries, so a lookup cannot select an owner's unloaded metadata.
fn module_map<C: Core>(rt: &mut Rt<H<C>>) -> R<FxHashMap<NameKey, usize>> {
    let mut m = FxHashMap::default();
    for i in 0..rt.host.im.modules.len() {
        let part = match rt.host.exts.visible.as_ref() {
            None => Some(2),
            Some(v) => v.get(&i).map(|&private| if private { 2 } else { 0 }),
        };
        let Some(part) = part else { continue };
        let parts = rt.host.im.olean(i).map_err(|e| lean_rt::interp::Trap(format!("{e}")))?;
        let names = unsafe { ctor_get(parts[part].root, lean_rt::region::module_data::CONST_NAMES) };
        for k in 0..unsafe { array_size(names) } {
            m.entry(NameKey(unsafe { array_get(names, k) })).or_insert(i);
        }
    }
    Ok(m)
}
/// `false`: kernel diagnostics are off, and realizations (`realizeValue`, `realizeConst`) compute directly.
fn kernel_diag<C: Core>(_: &mut Rt<H<C>>, _: &[u64]) -> R<u64> {
    Ok(0)
}

/// `Kernel.check (env) (lctx) (e)`: full native kernel inference, with a pure `Except` result.
fn kernel_check<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let env = a[0] as O;
    check_env(env)?;
    let saved = rt.host.elab().m.lctx();
    let result = (|| {
        let ctx = super::state::to_ctx(rt, a[1] as O)?;
        rt.host.elab().m.set_lctx(ctx);
        let e = super::handles::to_expr(&mut rt.host, a[2] as O)?;
        let xs = rt.host.elab().m.ctx_fvars(ctx);
        let mut roots = vec![e];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(x) = roots.pop() {
            if !seen.insert(x) { continue }
            use crate::expr::E;
            match rt.host.elab().m.st_ref().get(x) {
                E::Const(n, _) | E::Proj(n, _, _) if hidden(rt, env, n) => return trap("kernel check: constant outside the supplied environment"),
                E::App(f, a) => roots.extend([f, a]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => roots.extend([t, b]),
                E::Let(_, t, v, b, _) => roots.extend([t, v, b]),
                E::Proj(_, _, x) | E::MData(_, x) => roots.push(x),
                E::FVar(i) if xs.contains(&i) => {
                    let d = rt.host.elab().m.fdecl(i).clone();
                    roots.push(d.ty);
                    roots.extend(d.val);
                }
                _ => {}
            }
        }
        rt.host.elab().m.check_with_kernel(e).map_err(|e| lean_rt::interp::Trap(format!("{e:?}")))
    })();
    rt.host.elab().m.set_lctx(saved);
    if rt.trace_frames {
        eprintln!("[kernel] check {}", if result.is_ok() { "passed" } else { "rejected" });
    }
    Ok(match result {
        Ok(ty) => mk(1, &[expr(&mut rt.host, ty)], 0) as u64,
        Err(e) => {
            // `Kernel.Exception.other` preserves the native diagnostic without inventing Lean expressions for it.
            let ex = mk(12, &[mk_string(&e.0)], 0);
            mk(0, &[ex], 0) as u64
        }
    })
}

// `replayConsts (dest oldEnv newEnv) (skipExisting) (world) : BaseIO Environment`: Lean code adds no constants
// here, so `newEnv` has none `oldEnv` lacks and the result is `dest` (a `BaseIO` result, so not an `EST.Out`).
fn replay_consts<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let dest = a[0] as O;
    inc(dest);
    Ok(dest as u64)
}

/// The index of an `EnvExtension` (borrowed).
fn ext_idx(ext: O) -> usize {
    unbx(unsafe { ctor_get(ext, 0) })
}

fn exts_version(exts: O) -> R<usize> {
    unsafe {
        if is_scalar(exts) || tag(exts) != EXTERNAL || external_kind(exts) != K_EXTS {
            return trap("extension states that are not the engine's");
        }
        Ok(external_data(exts))
    }
}

/// The persistent extensions (their names, as strings and Lean names) whose states environment `env` has
/// changed from those of `env0` (both borrowed).
pub fn changed_extensions<C: Core>(rt: &mut Rt<H<C>>, env0: O, env: O) -> R<Vec<(String, O)>> {
    let (v0, v) = (exts_version(env_exts(env0)?)?, exts_version(env_exts(env)?)?);
    if v == v0 || v == 0 {
        return Ok(Vec::new());
    }
    let at = |rt: &Rt<H<C>>, v: usize, i: usize| if v == 0 { None } else { rt.host.exts.versions[v - 1].get(&i).copied() };
    let idxs: Vec<usize> = rt.host.exts.versions[v - 1].keys().copied().filter(|&i| at(rt, v, i) != at(rt, v0, i)).collect();
    let r = rt.call(rt.host.fns.pexts_ref, &[])? as O;
    let pexts = unsafe { *cell_val(r) };
    let mut out = Vec::new();
    for k in 0..unsafe { array_size(pexts) } {
        let p = unsafe { array_get(pexts, k) };
        if idxs.contains(&ext_idx(unsafe { ctor_get(p, 0) })) {
            let n = unsafe { ctor_get(p, 1) };
            out.push((lean_rt::name::name_string(n), n));
        }
    }
    Ok(out)
}

/// The state of extension `ext` (an `EnvExtension`, borrowed) in environment `env`, when it has been built.
pub fn built_state<C: Core>(rt: &mut Rt<H<C>>, ext: O, env: O) -> R<Option<O>> {
    let exts = env_exts(env)?;
    let v = exts_version(exts)?;
    let i = ext_idx(ext);
    if v > 0
        && let Some(&s) = rt.host.exts.versions[v - 1].get(&i)
    {
        return Ok(Some(s));
    }
    match rt.host.exts.base.get(&i).copied() {
        Some(s) => {
            let (r, d) = crate::instr::excluding(|| catch_up(rt, i, s));
            rt.host.exts.excluded += d;
            r.map(Some)
        }
        None => Ok(None),
    }
}

/// The cached state `s` of extension `i` with the records the current module has added since it was built, each
/// entry added as Lean's `PersistentEnvExtension.addEntry` adds it.
fn catch_up<C: Core>(rt: &mut Rt<H<C>>, i: usize, s: O) -> R<O> {
    let Some(&(p, n)) = rt.host.exts.applied.get(&i) else { return Ok(s) };
    let current = { let e = rt.host.elab(); e.m.st_ref().names.display(e.module) };
    let recs = super::records_of(&current, n);
    if recs.is_empty() {
        return Ok(s);
    }
    let module = rt.host.elab().module;
    let env = environment(rt, module)?;
    let entries = record_entries(rt, env, unsafe { ctor_get(p, 1) }, true, &recs)?;
    let imported = unsafe { ctor_get(s, 0) };
    let mut st = unsafe { ctor_get(s, 1) };
    inc(st);
    let add = unsafe { ctor_get(p, 3) };
    for k in 0..unsafe { array_size(entries) } {
        let e = unsafe { array_get(entries, k) };
        inc(e);
        inc(add);
        st = rt.apply(add, &[st, e])?;
    }
    dec(entries);
    inc(imported);
    let out = mk(0, &[imported, st], 0);
    if let Some(old) = rt.host.exts.base.insert(i, out) {
        dec(old);
    }
    rt.host.exts.applied.insert(i, (p, n + recs.len()));
    Ok(out)
}

/// `LeapMeta.recordEntriesUnsafe`: the entries of the extension named `ext` that the records `recs` hold, decoded in
/// `env`.
fn record_entries<C: Core>(rt: &mut Rt<H<C>>, env: O, ext: O, private: bool, recs: &[String]) -> R<O> {
    let strs: Vec<O> = recs.iter().map(|r| mk_string(r)).collect();
    let arr = lean_rt::prims::array::mk_array(&strs);
    inc(env);
    inc(ext);
    let out = rt.call(rt.host.fns.record_entries, &[env as u64, ext as u64, private as u64, arr as u64, bx(0) as u64])? as O;
    est_value(rt, out, "the entries of a module's records")
}

/// Whether the entries of extension `name` come from records for the build's own modules.
fn decoded<C: Core>(rt: &mut Rt<H<C>>, name: &str) -> R<bool> {
    if rt.host.exts.decoded.is_none() {
        let out = rt.call(rt.host.fns.decoded_extensions, &[bx(0) as u64])? as O;
        let arr = est_value(rt, out, "the decoded extensions")?;
        let names = (0..unsafe { array_size(arr) }).map(|k| lean_rt::name::name_string(unsafe { array_get(arr, k) })).collect();
        dec(arr);
        rt.host.exts.decoded = Some(names);
    }
    Ok(rt.host.exts.decoded.as_ref().unwrap().contains(name))
}

fn state<C: Core>(rt: &mut Rt<H<C>>, ext: O, version: usize) -> R<O> {
    let i = ext_idx(ext);
    if version > 0
        && let Some(&s) = rt.host.exts.versions[version - 1].get(&i)
    {
        return Ok(s);
    }
    if let Some(&s) = rt.host.exts.base.get(&i) {
        let (r, d) = crate::instr::excluding(|| catch_up(rt, i, s));
        rt.host.exts.excluded += d;
        return r;
    }
    let (r, d) = crate::instr::excluding(|| build_state(rt, ext));
    rt.host.exts.excluded += d;
    // The cache holds a reference: Lean code sees the state shared, so it never updates it in place.
    let s = r?;
    rt.host.exts.base.insert(i, s);
    Ok(s)
}

/// The state extension `ext` has in the environment, as Lean's import makes it: for a persistent extension
/// (one in `persistentEnvExtensionsRef`), its `addImportedFn` on the entries of every imported module; for
/// another, its initial state.
fn build_state<C: Core>(rt: &mut Rt<H<C>>, ext: O) -> R<O> {
    let i = ext_idx(ext);
    let r = rt.call(rt.host.fns.pexts_ref, &[])? as O;
    let pexts = unsafe { *cell_val(r) };
    let mut found = None;
    for k in 0..unsafe { array_size(pexts) } {
        let p = unsafe { array_get(pexts, k) };
        if ext_idx(unsafe { ctor_get(p, 0) }) == i {
            found = Some(p);
            break;
        }
    }
    let Some(p) = found else {
        rt.host.exts.initial.insert(i);
        let init = unsafe { ctor_get(ext, 1) };
        inc(init);
        let out = rt.apply(init, &[bx(0)])?;
        return est_value(rt, out, "the initial state of an environment extension");
    };
    let name = lean_rt::name::name_string(unsafe { ctor_get(p, 1) });
    if std::env::var_os("LEAP_TRACE_META").is_some() {
        eprintln!("[ext] building {name} (extension {i})");
    }
    let n = rt.host.im.modules.len();
    let mut per_module = Vec::with_capacity(n);
    for m in 0..n {
        let parts = rt.host.im.olean(m).map_err(|e| lean_rt::interp::Trap(format!("{e}")))?;
        let part = match rt.host.exts.visible.as_ref() {
            None => Some(2),
            Some(v) => v.get(&m).map(|&private| if private { 2 } else { 0 }),
        };
        per_module.push(match part.and_then(|p| lean_rt::images::Images::entries(parts[p].root, &name)) {
            Some(es) => es,
            None => lean_rt::prims::array::mk_array(&[]),
        });
    }
    let module = rt.host.elab().module;
    let env = environment(rt, module)?;
    // Source modules have no image ModuleIdx. Declaration-map extensions look them up in their state;
    // their addImportedFn intentionally leaves that state empty for image imports.
    let source_map = matches!(name.as_str(), "Lean.Meta.congrKindsExt" | "Lean.Meta.funIndInfoExt" | "reducibilityCore");
    let mut source_entries = Vec::new();
    if super::file_build() && decoded(rt, &name)? {
        let current = rt.host.elab().m.st_ref().names.display(module);
        let mut held = 0;
        for (m, private) in rt.host.exts.project.clone() {
            let recs = super::records_of(&m, 0);
            if m == current {
                held = recs.len();
            }
            let es = record_entries(rt, env, unsafe { ctor_get(p, 1) }, private, &recs)?;
            if std::env::var_os("LEAP_TRACE_META").is_some() && unsafe { array_size(es) } > 0 {
                eprintln!("[ext] {name}: {} entries of {m}'s records", unsafe { array_size(es) });
            }
            if source_map { source_entries.push(es); }
            per_module.push(es);
        }
        inc(p);
        if let Some((old, _)) = rt.host.exts.applied.insert(i, (p, held)) {
            dec(old);
        }
    }
    let entries = lean_rt::prims::array::mk_array(&per_module);
    let opts = rt.call(rt.host.fns.options_empty, &[])? as O;
    let ctx = mk(0, &[env, opts], 0);
    let add = unsafe { ctor_get(p, 2) };
    inc(add);
    inc(entries);
    let out = rt.apply(add, &[entries, ctx, bx(0)])?;
    let mut st = est_value(rt, out, &format!("the state of {name}"))?;
    let add_entry = unsafe { ctor_get(p, 3) };
    for es in source_entries {
        for k in 0..unsafe { array_size(es) } {
            let e = unsafe { array_get(es, k) };
            inc(e);
            inc(add_entry);
            st = rt.apply(add_entry, &[st, e])?;
        }
    }
    Ok(mk(0, &[entries, st], 0))
}

/// See the entries of the modules of `view` from now on, each module's private ones when its flag is set (the
/// engine's `module_view`, Lean's import rules): extension states and constants are made again on first access.
pub fn enter_module<C: Core>(rt: &mut Rt<H<C>>, view: &[(String, bool)]) {
    let index: FxHashMap<String, usize> = rt.host.im.modules.iter().enumerate().map(|(i, m)| (lean_rt::name::name_string(m.name), i)).collect();
    let mut visible = FxHashMap::default();
    let mut missing = None;
    let mut project = Vec::new();
    for (n, private) in view {
        let Some(&i) = index.get(n) else {
            project.push((n.clone(), *private));
            if !super::file_build() && missing.is_none() {
                missing = Some(format!("meta layer: module {n} is not among LEAP_LEAN_IMPORTS's"));
            }
            continue;
        };
        visible.insert(i, *private);
    }
    rt.host.exts.module_error = missing;
    if rt.host.exts.visible.as_ref() == Some(&visible) && rt.host.exts.project == project {
        return;
    }
    rt.host.exts.module_of = None;
    rt.host.exts.visible = Some(visible);
    rt.host.exts.project = project;
    rt.host.exts.found.clear();
    for (_, s) in rt.host.exts.base.drain() {
        dec(s);
    }
    rt.host.exts.initial.clear();
    for (_, (p, _)) in rt.host.exts.applied.drain() {
        dec(p);
    }
    // A constant's form (a hidden body is an axiom's) depends on the module.
    for (_, o) in rt.host.exts.consts.drain() {
        dec(o);
    }
}

/// The value of an `IO` result (consumed), or a trap with its error.
pub(super) fn est_value<C: Core>(rt: &mut Rt<H<C>>, out: O, what: &str) -> R<O> {
    unsafe {
        if tag(out) != 0 {
            let e = ctor_get(out, 0);
            inc(e);
            dec(out);
            let s = rt.call(rt.host.fns.io_error_to_string, &[e as u64])? as O;
            let m = format!("building {what} failed: {}", str_ref(s));
            dec(s);
            return trap(m);
        }
        let v = ctor_get(out, 0);
        inc(v);
        dec(out);
        Ok(v)
    }
}

// `getStateImpl (σ) (inst : @& Inhabited σ) (ext : @&) (exts : @&)`.
fn get_state_impl<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let v = exts_version(a[3] as O)?;
    let s = state(rt, a[2] as O, v)?;
    inc(s);
    Ok(s as u64)
}

/// A new version of the states `exts` with extension `ext`'s state `s` (owned).
fn set_version<C: Core>(rt: &mut Rt<H<C>>, exts: O, ext: O, s: O) -> R<O> {
    let v = exts_version(exts)?;
    let mut m = if v == 0 { im::HashMap::new() } else { rt.host.exts.versions[v - 1].clone() };
    mark_persistent(s);
    m.insert(ext_idx(ext), s);
    rt.host.exts.versions.push(m);
    let o = unsafe { alloc_external(K_EXTS, rt.host.exts.versions.len()) };
    mark_persistent(o);
    Ok(o)
}

// `getStateUnsafe (σ) (inst : @&) (ext : @&) (env) (asyncMode : @&) (asyncDecl)`: the state in the
// environment's extension states, whatever the extension's async mode.
fn get_state_unsafe<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let env = a[3] as O;
    let exts = env_exts(env)?;
    let v = exts_version(exts)?;
    let s = state(rt, a[2] as O, v)?;
    inc(s);
    Ok(s as u64)
}

// `modifyStateImpl (σ) (ext : @&) (exts) (f)`.
fn modify_state_impl<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (ext, exts, f) = (a[1] as O, a[2] as O, a[3] as O);
    let s = state(rt, ext, exts_version(exts)?)?;
    inc(s);
    inc(f);
    let s2 = rt.apply(f, &[s])?;
    Ok(set_version(rt, exts, ext, s2)? as u64)
}
// `setStateImpl (σ) (ext : @&) (exts) (s)`.
fn set_state_impl<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (ext, exts, s) = (a[1] as O, a[2] as O, a[3] as O);
    inc(s);
    Ok(set_version(rt, exts, ext, s)? as u64)
}

/// `evalConstCore (α) (env : @&) (opts : @&) (constName : @&)`: `Except String α`, the value of a nullary
/// declaration or the closure of a function, from its IR.
fn eval_const<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let n = a[3] as O;
    let Some(f) = rt.find(n).filter(|&f| rt.arity(f).is_some()) else {
        // A declaration of the build's modules: its code waits for the compiler.
        let c = native_name(&mut rt.host, n);
        let msg = if rt.host.elab().m.find(c).is_some() && module_of_const(rt, n)?.is_none() {
            format!("compiled code for {} (compiler session)", lean_rt::name::name_string(n))
        } else {
            format!("unknown declaration '{}' (no IR)", lean_rt::name::name_string(n))
        };
        let msg = mk_string(&msg);
        return Ok(mk(0, &[msg], 0) as u64);
    };
    let v = match rt.arity(f).unwrap() {
        0 => {
            let v = rt.call(f, &[])? as O;
            inc(v);
            v
        }
        k => unsafe { alloc_closure(f as usize, k as u16, 0) },
    };
    Ok(mk(1, &[v], 0) as u64)
}
/// `evalCheckMeta (env) (constName)`: `Except.ok ()`; the meta layer runs whatever IR the environment has.
fn eval_check_meta<C: Core>(_: &mut Rt<H<C>>, _: &[u64]) -> R<u64> {
    Ok(mk(1, &[bx(0)], 0) as u64)
}

// `addDecl (decl) (forceExpose)` and the Core context and state: the declaration becomes an auxiliary
// declaration of the one being elaborated, which later elaboration sees and the gate checks. Definitions and
// theorems are supported; inductive types, quotients, axioms and unsafe or partial definitions are not.
fn add_decl<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let d = a[0] as O;
    let decls: Vec<O> = unsafe {
        match if is_scalar(d) { 4 } else { tag(d) } {
            1..=3 => vec![d],
            5 => {
                let mut v = Vec::new();
                let mut l = ctor_get(d, 0);
                while !is_scalar(l) {
                    v.push(l);
                    l = ctor_get(l, 1);
                }
                v
            }
            0 => return super::boundary::meta_error(rt, "addDecl from Lean code: an axiom"),
            _ => return super::boundary::meta_error(rt, "addDecl from Lean code: an inductive type or the quotient"),
        }
    };
    let mut aux = Vec::new();
    for x in decls {
        // A `mutualDefnDecl` lists `DefinitionVal`s, the others hold their value in field 0.
        let (t, v) = unsafe { if tag(d) == 5 { (1, ctor_get(x, 0)) } else { (tag(d), ctor_get(d, 0)) } };
        let cv = unsafe { ctor_get(v, 0) };
        let name = native_name(&mut rt.host, unsafe { ctor_get(cv, 0) });
        let mut lparams = Vec::new();
        let mut l = unsafe { ctor_get(cv, 1) };
        while !is_scalar(l) {
            lparams.push(native_name(&mut rt.host, unsafe { ctor_get(l, 0) }));
            l = unsafe { ctor_get(l, 1) };
        }
        let ty = super::handles::to_expr(&mut rt.host, unsafe { ctor_get(cv, 2) })?;
        let value = super::handles::to_expr(&mut rt.host, unsafe { ctor_get(v, 1) })?;
        let kind = match t {
            // `DefinitionVal`: objects toConstantVal, value, hints, all; scalar safety (unsafe, safe, partial).
            1 => {
                if unsafe { *ctor_scalar(v, 4, 0) } != 1 {
                    return super::boundary::meta_error(rt, "addDecl from Lean code: an unsafe or partial definition");
                }
                let h = unsafe { ctor_get(v, 2) };
                let hints = if is_scalar(h) {
                    if unbx(h) == 0 { Hints::Opaque } else { Hints::Abbrev }
                } else {
                    Hints::Regular(unsafe { *(ctor_scalar(h, 0, 0) as *const u32) })
                };
                crate::elab::decl::AuxKind::Def(hints)
            }
            2 => crate::elab::decl::AuxKind::Thm,
            // `OpaqueVal`: objects toConstantVal, value, all; scalar isUnsafe.
            _ => {
                if unsafe { *ctor_scalar(v, 3, 0) } != 0 {
                    return super::boundary::meta_error(rt, "addDecl from Lean code: an unsafe opaque constant");
                }
                crate::elab::decl::AuxKind::Opaque
            }
        };
        let exported = rt.host.elab().aux_export(name, kind);
        aux.push(crate::elab::decl::AuxDecl { name, lparams, ty, value, kind, exported, unsafe_: false });
    }
    // Attributes use the native declaration's equations, while realizations for an already visible
    // declaration run in the attribute's context and keep their original proofs and export metadata.
    let older = rt.host.realizing.last().copied().flatten();
    if let Some(attr) = rt.host.adds_native.clone().filter(|_| older.is_none()) {
        let names: Vec<String> = aux.iter().map(|x| rt.host.elab().m.st_ref().names.display(x.name).to_string()).collect();
        let msg = format!("attribute {attr}: Lean's code adds {}, which must be the native elaborator's", names.join(", "));
        return super::boundary::meta_error(rt, &msg);
    }
    // From a command elaborator: the module's constants, exported as the environment's `isExporting` and the
    // call's `forceExpose` say (`addDecl (decl) (forceExpose)` and the Core context and state).
    if rt.host.command && rt.host.realizing.is_empty() {
        let force = a[1] & 1 != 0;
        let env = unsafe { ctor_get(*cell_val(a[3] as O), 0) };
        let exporting = unsafe { *ctor_scalar(env, 8, 0) } != 0;
        let names: Vec<Name> = aux.iter().map(|x| x.name).collect();
        for x in aux {
            if let Err(e) = rt.host.elab().add_lean_const(x, exporting, force) {
                let msg = match e {
                    crate::meta::Ex::Error(s) => s,
                    e => format!("{e:?}"),
                };
                return super::boundary::meta_error(rt, &msg);
            }
        }
        added_constants(rt, &names, a[3] as O);
        return Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64);
    }
    // Earlier declarations' realizations are module constants in a file build, retaining their original proofs.
    let names: Vec<Name> = aux.iter().map(|x| x.name).collect();
    for x in aux {
        if let Some(parent) = older {
            let kind = match x.kind {
                crate::elab::decl::AuxKind::Thm | crate::elab::decl::AuxKind::ExposedThm => Kind::Thm { value: x.value },
                crate::elab::decl::AuxKind::Def(hints) => Kind::Def { value: x.value, hints },
                crate::elab::decl::AuxKind::Opaque => Kind::Opaque { value: x.value },
            };
            if let Err(e) = rt.host.elab().add_realized_const(parent, crate::env::Const { name: x.name, lparams: x.lparams, ty: x.ty, kind, unsafe_: false }) {
                return super::boundary::meta_error(rt, &format!("{e:?}"));
            }
        } else {
            rt.host.elab().add_aux_decl(x, None, None);
        }
    }
    added_constants(rt, &names, a[3] as O);
    Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64)
}

// `compileDecl (decl) (logErrors)` and `compileDecls (decls) (logErrors)`: a file build compiles no declaration, the
// native elaborator's included; a command that runs a declaration's code fails at `evalConst`.
fn compile_decl<C: Core>(_: &mut Rt<H<C>>, _: &[u64]) -> R<u64> {
    Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64)
}

// `Environment.enableRealizationsForConst (env) (opts) (c)`: the environment as it is, as `realizeConst` realizes
// in the caller's context for any constant.
fn enable_realizations<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    inc(a[0] as O);
    Ok(a[0])
}

// `Meta.realizeConst (forConst) (constName) (realize)` and the Meta and Core contexts and states: `realize` runs
// in the caller's context when the constant is missing. Stock runs it in a fresh Core and Meta state, which a
// single engine context cannot stand beside; what it adds (through `addDecl`) is the same.
fn realize_const<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let n = native_name(&mut rt.host, a[1] as O);
    if rt.host.elab().m.find(n).is_some() {
        return Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64);
    }
    for &x in &a[2..7] {
        inc(x as O);
    }
    let args: Vec<O> = a[3..8].iter().map(|&x| x as O).collect();
    let for_const = native_name(&mut rt.host, a[0] as O);
    if rt.host.realizations_off.contains(&for_const) {
        let s = format!("trying to realize `Lean.ConstantInfo` value but `enableRealizationsForConst` must be called for '{}' first", rt.host.elab().m.st_ref().names.display(for_const));
        return super::boundary::meta_error(rt, &s);
    }
    let older = !rt.host.elab().m.is_hidden(for_const);
    let env0 = unsafe { ctor_get(*cell_val(a[6] as O), 0) };
    inc(env0);
    rt.host.realizing.push(older.then_some(for_const));
    let r = rt.apply(a[2] as O, &args);
    rt.host.realizing.pop();
    let result = (|| {
        let r = r?;
        if unsafe { tag(r) } != 0 {
            return Ok(r as u64);
        }
        dec(r);
        if rt.host.elab().m.find(n).is_none() {
            let s = format!("Lean.Meta.realizeConst: {} was not added to the environment", rt.host.elab().m.st_ref().names.display(n));
            return super::boundary::meta_error(rt, &s);
        }
        // Command runners capture their extension changes together when the command returns.
        if super::file_build() && !rt.host.command {
            let env1 = unsafe { ctor_get(*cell_val(a[6] as O), 0) };
            let changed = changed_extensions(rt, env0, env1)?;
            let names: Vec<O> = changed.into_iter().filter(|(name, _)|
                matches!(name.as_str(), "Lean.Meta.congrKindsExt" | "Lean.Meta.funIndInfoExt")
            ).map(|(_, n)| { inc(n); n }).collect();
            if !names.is_empty() {
                let names = lean_rt::prims::array::mk_array(&names);
                inc(env0);
                inc(env1);
                let out = rt.call(rt.host.fns.new_records, &[env0 as u64, env1 as u64, names as u64, bx(0) as u64])? as O;
                let entries = est_value(rt, out, "a realization's declaration metadata")?;
                let records: Vec<String> = (0..unsafe { array_size(entries) }).map(|i| unsafe { str_ref(array_get(entries, i)) }.to_string()).collect();
                dec(entries);
                for record in records {
                    let record = serde_json::from_str(&record).map_err(|e| lean_rt::interp::Trap(format!("realization metadata: {e}")))?;
                    let elab = rt.host.elab();
                    // An enclosing realization can include a nested realization's same map entry.
                    if !elab.effects.entries.contains(&record) {
                        elab.m.add_entry(&record);
                        elab.effects.entries.push(record);
                    }
                }
            }
        }
        Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64)
    })();
    dec(env0);
    result
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    let b = Own::Borrow;
    let ps: &[(&str, Prim<H<C>>)] = &[
        ("Lean.Environment.find?", find),
        ("Lean.Kernel.Environment.find?", find),
        ("Lean.Environment.contains", contains),
        ("Lean.Environment.findConstVal?", find_const_val),
        ("Lean.Environment.findTask", find_task),
        ("Lean.Environment.findAsync?", find_async),
        ("Lean.getOriginalConstKind?", original_kind),
        ("Lean.Environment.isImportedConst", is_imported),
        ("Lean.Environment.containsOnBranch", is_imported),
        ("Lean.Environment.getModuleIdxFor?", module_idx),
        ("Lean.Kernel.isDiagnosticsEnabled", kernel_diag),
        ("Lean.Kernel.check", kernel_check),
        ("Lean.Environment.areRealizationsEnabledForConst", kernel_diag),
        ("Lean.Environment.enableRealizationsForConst", enable_realizations),
        ("Lean.Environment.replayConsts", replay_consts),
        ("Lean.addDecl", add_decl),
        ("Lean.compileDecl", compile_decl),
        ("Lean.compileDecls", compile_decl),
        ("Lean.Meta.realizeConst", realize_const),
        ("_private.Lean.Environment.0.Lean.EnvExtension.getStateImpl", get_state_impl),
        ("_private.Lean.Environment.0.Lean.EnvExtension.getStateUnsafe", get_state_unsafe),
        ("_private.Lean.Environment.0.Lean.Environment.evalConstCore", eval_const),
        ("_private.Lean.Environment.0.Lean.Environment.evalCheckMeta", eval_check_meta),
        ("_private.Lean.Environment.0.Lean.EnvExtension.modifyStateImpl", modify_state_impl),
        ("_private.Lean.Environment.0.Lean.EnvExtension.setStateImpl", set_state_impl),
    ];
    for (n, f) in ps {
        rt.over(n, *f, b);
    }
}

#[cfg(test)]
#[path = "env_tests.rs"]
mod tests;
