//! The meta layer ([META.md](../../META.md)): macros and tactics written in Lean, run from stock Lean's IR
//! by `lean-rt`, for the syntax kinds the elaborator does not handle natively.
//!
//! The IR comes from the `.ir` files of the project's import closure, found on `LEAP_LEAN_PATH` (Lean's
//! `LEAN_PATH` layout); `LEAP_LEAN_IMPORTS` names a file listing the modules (`imports.txt` of a
//! verification corpus). Without them the layer is off and every kind stays unsupported.
mod syntax;

use super::Elab;
use super::tactic::Goals;
use crate::core::Core;
use crate::meta::{R, err};
use crate::syntax::Syntax as Stx;
use lean_rt::images::{Images, mk_name};
use lean_rt::interp::{Host, Own, Rt, Trap};
use lean_rt::name::name_string;
use lean_rt::obj::*;
use rustc_hash::FxHashMap;

/// The interpreter's host: the elaborator it runs on behalf of.
pub struct MetaHost<C: Core> {
    elab: *mut Elab<C>,
    /// Native names as Lean objects (persistent).
    names: FxHashMap<u32, O>,
    /// Macros and tactic elaborators by syntax kind, in import order, with the namespace scoped ones need.
    macros: FxHashMap<String, Vec<(u32, Option<String>)>>,
    tactics: FxHashMap<String, Vec<(u32, Option<String>)>>,
    /// The next fresh macro scope, past those of the corpus's syntax.
    next_scope: usize,
}

impl<C: Core> MetaHost<C> {
    pub fn elab(&mut self) -> &mut Elab<C> {
        unsafe { &mut *self.elab }
    }
}

impl<C: Core> Host for MetaHost<C> {
    fn ext_tag(_: &mut Rt<Self>, _: O) -> lean_rt::interp::R<usize> {
        lean_rt::interp::trap("case on an engine handle")
    }
    fn ext_proj(_: &mut Rt<Self>, _: O, _: usize) -> lean_rt::interp::R<O> {
        lean_rt::interp::trap("projection of an engine handle")
    }
    fn ext_sproj(_: &mut Rt<Self>, _: O, _: usize, _: usize) -> lean_rt::interp::R<u64> {
        lean_rt::interp::trap("scalar projection of an engine handle")
    }
}

#[allow(dead_code)]
pub struct Meta<C: Core> {
    pub rt: Rt<MetaHost<C>>,
    /// The images the interpreter's objects live in.
    pub im: Images,
    /// Function ids of the closures making up `Macro.Methods`.
    methods: [u32; 5],
}

thread_local! {
    static META: std::cell::Cell<*mut ()> = const { std::cell::Cell::new(std::ptr::null_mut()) };
    static META_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The entries of a `KeyedDeclsAttribute` (a `ScopedEnvExtension` of `OLeanEntry { key, declName }`:
/// `Entry.global e` or `Entry.scoped ns e`), over all modules in import order: the declaration, and the
/// namespace a scoped one needs active.
fn keyed_entries<H: Host>(rt: &mut Rt<H>, im: &mut Images, ext: &str) -> FxHashMap<String, Vec<(u32, Option<String>)>> {
    let mut t: FxHashMap<String, Vec<(u32, Option<String>)>> = FxHashMap::default();
    for i in 0..im.modules.len() {
        let parts = im.olean(i).unwrap_or_else(|e| panic!("{e}"));
        if let Some(es) = Images::entries(parts[2].root, ext) {
            for k in 0..unsafe { array_size(es) } {
                let e = unsafe { array_get(es, k) };
                let (ns, a) = unsafe { if tag(e) == 0 { (None, ctor_get(e, 0)) } else { (Some(name_string(ctor_get(e, 0))), ctor_get(e, 1)) } };
                let (key, decl) = unsafe { (ctor_get(a, 0), ctor_get(a, 1)) };
                let f = rt.fun_id(decl);
                t.entry(name_string(key)).or_default().push((f, ns));
            }
        }
    }
    t
}

impl<C: Core> Meta<C> {
    fn load() -> Option<Box<Meta<C>>> {
        let path = std::env::var("LEAP_LEAN_PATH").ok()?;
        let imports = std::env::var("LEAP_LEAN_IMPORTS").ok()?;
        let roots: Vec<O> = std::fs::read_to_string(&imports)
            .unwrap_or_else(|e| panic!("{imports}: {e}"))
            .lines()
            .filter(|l| !l.is_empty())
            .map(mk_name)
            .collect();
        let host = MetaHost { elab: std::ptr::null_mut(), names: FxHashMap::default(), macros: FxHashMap::default(), tactics: FxHashMap::default(), next_scope: 1 << 30 };
        let (mut rt, mut im) = lean_rt::load::load(host, path.split(':').map(Into::into).collect(), &roots, |rt| {
            rt.over("leap.macro.expandMacro?", m_expand_macro::<C>, Own::Decl);
            rt.over("leap.macro.getCurrNamespace", m_curr_namespace::<C>, Own::Decl);
            rt.over("leap.macro.hasDecl", m_has_decl::<C>, Own::Decl);
            rt.over("leap.macro.resolveNamespace", m_resolve_namespace::<C>, Own::Decl);
            rt.over("leap.macro.resolveGlobalName", m_resolve_global_name::<C>, Own::Decl);
        })
        .unwrap_or_else(|e| panic!("loading the meta layer: {e}"));
        rt.host.macros = keyed_entries(&mut rt, &mut im, "Lean.Elab.macroAttribute");
        rt.host.tactics = keyed_entries(&mut rt, &mut im, "Lean.Elab.Tactic.tacticElabAttribute");
        let methods = ["expandMacro?", "getCurrNamespace", "hasDecl", "resolveNamespace", "resolveGlobalName"].map(|m| rt.fun_id(mk_name(&format!("leap.macro.{m}"))));
        Some(Box::new(Meta { rt, im, methods }))
    }

    /// The meta layer of this thread, loaded on first use.
    fn get<'a>() -> Option<&'a mut Meta<C>> {
        if META_OFF.get() {
            return None;
        }
        let p = META.get();
        if !p.is_null() {
            return Some(unsafe { &mut *(p as *mut Meta<C>) });
        }
        match Self::load() {
            Some(m) => {
                let p = Box::into_raw(m);
                META.set(p as *mut ());
                Some(unsafe { &mut *p })
            }
            None => {
                META_OFF.set(true);
                None
            }
        }
    }

    /// `Macro.Context` for a macro expansion at `stx`.
    fn macro_context(&mut self, stx: O) -> O {
        unsafe {
            let methods = alloc_ctor(0, 5, 0);
            for (i, &f) in self.methods.iter().enumerate() {
                let arity = if i == 1 { 2 } else { 3 };
                ctor_set(methods, i, alloc_closure(f as usize, arity, 0));
            }
            let module = self.rt.host.elab().module;
            let ctx = alloc_ctor(0, 6, 0);
            ctor_set(ctx, 0, methods);
            ctor_set(ctx, 1, syntax::lean_name(&mut self.rt.host, module));
            ctor_set(ctx, 2, bx(self.rt.host.next_scope));
            ctor_set(ctx, 3, bx(0));
            ctor_set(ctx, 4, bx(512));
            ctor_set(ctx, 5, stx);
            ctx
        }
    }

    fn macro_state(&mut self) -> O {
        unsafe {
            let s = alloc_ctor(0, 3, 0);
            ctor_set(s, 0, bx(self.rt.host.next_scope + 1));
            ctor_set(s, 1, bx(0));
            ctor_set(s, 2, bx(0));
            s
        }
    }

    /// Expand `stx` (a Lean `Syntax`, consumed) with the macros of its kind: `Ok(None)` when none applies.
    fn expand(&mut self, stx: O) -> Result<Option<O>, String> {
        let kind = unsafe { if is_scalar(stx) || tag(stx) != 1 { String::new() } else { name_string(ctor_get(stx, 1)) } };
        let ms = self.rt.host.macros.get(&kind).cloned().unwrap_or_default();
        let e = self.rt.host.elab();
        let active: Vec<String> = e.scope.active.iter().map(|n| e.m.st_ref().names.display(*n)).collect();
        for (f, ns) in ms.iter().rev() {
            if ns.as_ref().is_some_and(|ns| !active.contains(ns)) {
                continue;
            }
            let f = *f;
            inc(stx);
            let ctx = self.macro_context(stx);
            let st = self.macro_state();
            inc(stx);
            let r = self.rt.call(f, &[stx as u64, ctx as u64, st as u64]).map_err(|Trap(t)| format!("meta layer: {t}"))? as O;
            dec(ctx);
            unsafe {
                let (v, s) = (ctor_get(r, 0), ctor_get(r, 1));
                // The scopes the expansion used are taken.
                self.rt.host.next_scope = unbx(ctor_get(s, 0)) + 1;
                if tag(r) == 0 {
                    inc(v);
                    dec(r);
                    dec(stx);
                    return Ok(Some(v));
                }
                // `Macro.Exception.unsupportedSyntax` is the scalar 1; `error ref msg` is constructor 0.
                if !is_scalar(v) {
                    let msg = str_ref(ctor_get(v, 1)).to_string();
                    dec(r);
                    dec(stx);
                    return Err(msg);
                }
                dec(r);
            }
        }
        dec(stx);
        Ok(None)
    }
}

/// Load the meta layer with the environment, before any declaration is measured.
pub fn preload<C: Core>() {
    Meta::<C>::get();
}

impl<C: Core> Elab<C> {
    /// Run the Lean macros or tactic elaborators of `stx`'s kind; `None` when it has none.
    pub(super) fn lean_meta_tactic(&mut self, stx: &Stx, goals: &mut Goals) -> Option<R<()>> {
        let meta = Meta::<C>::get()?;
        let kind = self.m.st_ref().names.display(stx.kind());
        let has_macro = meta.rt.host.macros.contains_key(&kind);
        if !has_macro {
            return None;
        }
        let saved = meta.rt.host.elab;
        meta.rt.host.elab = self as *mut Elab<C>;
        let lstx = syntax::to_lean(&mut meta.rt.host, stx);
        let r = meta.expand(lstx);
        let out = match r {
            Ok(Some(e)) => {
                let s = syntax::of_lean(&mut meta.rt.host, e);
                dec(e);
                meta.rt.host.elab = saved;
                return Some(self.eval_tactic(&s, goals));
            }
            Ok(None) => None,
            Err(msg) => Some(err(msg)),
        };
        meta.rt.host.elab = saved;
        out
    }
}

// `Macro.Methods`, as closures over the elaborator. Each takes its arguments owned, then the macro
// context and state, and returns an `EStateM.Result`.

fn est_ok(v: O, s: O) -> u64 {
    unsafe {
        let r = alloc_ctor(0, 2, 0);
        ctor_set(r, 0, v);
        ctor_set(r, 1, s);
        r as u64
    }
}

fn m_expand_macro<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    let meta: &mut Meta<C> = Meta::<C>::get().unwrap();
    let _ = rt;
    dec(a[1] as O);
    let r = meta.expand(a[0] as O).map_err(Trap)?;
    let opt = match r {
        Some(e) => unsafe {
            let o = alloc_ctor(1, 1, 0);
            ctor_set(o, 0, e);
            o
        },
        None => bx(0),
    };
    Ok(est_ok(opt, a[2] as O))
}
fn m_curr_namespace<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    dec(a[0] as O);
    let ns = rt.host.elab().scope.ns;
    let n = syntax::lean_name(&mut rt.host, ns);
    Ok(est_ok(n, a[1] as O))
}
fn m_has_decl<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    let n = syntax::native_name(&mut rt.host, a[0] as O);
    dec(a[0] as O);
    dec(a[1] as O);
    let e = rt.host.elab();
    let has = e.m.find(n).is_some();
    Ok(est_ok(bx(has as usize), a[2] as O))
}
fn m_resolve_namespace<C: Core>(_: &mut Rt<MetaHost<C>>, _: &[u64]) -> lean_rt::interp::R<u64> {
    lean_rt::interp::trap("Macro.resolveNamespace")
}
fn m_resolve_global_name<C: Core>(_: &mut Rt<MetaHost<C>>, _: &[u64]) -> lean_rt::interp::R<u64> {
    lean_rt::interp::trap("Macro.resolveGlobalName")
}
