//! Functions of the projects' meta code that run natively, where their IR spends the instructions on term
//! traversals the engine does over shared terms. Each gives the result Lean's code gives, and runs that code
//! where the native shortcut does not apply.
use super::MetaHost;
use super::handles::try_expr;
use crate::core::Core;
use crate::expr::{E, Expr};
use lean_rt::interp::{Own, R, Rt};
use lean_rt::obj::*;
use rustc_hash::FxHashSet;

type H<C> = MetaHost<C>;

/// Whether every constant of `e` is one of the environment's, visiting each shared subterm once.
fn constants_known<C: Core>(rt: &mut Rt<H<C>>, e: Expr) -> bool {
    let mut seen = FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        if !seen.insert(x) {
            continue;
        }
        let n = rt.host.elab().m.st_ref().get(x);
        match n {
            E::Const(c, _) => {
                if rt.host.elab().m.find(c).is_none() {
                    return false;
                }
            }
            E::App(f, a) => todo.extend([f, a]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
            E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            E::Proj(_, _, y) | E::MData(_, y) => todo.push(y),
            _ => {}
        }
    }
    true
}

// Aeneas's `inlineFreshProofs.inline (env0) (rec) (e)` in `MetaM`: the proof `e` with the constants `env0` lacks
// (auxiliary theorems tactics added since) replaced by their values. The meta layer adds no constants (Lean code's
// `mkAuxTheorem` returns the proof itself), so when every constant of `e` is the environment's, the result is `e`;
// Aeneas's code rebuilds it node by node, visiting shared subterms once per occurrence.
fn inline_fresh_proofs<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if let Some(e) = try_expr(&mut rt.host, a[2] as O)?
        && constants_known(rt, e)
    {
        let r = a[2] as O;
        inc(r);
        return Ok(lean_rt::prims::sys::io_ok(r) as u64);
    }
    for &i in &[0, 2] {
        inc(a[i] as O);
    }
    let f = rt.current();
    rt.call_ir(f, a)
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("_private.AeneasMeta.Async.Async.0.Aeneas.Async.inlineFreshProofs.inline", inline_fresh_proofs, Own::Borrow);
}
