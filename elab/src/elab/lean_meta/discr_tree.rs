//! Discrimination-tree root reduction, with Lean's normalization and unfolding callbacks.
use super::{MetaHost, terms};
use crate::core::Core;
use lean_rt::{interp::{Own, R, Rt}, obj::*};

type H<C> = MetaHost<C>;

struct Held(O);
impl Held {
    fn borrowed(o: O) -> Self { inc(o); Self(o) }
    fn result(&self) -> u64 { inc(self.0); self.0 as u64 }
}
impl Drop for Held { fn drop(&mut self) { dec(self.0); } }

fn reduce_step<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let mut e = Held::borrowed(a[0] as O);
    let [whnf, unfold] = rt.host.fns.discr_tree;
    let mut args = [0; 7];
    args[2..].copy_from_slice(&a[1..]);
    loop {
        // `whnfCore` precedes each attempted unfolding, even when that unfolding has a bad root key.
        args[1] = e.0 as u64;
        let normalized = Held(rt.call_borrowing(whnf, &args[1..])? as O);
        unsafe {
            if tag(normalized.0) != 0 { return Ok(normalized.result()); }
            e = Held::borrowed(ctor_get(normalized.0, 0));
        }
        drop(normalized);
        args[0] = e.0 as u64;
        args[1] = 0; // `ignoreTransparency := false`.
        let unfolded = Held(rt.call_borrowing(unfold, &args)? as O);
        unsafe {
            if tag(unfolded.0) != 0 { return Ok(unfolded.result()); }
            let option = ctor_get(unfolded.0, 0);
            if is_scalar(option) {
                inc(e.0);
                return Ok(lean_rt::prims::sys::io_ok(e.0) as u64);
            }
            let next = ctor_get(option, 0);
            let mut head = next;
            while terms::tag_of(rt, head)? == 5 { head = terms::field(rt, head, 0)?; }
            if !matches!(terms::tag_of(rt, head)?, 1 | 4 | 7 | 9 | 11) {
                inc(e.0);
                return Ok(lean_rt::prims::sys::io_ok(e.0) as u64);
            }
            e = Held::borrowed(next);
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.reduceUntilBadKey.step", reduce_step, Own::Borrow);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn root_reduction_matches_lean_at_good_and_bad_keys() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            use crate::{env::{Const, Kind, Hints}, expr::BI, level::LevelStore};
            let prop = elab.m.st.prop();
            let name = elab.m.st.names.of("RootReduction.atom");
            elab.m.env.push(Const { name, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false });
            let atom = elab.m.st.cnst(name, &[]);
            let binder = elab.m.st.names.of("x");
            let var = elab.m.st.bvar(0);
            let lambda = elab.m.st.lam(binder, BI::Default, prop, var);
            let forall = elab.m.st.pi(binder, BI::Default, prop, prop);
            let lit = elab.m.st.nat_lit(7);
            let beta = elab.m.st.app(lambda, lit);
            let sort = elab.m.st.sort(LevelStore::ZERO);
            let mut terms = vec![atom, lambda, forall, lit, beta, sort];
            for (i, body) in [atom, lambda, forall, beta, sort].into_iter().enumerate() {
                let name = elab.m.st.names.of(&format!("RootReduction.alias{i}"));
                let value = elab.m.st.persist(body).unwrap();
                elab.m.env.push(Const { name, lparams: vec![], ty: prop,
                    kind: Kind::Def { value, hints: Hints::Abbrev }, unsafe_: false });
                terms.push(elab.m.st.cnst(name, &[]));
            }
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let step = super::super::fun(rt, "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.reduceUntilBadKey.step");
            let context = super::super::fun(rt, "Lean.Meta.instInhabitedContext");
            let context = Held(rt.call(context, &[]).unwrap() as O);
            let options = rt.call(rt.host.fns.options_empty, &[]).unwrap() as O;
            let text = mk_string("");
            let filemap = super::super::fun(rt, "Lean.FileMap.ofString");
            let filemap = rt.call_borrowing(filemap, &[text as u64]).unwrap() as O;
            let core_context = unsafe {
                let cold = alloc_ctor(0, 12, 0);
                for (i, value) in [text, filemap, options, bx(1000), bx(0), bx(0), bx(0), bx(0), bx(0), bx(0), bx(0), bx(0)].into_iter().enumerate() {
                    ctor_set(cold, i, value);
                }
                let ctx = alloc_ctor(0, 3, 2);
                ctor_set(ctx, 0, cold); ctor_set(ctx, 1, bx(0)); ctor_set(ctx, 2, bx(0));
                *ctor_scalar(ctx, 3, 0) = 0; *ctor_scalar(ctx, 3, 1) = 0;
                ctx
            };
            let core_context = Held(core_context);
            for term in terms {
                let input = super::super::handles::expr(&mut rt.host, term);
                let mut results = Vec::new();
                for native in [false, true] {
                    let mctx = super::super::state::initial(rt, &[term]).unwrap();
                    let state = unsafe {
                        let s = alloc_ctor(0, 5, 0);
                        for i in 0..5 { ctor_set(s, i, bx(0)); }
                        ctor_set(s, 0, mctx);
                        alloc_cell(REF, s, bx(0))
                    };
                    let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
                    let empty = rt.call(rt.host.fns.phm_empty, &[bx(0) as u64; 4]).unwrap() as O;
                    let core = unsafe {
                        let cache = alloc_ctor(0, 2, 0);
                        inc(empty); ctor_set(cache, 0, empty); ctor_set(cache, 1, empty);
                        let s = alloc_ctor(0, 9, 0);
                        for i in 0..9 { ctor_set(s, i, bx(0)); }
                        let generator = alloc_ctor(0, 2, 0);
                        ctor_set(generator, 0, lean_rt::images::mk_name("_uniq")); ctor_set(generator, 1, bx(1));
                        inc(env); ctor_set(s, 0, env); ctor_set(s, 2, generator); ctor_set(s, 5, cache);
                        alloc_cell(REF, s, bx(0))
                    };
                    let args = [input as u64, context.0 as u64, state as u64, core_context.0 as u64, core as u64, 0];
                    let output = if native { reduce_step(rt, &args) } else {
                        for (p, &arg) in rt.fns[step as usize].head.as_ref().unwrap().params.iter().zip(&args) {
                            if p.ty.is_obj() && !p.borrow { inc(arg as O); }
                        }
                        rt.call_ir(step, &args)
                    }.unwrap() as O;
                    unsafe { assert_eq!(tag(output), 0); let value = ctor_get(output, 0); inc(value); results.push(value); }
                    dec(output); dec(state); dec(core);
                }
                assert!(terms::eq(rt, results[0], results[1], false).unwrap());
                for value in results { dec(value); }
            }
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
