//! Discrimination-tree root reduction, with Lean's normalization and unfolding callbacks.
use super::{MetaHost, owned, terms};
use crate::core::Core;
use lean_rt::{interp::{R, Rt}, obj::*, typed::Erased, views::{self as lean, ExprView}};

type H<C> = MetaHost<C>;

mod keys;

struct Held(O);
impl Held {
    fn borrowed(o: O) -> Self { inc(o); Self(o) }
    fn result(&self) -> u64 { inc(self.0); self.0 as u64 }
    fn into_object(self) -> O { let o = self.0; std::mem::forget(self); o }
}
impl Clone for Held { fn clone(&self) -> Self { Self::borrowed(self.0) } }
impl Drop for Held { fn drop(&mut self) { dec(self.0); } }

fn append(result: Held, values: O) -> Held {
    unsafe {
        let n = array_size(values);
        if n == 0 { return result; }
        let result = lean_rt::prims::array::exclusive(result.into_object(), n);
        let offset = array_size(result);
        for i in 0..n {
            let value = array_get(values, i); inc(value);
            *array_data(result).add(offset + i) = value;
        }
        set_array_size(result, offset + n);
        Held(result)
    }
}

lean_rt::prim! {
    /// `getMatchLoop (todo) (c) (result)` in `MetaM`.
    fn match_loop[C: Core](rt: H<C>, _a: Erased, todo: Obj, node: Obj, result: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        let a = [todo.borrow().raw(), node.borrow().raw(), result.borrow().raw(), ctx.raw(), sref.raw(), cctx.raw(), csref.raw(), bx(0)].map(|x| x as u64);
        owned(match_loop_in(rt, &a))
    }
}

/// Depth-first retrieval visits wildcard edges before the exact edge. Key reduction still runs in MetaM.
/// `getMatchLoop`'s arguments after the erased one, which it borrows.
fn match_loop_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let todo: Vec<_> = unsafe { (0..array_size(a[0] as O)).map(|i| Held::borrowed(array_get(a[0] as O, i))).collect() };
    let mut work = vec![(todo, a[1] as O)];
    let mut result = Held::borrowed(a[2] as O);
    let mut args = [0; 8];
    args[1] = 1; // `isMatch := true`.
    args[2] = 0; // `root := false`.
    args[3..].copy_from_slice(&a[3..]);
    let key_args = rt.host.fns.discr_tree[2];
    while let Some((mut todo, node)) = work.pop() {
        unsafe {
            if todo.is_empty() { result = append(result, ctor_get(node, 0)); continue; }
            let children = ctor_get(node, 1);
            let n = array_size(children);
            if n == 0 { continue; }
            let e = todo.pop().unwrap();
            args[0] = e.0 as u64;
            let reduced = Held(rt.call_borrowing(key_args, &args)? as O);
            if tag(reduced.0) != 0 { return Ok(reduced.result()); }
            let pair = ctor_get(reduced.0, 0);
            let (key, extra) = (ctor_get(pair, 0), ctor_get(pair, 1));
            // Push the exact branch first so that the wildcard branch runs first.
            if key != bx(0) {
                use super::simp::trie::key_lt;
                let found = lean_rt::prims::array::bin_search(children, 0, n - 1, |entry| {
                    let other = ctor_get(entry, 0);
                    if key_lt(other, key) { std::cmp::Ordering::Less }
                    else if key_lt(key, other) { std::cmp::Ordering::Greater }
                    else { std::cmp::Ordering::Equal }
                });
                if let Some(entry) = found {
                    let mut next = todo.clone();
                    next.extend((0..array_size(extra)).map(|i| Held::borrowed(array_get(extra, i))));
                    work.push((next, ctor_get(entry, 1)));
                }
            }
            let first = array_get(children, 0);
            if ctor_get(first, 0) == bx(0) { work.push((todo, ctor_get(first, 1))); }
        }
    }
    Ok(lean_rt::prims::sys::io_ok(result.into_object()) as u64)
}

lean_rt::prim! {
    /// `getMatchCore (d) (e)` in `MetaM`.
    fn match_core[C: Core](rt: H<C>, _a: Erased, root: Ref, e: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        let a = [root.raw(), e.borrow().raw(), ctx.raw(), sref.raw(), cctx.raw(), csref.raw(), bx(0)].map(|x| x as u64);
        owned(match_core_in(rt, &a))
    }
}

/// Root retrieval under `withReducible`, retaining Lean's key reduction and wildcard-first order.
/// `getMatchCore`'s arguments after the erased one, which it borrows.
fn match_core_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (root, input, context) = (a[0] as O, a[1] as O, a[2] as O);
    let context = unsafe {
        let config = ctor_get(context, 0);
        if *ctor_scalar(ctor_get(config, 0), 0, 9) == 2 { Held::borrowed(context) } else {
            inc(config);
            let config = rt.call(rt.host.fns.config_set_transparency, &[2, config as u64])? as O;
            let context = copy_ctor(context);
            dec(ctor_get(context, 0)); ctor_set(context, 0, config);
            Held(context)
        }
    };
    let mut result = Held(unsafe { alloc_array(0, 8) });
    if let Some(node) = super::simp::trie::map::find(root, bx(0)) {
        result = append(result, unsafe { ctor_get(node, 0) });
    }
    let mut args = [input as u64, 1, 1, context.0 as u64, a[3], a[4], a[5], a[6]];
    let reduced = Held(rt.call_borrowing(rt.host.fns.discr_tree[2], &args)? as O);
    unsafe {
        if tag(reduced.0) != 0 { return Ok(reduced.result()); }
        let pair = ctor_get(reduced.0, 0);
        let key = ctor_get(pair, 0);
        if key != bx(0) && let Some(node) = super::simp::trie::map::find(root, key) {
            args[..3].copy_from_slice(&[ctor_get(pair, 1) as u64, node as u64, result.0 as u64]);
            let matched = Held(match_loop_in(rt, &args)? as O);
            if tag(matched.0) != 0 { return Ok(matched.result()); }
            result = Held::borrowed(ctor_get(matched.0, 0));
        }
        let pair = alloc_ctor(0, 2, 0);
        inc(key); ctor_set(pair, 0, key); ctor_set(pair, 1, result.into_object());
        Ok(lean_rt::prims::sys::io_ok(pair) as u64)
    }
}

/// The arguments of a `MetaM` function of one expression, borrowed: `e` and the contexts and state references.
fn meta_args(e: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref) -> [u64; 6] {
    [e.raw(), ctx.raw(), sref.raw(), cctx.raw(), csref.raw(), bx(0)].map(|x| x as u64)
}

lean_rt::prim! {
    fn reduce_step[C: Core](rt: H<C>, e: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        owned(reduce_step_in(rt, &meta_args(e.borrow(), ctx, sref, cctx, csref)))
    }
}

lean_rt::prim! {
    fn reduce_root[C: Core](rt: H<C>, e: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        owned(reduce_root_in(rt, &meta_args(e.borrow(), ctx, sref, cctx, csref)))
    }
}

lean_rt::prim! {
    fn reduce_nested[C: Core](rt: H<C>, e: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        owned(reduce_nested_in(rt, &meta_args(e.borrow(), ctx, sref, cctx, csref)))
    }
}

fn reduce_step_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let mut e = Held::borrowed(a[0] as O);
    let [whnf, unfold, _, _] = rt.host.fns.discr_tree;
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
            let mut head = Ref::from_raw(next).cast::<lean::Expr>();
            while let ExprView::App(app) = head.view(rt)? { head = app.fn_(rt)?; }
            if !matches!(head.view(rt)?, ExprView::Fvar(_) | ExprView::Const(_) | ExprView::ForallE(_) | ExprView::Lit(_) | ExprView::Proj(_)) {
                inc(e.0);
                return Ok(lean_rt::prims::sys::io_ok(e.0) as u64);
            }
            e = Held::borrowed(next);
        }
    }
}

fn reduce_root_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let mut e = Held::borrowed(a[0] as O);
    let mut args = a.to_vec();
    loop {
        args[0] = e.0 as u64;
        let reduced = Held(reduce_step_in(rt, &args)? as O);
        unsafe {
            if tag(reduced.0) != 0 { return Ok(reduced.result()); }
            let value = ctor_get(reduced.0, 0);
            if !matches!(Ref::from_raw(value).cast::<lean::Expr>().view(rt)?, ExprView::Lam(_)) { return Ok(reduced.result()); }
            let eta = Held(rt.call_borrowing(rt.host.fns.discr_tree[3], &[value as u64])? as O);
            if is_scalar(eta.0) { return Ok(reduced.result()); }
            e = Held::borrowed(ctor_get(eta.0, 0));
        }
    }
}

fn reduce_nested_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let mut e = Held::borrowed(a[0] as O);
    let [whnf, unfold, _, eta] = rt.host.fns.discr_tree;
    let mut args = [0; 7];
    args[2..].copy_from_slice(&a[1..]);
    loop {
        args[1] = e.0 as u64;
        let normalized = Held(rt.call_borrowing(whnf, &args[1..])? as O);
        unsafe {
            if tag(normalized.0) != 0 { return Ok(normalized.result()); }
            e = Held::borrowed(ctor_get(normalized.0, 0));
        }
        drop(normalized);
        args[0] = e.0 as u64;
        args[1] = 0;
        let unfolded = Held(rt.call_borrowing(unfold, &args)? as O);
        unsafe {
            if tag(unfolded.0) != 0 { return Ok(unfolded.result()); }
            let next = ctor_get(unfolded.0, 0);
            if !is_scalar(next) { e = Held::borrowed(ctor_get(next, 0)); continue; }
            let expanded = Held(rt.call_borrowing(eta, &[e.0 as u64])? as O);
            if is_scalar(expanded.0) { inc(e.0); return Ok(lean_rt::prims::sys::io_ok(e.0) as u64); }
            e = Held::borrowed(ctor_get(expanded.0, 0));
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchCore", match_core::<C>());
    rt.over_typed("Lean.Meta.DiscrTree.reduce", reduce_nested::<C>());
    rt.over_typed("_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getKeyArgs", keys::key_args::<C>());
    rt.over_typed("_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.reduceUntilBadKey", reduce_root::<C>());
    rt.over_typed("_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.reduceUntilBadKey.step", reduce_step::<C>());
    rt.over_typed("_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchLoop", match_loop::<C>());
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
            use crate::{env::{Block, Const, Kind, Hints}, expr::BI, level::LevelStore};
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
            let app = elab.m.st.app(atom, var);
            let eta = elab.m.st.lam(binder, BI::Default, prop, app);
            let mut terms = vec![atom, lambda, forall, lit, beta, sort, eta];
            for kind in [crate::meta::MKind::Natural, crate::meta::MKind::SyntheticOpaque] {
                let mvar = elab.m.new_mvar(prop, kind);
                terms.push(mvar);
                terms.push(elab.m.st.app(atom, mvar));
            }
            for (i, body) in [atom, lambda, forall, beta, sort].into_iter().enumerate() {
                let name = elab.m.st.names.of(&format!("RootReduction.alias{i}"));
                let value = elab.m.st.persist(body).unwrap();
                elab.m.env.push(Const { name, lparams: vec![], ty: prop,
                    kind: Kind::Def { value, hints: Hints::Abbrev, all: Block::Alone, partial: false }, unsafe_: false });
                terms.push(elab.m.st.cnst(name, &[]));
            }
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let reductions = [
                (super::super::fun(rt, "Lean.Meta.DiscrTree.reduce"), reduce_nested_in::<Native> as fn(&mut Rt<H<Native>>, &[u64]) -> R<u64>),
                (super::super::fun(rt, "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.reduceUntilBadKey.step"), reduce_step_in::<Native> as fn(&mut Rt<H<Native>>, &[u64]) -> R<u64>),
                (super::super::fun(rt, "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.reduceUntilBadKey"), reduce_root_in::<Native>),
            ];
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
            let matching = super::super::fun(rt, "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchLoop");
            let core_matching = super::super::fun(rt, "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchCore");
            for name in ["_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchLoop",
                "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchLoop._redArg",
                "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchCore",
                "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchCore._redArg"] {
                if let Some(f) = rt.find(lean_rt::images::mk_name(name)) {
                    rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                    rt.fns[f as usize].host = false;
                }
            }
            fn node(keys: &[O], depth: usize, seed: usize) -> O {
                let children: Vec<_> = if depth == 0 { vec![] } else {
                    keys.iter().enumerate().map(|(i, &key)| {
                        let child = node(keys, depth - 1, 8 * seed + i + 1);
                        let pair = unsafe { alloc_ctor(0, 2, 0) };
                        inc(key);
                        unsafe { ctor_set(pair, 0, key); ctor_set(pair, 1, child); }
                        pair
                    }).collect()
                };
                let out = unsafe { alloc_ctor(0, 2, 0) };
                unsafe {
                    ctor_set(out, 0, lean_rt::prims::array::mk_array(&[bx(seed)]));
                    ctor_set(out, 1, lean_rt::prims::array::mk_array(&children));
                }
                out
            }
            let literal = unsafe { let o = alloc_ctor(0, 1, 0); ctor_set(o, 0, bx(7)); o };
            let lit_key = unsafe { let o = alloc_ctor(2, 1, 0); ctor_set(o, 0, literal); o };
            let const_key = unsafe {
                let o = alloc_ctor(4, 2, 0);
                ctor_set(o, 0, lean_rt::images::mk_name("RootReduction.atom")); ctor_set(o, 1, bx(0)); o
            };
            let mut keys = [bx(0), bx(1), lit_key, const_key, bx(5)];
            keys.sort_by(|&a, &b| if super::super::simp::trie::key_lt(a, b) { std::cmp::Ordering::Less }
                else if super::super::simp::trie::key_lt(b, a) { std::cmp::Ordering::Greater } else { std::cmp::Ordering::Equal });
            let tree = Held(node(&keys, 3, 1));
            let root = Held(unsafe {
                for &key in &keys { inc(key); inc(tree.0); }
                let root = alloc_ctor(1, 2, 0);
                ctor_set(root, 0, lean_rt::prims::array::mk_array(&keys));
                ctor_set(root, 1, lean_rt::prims::array::mk_array(&[tree.0; 5]));
                root
            });
            dec(lit_key); dec(const_key);
            for term in terms {
                let input = Held(super::super::handles::expr(&mut rt.host, term).into_raw());
                for (step, reduce) in reductions {
                    let mut results = Vec::new();
                    let mut matches = Vec::new();
                    let mut root_matches = Vec::new();
                    let mut key_results = Vec::new();
                    for native in [false, true] {
                        let mctx = super::super::state::initial(rt, &[term]).unwrap();
                        let state = unsafe {
                            let s = alloc_ctor(0, 5, 0);
                            for i in 0..5 { ctor_set(s, i, bx(0)); }
                            ctor_set(s, 0, mctx);
                            alloc_cell(REF, s, bx(0))
                        };
                        let env_root = super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
                        let env = env_root.0;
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
                        let args = [input.0 as u64, context.0 as u64, state as u64, core_context.0 as u64, core as u64, 0];
                        let output = if native { reduce(rt, &args) } else {
                            for (p, &arg) in rt.fns[step as usize].head.as_ref().unwrap().params.iter().zip(&args) {
                                if p.ty.is_obj() && !p.borrow { inc(arg as O); }
                            }
                            rt.call_ir(step, &args)
                        }.unwrap() as O;
                        unsafe { assert_eq!(tag(output), 0); let value = ctor_get(output, 0); inc(value); results.push(value); }
                        let key_function = rt.host.fns.discr_tree[2];
                        let mut keys = Vec::new();
                        let stuck_context = unsafe {
                            let ctx = copy_ctor(context.0);
                            let keyed = copy_ctor(ctor_get(ctx, 0));
                            let config = copy_ctor(ctor_get(keyed, 0));
                            *ctor_scalar(config, 0, 4) = 1;
                            *(ctor_scalar(keyed, 1, 0) as *mut u64) |= 1 << 7;
                            dec(ctor_get(keyed, 0)); ctor_set(keyed, 0, config);
                            dec(ctor_get(ctx, 0)); ctor_set(ctx, 0, keyed);
                            Held(ctx)
                        };
                        for is_match in [0, 1] { for root in [0, 1] { for context in [context.0, stuck_context.0] {
                            let mut key_args = vec![input.0 as u64, is_match, root];
                            key_args.extend_from_slice(&args[1..]);
                            key_args[3] = context as u64;
                            let out = if native { super::keys::key_args_in(rt, &key_args) } else {
                                for (p, &arg) in rt.fns[key_function as usize].head.as_ref().unwrap().params.iter().zip(&key_args) {
                                    if p.ty.is_obj() && !p.borrow { inc(arg as O); }
                                }
                                rt.call_ir(key_function, &key_args)
                            }.unwrap() as O;
                            keys.push(Held(out));
                        } } }
                        key_results.push(keys);
                        inc(input.0);
                        let todo = Held(lean_rt::prims::array::mk_array(&[input.0]));
                        let initial = Held(lean_rt::prims::array::mk_array(&[bx(100)]));
                        let mut args = vec![bx(0) as u64; rt.fns[matching as usize].head.as_ref().unwrap().params.len()];
                        let start = args.len() - 8;
                        args[start..].copy_from_slice(&[todo.0 as u64, tree.0 as u64, initial.0 as u64,
                            context.0 as u64, state as u64, core_context.0 as u64, core as u64, 0]);
                        let found = Held(if native { match_loop_in(rt, &args[start..]) }
                            else { rt.call_borrowing(matching, &args) }.unwrap() as O);
                        unsafe {
                            assert_eq!(tag(found.0), 0);
                            let values = ctor_get(found.0, 0);
                            matches.push((0..array_size(values)).map(|i| unbx(array_get(values, i))).collect::<Vec<_>>());
                        }
                        let mut args = vec![bx(0) as u64; rt.fns[core_matching as usize].head.as_ref().unwrap().params.len()];
                        let start = args.len() - 7;
                        args[start..].copy_from_slice(&[root.0 as u64, input.0 as u64,
                            context.0 as u64, state as u64, core_context.0 as u64, core as u64, 0]);
                        let found = Held(if native { match_core_in(rt, &args[start..]) }
                            else { rt.call_borrowing(core_matching, &args) }.unwrap() as O);
                        unsafe {
                            assert_eq!(tag(found.0), 0);
                            let pair = ctor_get(found.0, 0);
                            let key = Held::borrowed(ctor_get(pair, 0));
                            let values = ctor_get(pair, 1);
                            root_matches.push((key, (0..array_size(values)).map(|i| unbx(array_get(values, i))).collect::<Vec<_>>()));
                        }
                        dec(output); dec(state); dec(core);
                    }
                    assert!(terms::eq(rt, unsafe { Ref::from_raw(results[0]).cast() }, unsafe { Ref::from_raw(results[1]).cast() }, false).unwrap());
                    assert_eq!(matches[0], matches[1]);
                    assert!(!super::super::simp::trie::key_lt(root_matches[0].0.0, root_matches[1].0.0));
                    assert!(!super::super::simp::trie::key_lt(root_matches[1].0.0, root_matches[0].0.0));
                    assert_eq!(root_matches[0].1, root_matches[1].1);
                    for (left, right) in key_results[0].iter().zip(&key_results[1]) { unsafe {
                        assert_eq!(tag(left.0), tag(right.0));
                        assert_eq!(tag(left.0), 0);
                        let (left, right) = (ctor_get(left.0, 0), ctor_get(right.0, 0));
                        let (a, b) = (ctor_get(left, 0), ctor_get(right, 0));
                        assert!(!super::super::simp::trie::key_lt(a, b) && !super::super::simp::trie::key_lt(b, a));
                        let (a, b) = (ctor_get(left, 1), ctor_get(right, 1));
                        assert_eq!(array_size(a), array_size(b));
                        for i in 0..array_size(a) { assert!(terms::eq(rt, unsafe { Ref::from_raw(array_get(a, i)).cast() }, unsafe { Ref::from_raw(array_get(b, i)).cast() }, false).unwrap()); }
                    } }

                    for value in results { dec(value); }
                }
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
