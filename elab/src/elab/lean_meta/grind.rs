//! Lean core's E-matching argument dispatch, retaining its assignment and equality operations.
use super::{MetaHost, terms};
use crate::core::Core;
use lean_rt::{interp::{Own, R, Rt}, obj::*};

type H<C> = MetaHost<C>;

fn call<C: Core>(rt: &mut Rt<H<C>>, index: usize, values: &[u64], context: &[u64]) -> R<O> {
    let mut args = [0; 14];
    args[..values.len()].copy_from_slice(values);
    args[values.len()..values.len() + context.len()].copy_from_slice(context);
    rt.call_borrowing(rt.host.fns.ematch[index], &args[..values.len() + context.len()]).map(|o| o as O)
}

fn some_choice(c: O) -> u64 {
    unsafe {
        inc(c);
        let some = alloc_ctor(1, 1, 0);
        ctor_set(some, 0, c);
        lean_rt::prims::sys::io_ok(some) as u64
    }
}

fn constraint(c: O, kind: u8, gen_info: Option<O>, p: O, k: Option<O>, e: O) -> u64 {
    unsafe {
        let gen_info = match gen_info {
            None => bx(0),
            Some(info) => {
                let some = alloc_ctor(1, 1, 0);
                inc(info); ctor_set(some, 0, info); some
            }
        };
        let cnstr = alloc_ctor(kind, if kind == 0 { 3 } else { 4 }, 0);
        ctor_set(cnstr, 0, gen_info);
        inc(p); ctor_set(cnstr, 1, p);
        if let Some(k) = k { inc(k); ctor_set(cnstr, 2, k); }
        inc(e); ctor_set(cnstr, if kind == 0 { 2 } else { 3 }, e);
        let result = copy_ctor(c);
        let cons = alloc_ctor(1, 2, 0);
        ctor_set(cons, 0, cnstr);
        ctor_set(cons, 1, ctor_get(result, 0));
        ctor_set(result, 0, cons);
        let out = some_choice(result);
        dec(result);
        out
    }
}

fn match_ground<C: Core>(rt: &mut Rt<H<C>>, c: O, p: O, e: O, gen_info: Option<O>, context: &[u64]) -> R<u64> {
    let out = call(rt, 6, &[p as u64, e as u64], context)?;
    if unsafe { tag(out) } != 0 { return Ok(out as u64); }
    let matched = unsafe { unbx(ctor_get(out, 0)) } != 0;
    dec(out);
    if !matched { return Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64); }
    match gen_info {
        None => Ok(some_choice(c)),
        Some(info) => call(rt, 7, &[info as u64, c as u64, e as u64], context).map(|out| out as u64),
    }
}

fn after_source<C: Core>(rt: &mut Rt<H<C>>, c: O, a: &[u64]) -> R<u64> {
    let (p, e, context) = (a[1] as O, a[2] as O, &a[3..]);
    if terms::tag_of(rt, p)? == 0 {
        let idx = terms::field(rt, p, 0)?;
        return call(rt, 5, &[c as u64, idx as u64, e as u64], context).map(|out| out as u64);
    }
    let mut owned = Vec::new();
    let out = (|| {
        let ground = call(rt, 1, &[p as u64], &[])?;
        owned.push(ground);
        if !is_scalar(ground) { return match_ground(rt, c, unsafe { ctor_get(ground, 0) }, e, None, context); }
        let offset = call(rt, 2, &[p as u64], &[])?;
        owned.push(offset);
        if !is_scalar(offset) {
            let pair = unsafe { ctor_get(offset, 0) };
            let (inner, k) = unsafe { (ctor_get(pair, 0), ctor_get(pair, 1)) };
            let nested = call(rt, 2, &[inner as u64], &[])?;
            let invalid = !is_scalar(nested);
            dec(nested);
            if invalid || rt.call_borrowing(rt.host.fns.ematch[0], &[inner as u64])? != 0 { return rt.fallback(a); }
            return Ok(constraint(c, 1, None, inner, Some(k), e));
        }
        let generated = call(rt, 3, &[p as u64], &[])?;
        owned.push(generated);
        if !is_scalar(generated) {
            let pair = unsafe { ctor_get(generated, 0) };
            let (info, p) = unsafe { (ctor_get(pair, 0), ctor_get(pair, 1)) };
            if terms::tag_of(rt, p)? == 0 {
                let idx = terms::field(rt, p, 0)?;
                let assigned = call(rt, 5, &[c as u64, idx as u64, e as u64], context)?;
                if unsafe { tag(assigned) } != 0 || is_scalar(unsafe { ctor_get(assigned, 0) }) { return Ok(assigned as u64); }
                let choice = unsafe { ctor_get(ctor_get(assigned, 0), 0) };
                let out = call(rt, 7, &[info as u64, choice as u64, e as u64], context);
                dec(assigned);
                return out.map(|out| out as u64);
            }
            let ground = call(rt, 1, &[p as u64], &[])?;
            owned.push(ground);
            if !is_scalar(ground) { return match_ground(rt, c, unsafe { ctor_get(ground, 0) }, e, Some(info), context); }
            let offset = call(rt, 2, &[p as u64], &[])?;
            owned.push(offset);
            if !is_scalar(offset) {
                let pair = unsafe { ctor_get(offset, 0) };
                return Ok(constraint(c, 1, Some(info), unsafe { ctor_get(pair, 0) }, Some(unsafe { ctor_get(pair, 1) }), e));
            }
            return Ok(constraint(c, 0, Some(info), p, None, e));
        }
        Ok(constraint(c, 0, None, p, None, e))
    })();
    for o in owned { dec(o); }
    out
}

fn match_arg<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if rt.call_borrowing(rt.host.fns.ematch[0], &[a[1]])? != 0 { return Ok(some_choice(a[0] as O)); }
    let saved = call(rt, 4, &[a[0], a[2]], &a[3..])?;
    if unsafe { tag(saved) } != 0 { return Ok(saved as u64); }
    let out = after_source(rt, unsafe { ctor_get(saved, 0) }, a);
    dec(saved);
    out
}

struct ExprKeys;

impl super::phm::Keys for ExprKeys {
    type Error = lean_rt::interp::Trap;
    fn hash(&mut self, key: O) -> R<u64> { Ok((key as usize >> 3) as u64) }
    fn equal(&mut self, key: O, other: O) -> R<bool> { Ok(key == other) }
}

/// Lean's `ParentSet.insert`: retain its list order and its expression equality.
fn parent_insert<C: Core>(rt: &mut Rt<H<C>>, parents: O, parent: O) -> R<O> {
    let mut cursor = parents;
    while !is_scalar(cursor) {
        if terms::eq(rt, parent, unsafe { ctor_get(cursor, 0) }, false)? {
            inc(parents);
            return Ok(parents);
        }
        cursor = unsafe { ctor_get(cursor, 1) };
    }
    unsafe {
        let cons = alloc_ctor(1, 2, 0);
        inc(parent); ctor_set(cons, 0, parent);
        inc(parents); ctor_set(cons, 1, parents);
        Ok(cons)
    }
}

unsafe fn unique(o: O) -> O {
    unsafe {
        if is_exclusive(o) { o } else { let copy = copy_ctor(o); dec(o); copy }
    }
}

/// `GoalM`'s reduced argument form: parent, child, goal reference, world.
fn register_parent<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    unsafe {
        let goal_ref = a[2] as O;
        let goal = *cell_val(goal_ref);
        let found = rt.call_borrowing(rt.host.fns.grind_root, &[goal as u64, a[1]])? as O;
        let root = if is_scalar(found) { a[1] as O } else { ctor_get(found, 0) };
        let state = ctor_get(goal, 0);
        let map = ctor_get(state, 3);
        let hash = (root as usize >> 3) as u64;
        let parents = super::phm::phm_find(map, hash, |other| Ok::<_, lean_rt::interp::Trap>(root == other))?.map_or(bx(0), |(_, value)| value);
        let parents = match parent_insert(rt, parents, a[0] as O) {
            Ok(value) => value,
            Err(err) => { dec(found); return Err(err); }
        };
        // `Ref.take` transfers the goal; retained versions force copies at each shared node.
        *cell_val(goal_ref) = bx(0);
        let goal = unique(goal);
        let state = unique(ctor_get(goal, 0));
        ctor_set(goal, 0, state);
        inc(root);
        let map = super::phm::phm_insert(&mut ExprKeys, ctor_get(state, 3), hash, 1, root, parents)?;
        ctor_set(state, 3, map);
        *cell_val(goal_ref) = goal;
        dec(found);
        Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("_private.Lean.Meta.Tactic.Grind.EMatch.0.Lean.Meta.Grind.EMatch.matchArg?", match_arg, Own::Borrow);
    rt.over("Lean.Meta.Grind.registerParent._redArg", register_parent, Own::Borrow);
}

#[cfg(test)]
mod tests {
    use super::*;

    unsafe fn same(a: O, b: O) {
        unsafe {
            if a == b { return; }
            assert!(!is_scalar(a) && !is_scalar(b));
            assert_eq!(tag(a), tag(b));
            if tag(a) == ARRAY {
                assert_eq!(array_size(a), array_size(b));
                for j in 0..array_size(a) { same(array_get(a, j), array_get(b, j)); }
            } else {
                assert!(tag(a) <= MAX_CTOR_TAG);
                assert_eq!(ctor_num_objs(a), ctor_num_objs(b));
                for j in 0..ctor_num_objs(a) { same(ctor_get(a, j), ctor_get(b, j)); }
            }
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn parent_registration_preserves_lean_maps_lists_and_shared_goals() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let f = super::super::fun(rt, "Lean.Meta.Grind.registerParent._redArg");
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let init = super::super::fun(rt, "Lean.Meta.Grind.instInhabitedGoal");
            let goal = rt.call(init, &[]).unwrap() as O;
            unsafe {
                inc(goal);
                let expected = alloc_cell(REF, goal, bx(0));
                let actual = alloc_cell(REF, goal, bx(0));
                let mut pool = Vec::new();
                for i in 0..64 {
                    let name = lean_rt::images::mk_name(&format!("Parents.x{}", i % 17));
                    pool.push(rt.call(rt.host.hs.expr_ctor[1], &[name as u64]).unwrap() as O);
                }
                let mut versions = Vec::new();
                for i in 0..800 {
                    let parent = pool[(i * 7 + i / 13) % pool.len()];
                    let child = pool[(i * 11 + i / 7) % pool.len()];
                    let result = rt.call_borrowing(f, &[parent as u64, child as u64, expected as u64, 0]).unwrap() as O;
                    dec(result);
                    let result = register_parent(rt, &[parent as u64, child as u64, actual as u64, 0]).unwrap() as O;
                    dec(result);
                    same(*cell_val(expected), *cell_val(actual));
                    if i % 31 == 0 {
                        let (a, b) = (*cell_val(expected), *cell_val(actual));
                        inc(a); inc(b); versions.push((a, b));
                    }
                }
                for (a, b) in versions { same(a, b); dec(a); dec(b); }
                for p in pool { dec(p); }
                dec(actual); dec(expected);
            }
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
