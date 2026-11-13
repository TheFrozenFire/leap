//! Lean's size-balanced name trees (`Std.Data.DTreeMap.Internal.Operations.insert`).
use super::*;
use lean_rt::interp::Own;
use std::cmp::Ordering;

fn size(t: O) -> usize { if is_scalar(t) { 0 } else { unsafe { unbx(ctor_get(t, 0)) } } }

/// Construct a node from borrowed fields.
fn node(k: O, v: O, l: O, r: O) -> O {
    unsafe {
        let out = alloc_ctor(0, 5, 0);
        ctor_set(out, 0, bx(1 + size(l) + size(r)));
        for (i, value) in [k, v, l, r].into_iter().enumerate() {
            inc(value); ctor_set(out, i + 1, value);
        }
        out
    }
}

/// `balanceL`/`balanceR`: delta is 3, ratio is 2; each call grows at most one child by one.
fn balance(k: O, v: O, l: O, r: O) -> O {
    let (ls, rs) = (size(l), size(r));
    unsafe {
        if ls + rs <= 1 { return node(k, v, l, r); }
        if ls > 3 * rs {
            let (lk, lv, ll, lr) = (ctor_get(l, 1), ctor_get(l, 2), ctor_get(l, 3), ctor_get(l, 4));
            if size(lr) < 2 * size(ll) {
                let right = node(k, v, lr, r);
                let result = node(lk, lv, ll, right);
                dec(right); result
            } else {
                let (lrk, lrv, lrl, lrr) = (ctor_get(lr, 1), ctor_get(lr, 2), ctor_get(lr, 3), ctor_get(lr, 4));
                let left = node(lk, lv, ll, lrl);
                let right = node(k, v, lrr, r);
                let result = node(lrk, lrv, left, right);
                dec(left); dec(right); result
            }
        } else if rs > 3 * ls {
            let (rk, rv, rl, rr) = (ctor_get(r, 1), ctor_get(r, 2), ctor_get(r, 3), ctor_get(r, 4));
            if size(rl) < 2 * size(rr) {
                let left = node(k, v, l, rl);
                let result = node(rk, rv, left, rr);
                dec(left); result
            } else {
                let (rlk, rlv, rll, rlr) = (ctor_get(rl, 1), ctor_get(rl, 2), ctor_get(rl, 3), ctor_get(rl, 4));
                let left = node(k, v, l, rll);
                let right = node(rk, rv, rlr, rr);
                let result = node(rlk, rlv, left, right);
                dec(left); dec(right); result
            }
        } else { node(k, v, l, r) }
    }
}

fn insert(mut t: O, key: O, value: O, replace: bool) -> O {
    let root = t;
    let mut path = Vec::new();
    unsafe {
        while !is_scalar(t) {
            let order = lean_rt::name::name_quick_cmp(key, ctor_get(t, 1));
            if order == Ordering::Equal {
                if !replace { inc(root); return root; }
                break;
            }
            path.push((t, order));
            t = ctor_get(t, if order == Ordering::Less { 3 } else { 4 });
        }
        let mut out = if is_scalar(t) { node(key, value, bx(1), bx(1)) }
            else { node(key, value, ctor_get(t, 3), ctor_get(t, 4)) };
        for (parent, order) in path.into_iter().rev() {
            let (l, r) = if order == Ordering::Less { (out, ctor_get(parent, 4)) } else { (ctor_get(parent, 3), out) };
            let next = balance(ctor_get(parent, 1), ctor_get(parent, 2), l, r);
            dec(out); out = next;
        }
        out
    }
}

fn map_insert<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let a = &a[a.len() - 3..];
    Ok(insert(a[0] as O, a[1] as O, a[2] as O, true) as u64)
}
fn set_insert<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    Ok(insert(a[0] as O, a[1] as O, bx(0), false) as u64)
}

fn impl_insert<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    Ok(insert(a[2] as O, a[0] as O, a[1] as O, true) as u64)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Lean.NameMap.insert", map_insert, Own::Borrow);
    rt.over("Lean.NameSet.insert", set_insert, Own::Borrow);
    rt.over("Lean.FVarIdSet.insert", set_insert, Own::Borrow);
    rt.over("Std.DTreeMap.Internal.Impl.insert._at_.Lean.instSingletonFVarIdFVarIdSet.spec_1._redArg", impl_insert, Own::Borrow);
}

#[cfg(test)]
mod tests {
    use super::*;

    unsafe fn equal(a: O, b: O) -> bool {
        unsafe {
            if a == b { return true; }
            if is_scalar(a) || is_scalar(b) { return false; }
            size(a) == size(b) && name_eq(ctor_get(a, 1), ctor_get(b, 1))
                && ctor_get(a, 2) == ctor_get(b, 2)
                && equal(ctor_get(a, 3), ctor_get(b, 3)) && equal(ctor_get(a, 4), ctor_get(b, 4))
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_tree_insert_preserves_lean_shape_and_persistent_branches() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let functions: Vec<_> = ["Lean.NameMap.insert", "Lean.NameSet.insert", "Lean.FVarIdSet.insert"]
                .into_iter().map(|name| super::super::super::fun(rt, name)).collect();
            for &f in &functions { rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir; rt.fns[f as usize].host = false; }
            for order in 0..3 {
                let (mut expected, mut actual) = (bx(1), bx(1));
                let mut retained = Vec::new();
                for i in 0..512 {
                    let j = match order { 0 => i, 1 => 511 - i, _ => (i * 113) % 257 };
                    let parent = lean_rt::images::mk_name("tree");
                    let name = lean_rt::name::mk_name_num(parent, j);
                    let value = bx(i);
                    let next = rt.call_borrowing(functions[0], &[bx(0) as u64, expected as u64, name as u64, value as u64]).unwrap() as O;
                    let native = insert(actual, name, value, true);
                    assert!(unsafe { equal(next, native) }, "order {order}, insertion {i}");
                    if i % 19 == 0 { inc(expected); inc(actual); retained.push((expected, actual)); }
                    dec(expected); dec(actual); dec(name);
                    (expected, actual) = (next, native);
                }
                for (old, native) in retained { assert!(unsafe { equal(old, native) }); dec(old); dec(native); }
                dec(expected); dec(actual);
            }
            for &f in &functions[1..] {
                let (mut expected, mut actual) = (bx(1), bx(1));
                for i in 0..512 {
                    let name = lean_rt::images::mk_name(&format!("set{}", (i * 113) % 257));
                    let next = rt.call_borrowing(f, &[expected as u64, name as u64]).unwrap() as O;
                    let native = insert(actual, name, bx(0), false);
                    assert!(unsafe { equal(next, native) });
                    if i >= 257 { assert_eq!(native, actual); }
                    dec(expected); dec(actual); dec(name);
                    (expected, actual) = (next, native);
                }
                dec(expected); dec(actual);
            }
            let f = super::super::super::fun(rt, "Std.DTreeMap.Internal.Impl.insert._at_.Lean.instSingletonFVarIdFVarIdSet.spec_1._redArg");
            assert_eq!(rt.fns[f as usize].head.as_ref().unwrap().params.len(), 3);
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let (mut expected, mut actual) = (bx(1), bx(1));
            for i in 0..512 {
                let name = lean_rt::images::mk_name(&format!("core{}", (i * 113) % 257));
                let args = [name as u64, bx(0) as u64, expected as u64];
                let next = rt.call_borrowing(f, &args).unwrap() as O;
                let native = impl_insert(rt, &[name as u64, bx(0) as u64, actual as u64]).unwrap() as O;
                assert!(unsafe { equal(next, native) });
                dec(expected); dec(actual); dec(name);
                (expected, actual) = (next, native);
            }
            dec(expected); dec(actual);
        }).unwrap().join().unwrap();
    }
}
