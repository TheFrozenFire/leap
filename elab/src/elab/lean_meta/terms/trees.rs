//! Lean's size-balanced name trees (`Std.Data.DTreeMap.Internal.Operations.insert`).
use super::*;
use lean_rt::interp::Own;
use std::cmp::Ordering;

fn size(t: O) -> usize { if is_scalar(t) { 0 } else { unsafe { unbx(ctor_get(t, 0)) } } }

/// Split an owned node, retaining shared fields and transferring exclusive ones.
fn split(t: O) -> (O, O, O, O, O) {
    unsafe {
        let fields = (ctor_get(t, 1), ctor_get(t, 2), ctor_get(t, 3), ctor_get(t, 4));
        if is_exclusive(t) { (t, fields.0, fields.1, fields.2, fields.3) }
        else {
            for field in [fields.0, fields.1, fields.2, fields.3] { inc(field); }
            dec(t);
            (bx(0), fields.0, fields.1, fields.2, fields.3)
        }
    }
}

/// Construct a node from owned fields, reusing its exclusive cell.
fn node(cell: O, k: O, v: O, l: O, r: O) -> O {
    unsafe {
        let out = if is_scalar(cell) { alloc_ctor(0, 5, 0) } else { cell };
        ctor_set(out, 0, bx(1 + size(l) + size(r)));
        for (i, value) in [k, v, l, r].into_iter().enumerate() { ctor_set(out, i + 1, value); }
        out
    }
}

/// `balanceL`/`balanceR`: delta is 3, ratio is 2; each call grows at most one child by one.
fn balance(cell: O, k: O, v: O, l: O, r: O) -> O {
    let (ls, rs) = (size(l), size(r));
    if ls + rs <= 1 { return node(cell, k, v, l, r); }
    if ls > 3 * rs {
        let (lc, lk, lv, ll, lr) = split(l);
        if size(lr) < 2 * size(ll) {
            let right = node(cell, k, v, lr, r);
            node(lc, lk, lv, ll, right)
        } else {
            let (lrc, lrk, lrv, lrl, lrr) = split(lr);
            let left = node(lc, lk, lv, ll, lrl);
            let right = node(cell, k, v, lrr, r);
            node(lrc, lrk, lrv, left, right)
        }
    } else if rs > 3 * ls {
        let (rc, rk, rv, rl, rr) = split(r);
        if size(rl) < 2 * size(rr) {
            let left = node(cell, k, v, l, rl);
            node(rc, rk, rv, left, rr)
        } else {
            let (rlc, rlk, rlv, rll, rlr) = split(rl);
            let left = node(cell, k, v, l, rll);
            let right = node(rc, rk, rv, rlr, rr);
            node(rlc, rlk, rlv, left, right)
        }
    } else { node(cell, k, v, l, r) }
}

fn insert_new(t: O, key: O, value: O) -> O {
    if is_scalar(t) { return node(bx(0), key, value, bx(1), bx(1)); }
    let (cell, k, v, l, r) = split(t);
    match unsafe { lean_rt::name::name_quick_cmp(key, k) } {
        Ordering::Less => balance(cell, k, v, insert_new(l, key, value), r),
        Ordering::Greater => balance(cell, k, v, l, insert_new(r, key, value)),
        Ordering::Equal => { dec(k); dec(v); node(cell, key, value, l, r) }
    }
}

/// Consume the tree, key and value with Lean's exclusive-node reuse.
fn insert(t: O, key: O, value: O, replace: bool) -> O {
    if replace { insert_new(t, key, value) }
    else { insert_if_new(t, key, value, true).unwrap_or(t) }
}

/// Delay mutation until a missing leaf is found. A shared ancestor makes its path borrowed, even when a
/// descendant has a single reference; unchanged paths retain their original nodes on a duplicate.
fn insert_if_new(t: O, key: O, value: O, owned: bool) -> Option<O> {
    if is_scalar(t) { return Some(node(bx(0), key, value, bx(1), bx(1))); }
    unsafe {
        let (k, v, l, r) = (ctor_get(t, 1), ctor_get(t, 2), ctor_get(t, 3), ctor_get(t, 4));
        let order = lean_rt::name::name_quick_cmp(key, k);
        if order == Ordering::Equal { dec(key); dec(value); return None; }
        let exclusive = owned && is_exclusive(t);
        let child = insert_if_new(if order == Ordering::Less { l } else { r }, key, value, exclusive)?;
        if !exclusive {
            inc(k); inc(v); inc(if order == Ordering::Less { r } else { l });
            if owned { dec(t); }
        }
        let cell = if exclusive { t } else { bx(0) };
        Some(if order == Ordering::Less { balance(cell, k, v, child, r) }
            else { balance(cell, k, v, l, child) })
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
    rt.over("Lean.NameMap.insert", map_insert, Own::Decl);
    rt.over("Lean.NameSet.insert", set_insert, Own::Decl);
    rt.over("Lean.FVarIdSet.insert", set_insert, Own::Decl);
    rt.over("Std.DTreeMap.Internal.Impl.insert._at_.Lean.instSingletonFVarIdFVarIdSet.spec_1._redArg", impl_insert, Own::Decl);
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
                    if i % 19 == 0 { inc(expected); inc(actual); retained.push((expected, actual)); }
                    inc(name);
                    let native = insert(actual, name, value, true);
                    assert!(unsafe { equal(next, native) }, "order {order}, insertion {i}");
                    dec(expected); dec(name);
                    (expected, actual) = (next, native);
                }
                for (old, native) in retained { assert!(unsafe { equal(old, native) }); dec(old); dec(native); }
                dec(expected); dec(actual);
            }
            for &f in &functions[1..] {
                let (mut expected, mut actual) = (bx(1), bx(1));
                let mut retained = Vec::new();
                for i in 0..512 {
                    let name = lean_rt::images::mk_name(&format!("set{}", (i * 113) % 257));
                    let next = rt.call_borrowing(f, &[expected as u64, name as u64]).unwrap() as O;
                    if i % 19 == 0 { inc(expected); inc(actual); retained.push((expected, actual)); }
                    inc(name);
                    let native = insert(actual, name, bx(0), false);
                    assert!(unsafe { equal(next, native) });
                    if i >= 257 { assert_eq!(native, actual); }
                    dec(expected); dec(name);
                    (expected, actual) = (next, native);
                }
                for (old, native) in retained { assert!(unsafe { equal(old, native) }); dec(old); dec(native); }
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
                inc(name);
                let native = impl_insert(rt, &[name as u64, bx(0) as u64, actual as u64]).unwrap() as O;
                assert!(unsafe { equal(next, native) });
                dec(expected); dec(name);
                (expected, actual) = (next, native);
            }
            dec(expected); dec(actual);
        }).unwrap().join().unwrap();
    }
}
