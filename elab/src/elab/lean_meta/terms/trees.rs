//! Lean's size-balanced name trees (`Std.Data.DTreeMap.Internal.Operations.insert`).
use super::*;
use super::raw::*;
use lean_rt::interp::Own;
use lean_rt::typed::take;
use std::cmp::Ordering;

/// `Impl.leaf`.
fn leaf() -> Obj { Obj::scalar(1) }

fn size(t: Ref) -> usize { if t.is_scalar() { 0 } else { t.field(0).unbox() } }

fn cmp(key: Ref, k: Ref) -> Ordering {
    lean_rt::name::name_quick_cmp(key, k)
}

/// Split a node into its exclusive cell (for reuse) and its key, value and children: an exclusive node gives up its
/// fields, a shared one shares them.
fn split(mut t: Obj) -> (Option<Obj>, Obj, Obj, Obj, Obj) {
    if t.is_exclusive() {
        let (k, v, l, r) = (t.take(1), t.take(2), t.take(3), t.take(4));
        (Some(t), k, v, l, r)
    } else {
        let n = t.borrow();
        (None, n.field(1).to_owned(), n.field(2).to_owned(), n.field(3).to_owned(), n.field(4).to_owned())
    }
}

/// Construct a node from owned fields, reusing its exclusive cell.
fn node(cell: Option<Obj>, k: Obj, v: Obj, l: Obj, r: Obj) -> Obj {
    let size = Obj::scalar(1 + size(l.borrow()) + size(r.borrow()));
    match cell {
        None => Obj::ctor(0, [size, k, v, l, r], 0),
        Some(mut out) => {
            for (i, value) in [size, k, v, l, r].into_iter().enumerate() { out.set(i, value); }
            out
        }
    }
}

/// `balanceL`/`balanceR`: delta is 3, ratio is 2; each call grows at most one child by one.
fn balance(cell: Option<Obj>, k: Obj, v: Obj, l: Obj, r: Obj) -> Obj {
    let (ls, rs) = (size(l.borrow()), size(r.borrow()));
    if ls + rs <= 1 { return node(cell, k, v, l, r); }
    if ls > 3 * rs {
        let (lc, lk, lv, ll, lr) = split(l);
        if size(lr.borrow()) < 2 * size(ll.borrow()) {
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
        if size(rl.borrow()) < 2 * size(rr.borrow()) {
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

fn insert_new(t: Obj, key: Obj, value: Obj) -> Obj {
    if t.borrow().is_scalar() { return node(None, key, value, leaf(), leaf()); }
    let (cell, k, v, l, r) = split(t);
    match cmp(key.borrow(), k.borrow()) {
        Ordering::Less => balance(cell, k, v, insert_new(l, key, value), r),
        Ordering::Greater => balance(cell, k, v, l, insert_new(r, key, value)),
        Ordering::Equal => { drop((k, v)); node(cell, key, value, l, r) }
    }
}

/// Consume the tree, key and value with Lean's exclusive-node reuse.
fn insert(t: Obj, key: Obj, value: Obj, replace: bool) -> Obj {
    if replace { insert_new(t, key, value) }
    else { insert_if_new(t, key, value).unwrap_or_else(|t| t) }
}

/// Delay mutation until a missing leaf is found: the new tree, or `t` back unchanged (and `key` and `value`
/// released) when it has the key. A shared node makes the path below it borrowed (`insert_if_new_shared`), even when
/// a descendant has a single reference; unchanged paths retain their original nodes on a duplicate.
fn insert_if_new(mut t: Obj, key: Obj, value: Obj) -> Result<Obj, Obj> {
    if t.borrow().is_scalar() { return Ok(node(None, key, value, leaf(), leaf())); }
    if !t.is_exclusive() {
        return match insert_if_new_shared(t.borrow(), key, value) {
            Some(n) => { drop(t); Ok(n) }
            None => Err(t),
        };
    }
    let order = cmp(key.borrow(), t.borrow().field(1));
    if order == Ordering::Equal { drop((key, value)); return Err(t); }
    let i = if order == Ordering::Less { 3 } else { 4 };
    match insert_if_new(t.take(i), key, value) {
        Ok(child) => {
            let (k, v, sibling) = (t.take(1), t.take(2), t.take(7 - i));
            Ok(if order == Ordering::Less { balance(Some(t), k, v, child, sibling) }
                else { balance(Some(t), k, v, sibling, child) })
        }
        Err(child) => { t.set(i, child); Err(t) }
    }
}

/// [`insert_if_new`] below a shared node, which it leaves as it is: the new nodes of the path, or `None`.
fn insert_if_new_shared(t: Ref, key: Obj, value: Obj) -> Option<Obj> {
    if t.is_scalar() { return Some(node(None, key, value, leaf(), leaf())); }
    let (k, v, l, r) = (t.field(1), t.field(2), t.field(3), t.field(4));
    let order = cmp(key.borrow(), k);
    if order == Ordering::Equal { drop((key, value)); return None; }
    let child = insert_if_new_shared(if order == Ordering::Less { l } else { r }, key, value)?;
    let (k, v) = (k.to_owned(), v.to_owned());
    Some(if order == Ordering::Less { balance(None, k, v, child, r.to_owned()) }
        else { balance(None, k, v, l.to_owned(), child) })
}

fn map_insert<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let n = a.len();
    let (t, key, value) = unsafe { (take(a, n - 3), take(a, n - 2), take(a, n - 1)) };
    Ok(insert(t, key, value, true).into_raw() as u64)
}
fn set_insert<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (t, key) = unsafe { (take(a, 0), take(a, 1)) };
    Ok(insert(t, key, Obj::scalar(0), false).into_raw() as u64)
}

fn impl_insert<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (key, value, t) = unsafe { (take(a, 0), take(a, 1), take(a, 2)) };
    Ok(insert(t, key, value, true).into_raw() as u64)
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
            size(Ref::from_raw(a)) == size(Ref::from_raw(b)) && lean_rt::name::name_eq(Ref::from_raw(ctor_get(a, 1)), Ref::from_raw(ctor_get(b, 1)))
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
                    let native = unsafe { insert(Obj::from_raw(actual), Obj::from_raw(name), Obj::from_raw(value), true) }.into_raw();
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
                    let native = unsafe { insert(Obj::from_raw(actual), Obj::from_raw(name), Obj::scalar(0), false) }.into_raw();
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
