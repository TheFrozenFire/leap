//! Lean's size-balanced name trees (`Std.Data.DTreeMap.Internal.Operations.insert`).
use super::*;
use lean_rt::typed::Erased;
use lean_rt::views::{TreeImpl, TreeImplInnerMut, TreeImplMut, TreeImplView};
use std::cmp::Ordering;

/// A tree of names (`NameMap α`, `NameSet`, `FVarIdSet`).
type Tree = TreeImpl<lean::Name, Any>;
/// An exclusive node, its fields taken.
type Cell = TreeImplInnerMut<lean::Name, Any>;

fn leaf() -> Obj<Tree> { Obj::<Tree>::leaf() }

fn size(t: Ref<Tree>) -> usize {
    match t.view() { TreeImplView::Inner(n) => n.size().to_machine().expect("a name tree size fits usize"), TreeImplView::Leaf => 0 }
}

/// Split a node into its exclusive cell (for reuse) and its key, value and children: an exclusive node gives up its
/// fields, a shared one shares them.
fn split(t: Obj<Tree>) -> (Option<Cell>, Obj<lean::Name>, Obj, Obj<Tree>, Obj<Tree>) {
    if t.is_exclusive() {
        let TreeImplMut::Inner(mut c) = t.into_mut() else { unreachable!("a node") };
        let (k, v, l, r) = (c.take_k(), c.take_v(), c.take_l(), c.take_r());
        (Some(c), k, v, l, r)
    } else {
        let TreeImplView::Inner(n) = t.borrow().view() else { unreachable!("a node") };
        (None, n.k().to_owned(), n.v().to_owned(), n.l().to_owned(), n.r().to_owned())
    }
}

/// Construct a node from owned fields, reusing its exclusive cell.
fn node(cell: Option<Cell>, k: Obj<lean::Name>, v: Obj, l: Obj<Tree>, r: Obj<Tree>) -> Obj<Tree> {
    let size = Obj::small(1 + size(l.borrow()) + size(r.borrow()));
    match cell {
        None => Obj::<Tree>::inner(size, k, v, l, r),
        Some(mut out) => {
            out.set_size(size); out.set_k(k); out.set_v(v); out.set_l(l); out.set_r(r);
            out.into_obj()
        }
    }
}

/// `balanceL`/`balanceR`: delta is 3, ratio is 2; each call grows at most one child by one.
fn balance(cell: Option<Cell>, k: Obj<lean::Name>, v: Obj, l: Obj<Tree>, r: Obj<Tree>) -> Obj<Tree> {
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

fn insert_new(t: Obj<Tree>, key: Obj<lean::Name>, value: Obj) -> Obj<Tree> {
    if t.borrow().is_scalar() { return node(None, key, value, leaf(), leaf()); }
    let (cell, k, v, l, r) = split(t);
    match key.borrow().quick_cmp(k.borrow()) {
        Ordering::Less => balance(cell, k, v, insert_new(l, key, value), r),
        Ordering::Greater => balance(cell, k, v, l, insert_new(r, key, value)),
        Ordering::Equal => { drop((k, v)); node(cell, key, value, l, r) }
    }
}

/// Consume the tree, key and value with Lean's exclusive-node reuse.
fn insert(t: Obj<Tree>, key: Obj<lean::Name>, value: Obj, replace: bool) -> Obj<Tree> {
    if replace { insert_new(t, key, value) }
    else { insert_if_new(t, key, value).unwrap_or_else(|t| t) }
}

/// Delay mutation until a missing leaf is found: the new tree, or `t` back unchanged (and `key` and `value`
/// released) when it has the key. A shared node makes the path below it borrowed (`insert_if_new_shared`), even when
/// a descendant has a single reference; unchanged paths retain their original nodes on a duplicate.
fn insert_if_new(t: Obj<Tree>, key: Obj<lean::Name>, value: Obj) -> Result<Obj<Tree>, Obj<Tree>> {
    if t.borrow().is_scalar() { return Ok(node(None, key, value, leaf(), leaf())); }
    if !t.is_exclusive() {
        return match insert_if_new_shared(t.borrow(), key, value) {
            Some(n) => { drop(t); Ok(n) }
            None => Err(t),
        };
    }
    let TreeImplMut::Inner(mut c) = t.into_mut() else { unreachable!("a node") };
    let TreeImplView::Inner(n) = c.get().view() else { unreachable!("a node") };
    let order = key.borrow().quick_cmp(n.k());
    if order == Ordering::Equal { drop((key, value)); return Err(c.into_obj()); }
    let child = if order == Ordering::Less { c.take_l() } else { c.take_r() };
    match insert_if_new(child, key, value) {
        Ok(child) => {
            let (k, v) = (c.take_k(), c.take_v());
            let sibling = if order == Ordering::Less { c.take_r() } else { c.take_l() };
            Ok(if order == Ordering::Less { balance(Some(c), k, v, child, sibling) }
                else { balance(Some(c), k, v, sibling, child) })
        }
        Err(child) => {
            if order == Ordering::Less { c.set_l(child) } else { c.set_r(child) }
            Err(c.into_obj())
        }
    }
}

/// [`insert_if_new`] below a shared node, which it leaves as it is: the new nodes of the path, or `None`.
fn insert_if_new_shared(t: Ref<Tree>, key: Obj<lean::Name>, value: Obj) -> Option<Obj<Tree>> {
    let TreeImplView::Inner(n) = t.view() else { return Some(node(None, key, value, leaf(), leaf())) };
    let (k, v, l, r) = (n.k(), n.v(), n.l(), n.r());
    let order = key.borrow().quick_cmp(k);
    if order == Ordering::Equal { drop((key, value)); return None; }
    let child = insert_if_new_shared(if order == Ordering::Less { l } else { r }, key, value)?;
    let (k, v) = (k.to_owned(), v.to_owned());
    Some(if order == Ordering::Less { balance(None, k, v, child, r.to_owned()) }
        else { balance(None, k, v, l.to_owned(), child) })
}

lean_rt::prim! {
    fn map_insert[C: Core](_rt: H<C>, _a: Erased, t: Obj<Tree>, key: Obj<lean::Name>, value: Obj) -> Obj<Tree> {
        Ok(insert(t, key, value, true))
    }
}
lean_rt::prim! {
    fn set_insert[C: Core](_rt: H<C>, t: Obj<Tree>, key: Obj<lean::Name>) -> Obj<Tree> {
        Ok(insert(t, key, Obj::scalar(0), false))
    }
}
lean_rt::prim! {
    fn impl_insert[C: Core](_rt: H<C>, key: Obj<lean::Name>, value: Obj, t: Obj<Tree>) -> Obj<Tree> {
        Ok(insert(t, key, value, true))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Lean.NameMap.insert", map_insert::<C>());
    rt.over_typed("Lean.NameSet.insert", set_insert::<C>());
    rt.over_typed("Lean.FVarIdSet.insert", set_insert::<C>());
    rt.over_typed("Std.DTreeMap.Internal.Impl.insert._at_.Lean.instSingletonFVarIdFVarIdSet.spec_1._redArg", impl_insert::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::testing::lean;
    use lean_rt::typed::Fun;

    /// The same tree: equal names, the same values, the same shape and sizes.
    fn equal(a: Ref<Tree>, b: Ref<Tree>) -> bool {
        if a.same(b) { return true; }
        match (a.view(), b.view()) {
            (TreeImplView::Inner(x), TreeImplView::Inner(y)) => size(a) == size(b) && x.k().eq(y.k()) && x.v().same(y.v())
                && equal(x.l(), y.l()) && equal(x.r(), y.r()),
            _ => false,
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
            let map: Fun<(Erased, Obj<Tree>, Obj<lean::Name>, Obj), Obj<Tree>> = { let f = super::super::super::fun(rt, "Lean.NameMap.insert"); rt.typed_fn(f) };
            let sets: Vec<Fun<(Obj<Tree>, Obj<lean::Name>), Obj<Tree>>> = ["Lean.NameSet.insert", "Lean.FVarIdSet.insert"]
                .into_iter().map(|n| { let f = super::super::super::fun(rt, n); rt.typed_fn(f) }).collect();
            for order in 0..3 {
                let (mut expected, mut actual) = (leaf(), leaf());
                let mut retained = Vec::new();
                for i in 0..512 {
                    let j = match order { 0 => i, 1 => 511 - i, _ => (i * 113) % 257 };
                    let name = Obj::num(Obj::<lean::Name>::of_str("tree"), Obj::small(j));
                    let value = Obj::scalar(i);
                    let next = lean(rt, map, &[], (Erased, expected.clone(), name.clone(), value.clone())).unwrap();
                    if i % 19 == 0 { retained.push((expected.clone(), actual.clone())); }
                    let native = insert(actual, name, value, true);
                    assert!(equal(next.borrow(), native.borrow()), "order {order}, insertion {i}");
                    (expected, actual) = (next, native);
                }
                for (old, native) in retained { assert!(equal(old.borrow(), native.borrow())); }
            }
            for &f in &sets {
                let (mut expected, mut actual) = (leaf(), leaf());
                let mut retained = Vec::new();
                for i in 0..512 {
                    let name = Obj::<lean::Name>::of_str(&format!("set{}", (i * 113) % 257));
                    let next = lean(rt, f, &[], (expected.clone(), name.clone())).unwrap();
                    if i % 19 == 0 { retained.push((expected.clone(), actual.clone())); }
                    let before = actual.borrow().addr();
                    let native = insert(actual, name, Obj::scalar(0), false);
                    assert!(equal(next.borrow(), native.borrow()));
                    if i >= 257 { assert_eq!(native.borrow().addr(), before); }
                    (expected, actual) = (next, native);
                }
                for (old, native) in retained { assert!(equal(old.borrow(), native.borrow())); }
            }
            let core: Fun<(Obj<lean::Name>, Obj, Obj<Tree>), Obj<Tree>> = { let f = super::super::super::fun(rt, "Std.DTreeMap.Internal.Impl.insert._at_.Lean.instSingletonFVarIdFVarIdSet.spec_1._redArg"); rt.typed_fn(f) };
            let (mut expected, mut actual) = (leaf(), leaf());
            for i in 0..512 {
                let name = Obj::<lean::Name>::of_str(&format!("core{}", (i * 113) % 257));
                let next = lean(rt, core, &[], (name.clone(), Obj::scalar(0), expected)).unwrap();
                let native = rt.call_fn(core, (name, Obj::scalar(0), actual)).unwrap();
                assert!(equal(next.borrow(), native.borrow()));
                (expected, actual) = (next, native);
            }
        }).unwrap().join().unwrap();
    }
}
