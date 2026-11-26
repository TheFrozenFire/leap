//! The E-graph index is shared with Lean's internalizer, congruence closure and E-matcher.
//! Keys are the addresses of hash-consed expressions. Saved goals retain their own map roots.
use super::*;
use super::super::phm;

fn key_hash(expr: O) -> u64 {
    (expr as usize >> 3) as u64
}

pub(super) fn entry(map: O, expr: O) -> Option<O> {
    unsafe {
        phm::phm_find::<Any, Any, _>(unsafe { Ref::from_raw(map).cast() }, key_hash(expr), |key| Ok::<_, std::convert::Infallible>(key.raw() == expr))
            .unwrap().map(|(_, value)| value.raw())
    }
}

fn root(map: O, expr: O) -> Option<O> {
    entry(map, expr).map(|node| unsafe { ctor_get(node, 2) })
}

fn lean_option(value: Option<O>) -> O {
    let Some(value) = value else { return bx(0); };
    unsafe {
        let some = alloc_ctor(1, 1, 0);
        inc(value);
        ctor_set(some, 0, value);
        some
    }
}

lean_rt::prim! {
    fn find[C: Core](rt: H<C>, map: Ref, expr: Ref) -> Obj {
        Ok(unsafe { Obj::from_raw(lean_option(entry(map.raw(), expr.raw()))) })
    }
}

lean_rt::prim! {
    fn contains[C: Core](rt: H<C>, map: Ref, expr: Ref) -> bool {
        Ok(entry(map.raw(), expr.raw()).is_some())
    }
}

lean_rt::prim! {
    fn insert[C: Core](rt: H<C>, map: Obj, key: Obj, value: Obj) -> Obj {
        insert_entry(map.into_raw(), key.into_raw(), value.into_raw()).map(|map| unsafe { Obj::from_raw(map) })
    }
}

/// Insert an owned key and value into an owned E-graph map.
pub(super) fn insert_entry(map: O, key: O, value: O) -> R<O> {
    unsafe { phm::phm_insert::<Any, Any, _>(&mut ExprKeys, Obj::from_raw(map).cast(), key_hash(key), 1, Obj::from_raw(key), Obj::from_raw(value)).map(Obj::into_raw) }
}

pub(super) fn root_hash(map: O, expr: O) -> u64 {
    key_hash(root(map, expr).unwrap_or(expr))
}

pub(super) fn equal_roots(map: O, lhs: O, rhs: O) -> bool {
    lhs == rhs || root(map, lhs).is_some_and(|l| root(map, rhs) == Some(l))
}

lean_rt::prim! {
    fn hash_root[C: Core](rt: H<C>, map: Ref, expr: Ref) -> u64 {
        Ok(root_hash(map.raw(), expr.raw()))
    }
}

lean_rt::prim! {
    fn same_root[C: Core](rt: H<C>, map: Ref, lhs: Ref, rhs: Ref) -> bool {
        Ok(equal_roots(map.raw(), lhs.raw(), rhs.raw()))
    }
}

lean_rt::prim! {
    /// `Goal.getENode (goal) (e)` in `MetaM`.
    fn get_node[C: Core](rt: H<C>, goal: Ref, e: Obj, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        unsafe {
            let state = ctor_get(goal.raw(), 0);
            let Some(node) = entry(ctor_get(state, 1), e.borrow().raw()) else {
                // throwNonInternalizedExpr builds the diagnostic in MetaM.
                let a = [goal, e.borrow(), ctx, sref, cctx, csref].map(|x| x.raw() as u64);
                return rt.fallback(&[a[0], a[1], a[2], a[3], a[4], a[5], bx(0) as u64]).map(|o| Obj::from_raw(o as O));
            };
            inc(node);
            Ok(Obj::from_raw(lean_rt::prims::sys::io_ok(node)))
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Lean.PersistentHashMap.find?._at_._private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hashRoot.spec_0._redArg", find::<C>());
    rt.over_typed("Lean.PersistentHashMap.contains._at_.Lean.Meta.Grind.alreadyInternalized.spec_0._redArg", contains::<C>());
    rt.over_typed("Lean.PersistentHashMap.insert._at_.Lean.Meta.Grind.registerParent.spec_0._redArg", insert::<C>());
    rt.over_typed("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hashRoot", hash_root::<C>());
    rt.over_typed("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hasSameRoot", same_root::<C>());
    rt.over_typed("Lean.Meta.Grind.Goal.getENode", get_node::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn node_index_matches_ir_across_shared_goals() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| unsafe {
            type Native = crate::meta::Meta;
            use super::super::super as boundary;
            boundary::set_imports(&["Lean".into()]);
            let mut layer = boundary::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let reference = [
                "Lean.PersistentHashMap.insert._at_.Lean.Meta.Grind.registerParent.spec_0._redArg",
                "Lean.PersistentHashMap.find?._at_._private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hashRoot.spec_0._redArg",
                "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hashRoot",
                "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hasSameRoot",
            ].map(|name| boundary::fun(rt, name));
            for f in reference {
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
            }
            let empty = alloc_ctor(0, 1, 0);
            ctor_set(empty, 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
            let mut maps = [empty, empty];
            inc(empty);
            // Each separately allocated variable has pointer identity even for repeated names.
            let exprs: Vec<_> = (0..64).map(|i| {
                let var = alloc_ctor(1, 1, 8);
                ctor_set(var, 0, lean_rt::images::mk_name(&format!("x{}", i % 5)));
                var
            }).collect();
            let mut versions = Vec::new();
            for i in 0..128 {
                let key = exprs[i % 62];
                let rep = exprs[(i / 3) % 11];
                let node = alloc_ctor(0, 3, 0);
                for (j, e) in [key, key, rep].into_iter().enumerate() {
                    inc(e);
                    ctor_set(node, j, e);
                }
                inc(key);
                inc(node);
                maps[0] = rt.call(reference[0], &[maps[0] as u64, key as u64, node as u64]).unwrap() as O;
                inc(key);
                maps[1] = (insert::<Native>().imp)(rt, &[maps[1] as u64, key as u64, node as u64]).unwrap() as O;
                if i % 9 == 0 {
                    for map in maps { inc(map); }
                    versions.push(maps);
                }
            }
            versions.push(maps);
            for [expected, actual] in versions {
                for (i, &e) in exprs.iter().enumerate() {
                    let lookup = rt.call_borrowing(reference[1], &[expected as u64, e as u64]).unwrap() as O;
                    let value = if is_scalar(lookup) { None } else { Some(ctor_get(lookup, 0)) };
                    assert_eq!(entry(actual, e), value);
                    dec(lookup);
                    let hash = rt.call_borrowing(reference[2], &[expected as u64, e as u64]).unwrap();
                    assert_eq!((hash_root::<Native>().imp)(rt, &[actual as u64, e as u64]).unwrap(), hash);
                    for &other in &[e, exprs[(i + 1) % exprs.len()], exprs[63]] {
                        let same = rt.call_borrowing(reference[3], &[expected as u64, e as u64, other as u64]).unwrap();
                        assert_eq!((same_root::<Native>().imp)(rt, &[actual as u64, e as u64, other as u64]).unwrap(), same);
                    }
                }
                dec(expected);
                dec(actual);
            }
            for e in exprs { dec(e); }
        }).unwrap().join().unwrap();
    }
}
