//! Propagate the E-matching modification time after merging congruence classes.
use super::*;

const E_NODE_MAP: usize = 1;
const PARENTS: usize = 3;
const EMATCH: usize = 12;
const NODE_TIME: usize = 9;

lean_rt::prim! {
    /// `updateMT (root)` in `GoalM`: the goal reference, the grind contexts and state references, `MetaM`'s.
    /// Parent lists stay immutable for the entire walk. A node receives the current time before
    /// descending to its parents, so cycles and shared ancestors need no separate visited set.
    fn update[C: Core](rt: H<C>, root: Ref, goal_ref: Ref, x2: Ref, x3: Ref, x4: Ref, x5: Ref, x6: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj {
        unsafe {
            let goal_ref = goal_ref.raw();
            let mut state = ctor_get(*cell_val(goal_ref), 0);
            let parent_map = ctor_get(state, PARENTS);
            let time = ctor_get(ctor_get(state, EMATCH), 1);
            let parents = |expr| nodes::entry(parent_map, expr).unwrap_or(bx(0));
            let mut list = parents(root.raw());
            let mut pending = Vec::new();
            let mut writable = false;
            loop {
                if is_scalar(list) {
                    let Some(next) = pending.pop() else { break; };
                    list = next;
                    continue;
                }
                let parent = ctor_get(list, 0);
                list = ctor_get(list, 1);
                let Some(node) = nodes::entry(ctor_get(state, E_NODE_MAP), parent) else {
                    // Keep the updates preceding this parent, then use Goal.getENode's MetaM diagnostic.
                    let get_node = super::super::fun(rt, "Lean.Meta.Grind.Goal.getENode");
                    let meta = [ctx, sref, cctx, csref].map(|x| x.raw() as u64);
                    return rt.call_borrowing(get_node, &[*cell_val(goal_ref) as u64, parent as u64, meta[0], meta[1], meta[2], meta[3], bx(0) as u64])
                        .map(|o| Obj::from_raw(o as O));
                };
                if !unsafe { Ref::from_raw(ctor_get(node, NODE_TIME)).cast::<lean_rt::view::Nat>() }.lt(unsafe { Ref::from_raw(time).cast() }) { continue; }
                if !writable {
                    let goal = unique(*cell_val(goal_ref));
                    *cell_val(goal_ref) = goal;
                    state = unique(ctor_get(goal, 0));
                    ctor_set(goal, 0, state);
                    writable = true;
                }
                let node = copy_ctor(node);
                inc(time);
                dec(ctor_get(node, NODE_TIME));
                ctor_set(node, NODE_TIME, time);
                inc(parent);
                let map = nodes::insert_entry(ctor_get(state, E_NODE_MAP), parent, node)?;
                ctor_set(state, E_NODE_MAP, map);
                let ancestors = parents(parent);
                if !is_scalar(ancestors) {
                    if !is_scalar(list) { pending.push(list); }
                    list = ancestors;
                }
            }
            Ok(Obj::from_raw(lean_rt::prims::sys::io_ok(bx(0))))
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.updateMT", update::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    // Use the missing expression as the exception payload to observe the order of a failed walk.
    fn lookup<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
        unsafe {
            let state = ctor_get(a[0] as O, 0);
            let key = a[1] as O;
            let entry = nodes::entry(ctor_get(state, E_NODE_MAP), key);
            let payload = entry.unwrap_or(key);
            let result = alloc_ctor(u8::from(entry.is_none()), 1, 0);
            inc(payload);
            ctor_set(result, 0, payload);
            Ok(result as u64)
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn modification_times_match_ir_on_shared_cyclic_parent_lists() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| unsafe {
            type Native = crate::meta::Meta;
            use super::super::super as boundary;
            boundary::set_imports(&["Lean".into()]);
            let mut layer = boundary::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let visit = boundary::fun(rt, "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.updateMT");
            rt.fns[visit as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[visit as usize].host = false;

            let get = boundary::fun(rt, "Lean.Meta.Grind.Goal.getENode");
            rt.fns[get as usize].kind = lean_rt::interp::Kind::Prim(lookup, Own::Borrow);
            let init_goal = boundary::fun(rt, "Lean.Meta.Grind.instInhabitedGoal");
            let init_node = boundary::fun(rt, "Lean.Meta.Grind.instInhabitedENode");
            let prototype = rt.call(init_node, &[]).unwrap() as O;
            let insert = |map, key: O, value| {
                inc(key);
                nodes::insert_entry(map, key, value).unwrap()
            };
            let keys: Vec<_> = (0..30).map(|i| {
                let var = alloc_ctor(1, 1, 8);
                ctor_set(var, 0, lean_rt::images::mk_name(&format!("Timestamps.x{i}")));
                var
            }).collect();
            for (time, incomplete) in [(bx(0), false), (bx(3), false), (lean_rt::prims::num::mk_nat_u64(u64::MAX), false), (bx(3), true)] {
                let original = unique(rt.call(init_goal, &[]).unwrap() as O);
                let state = unique(ctor_get(original, 0));
                ctor_set(original, 0, state);
                let mut nodes = ctor_get(state, E_NODE_MAP);
                let mut parents = ctor_get(state, PARENTS);
                for (i, &key) in keys.iter().enumerate() {
                    let node = copy_ctor(prototype);
                    for field in 0..4 {
                        dec(ctor_get(node, field));
                        inc(key);
                        ctor_set(node, field, key);
                    }
                    dec(ctor_get(node, NODE_TIME));
                    ctor_set(node, NODE_TIME, bx(i % 5));
                    if incomplete && matches!(i, 2 | 7) { dec(node); }
                    else { nodes = insert(nodes, key, node); }
                    let mut list = bx(0);
                    for j in [i + 1, i + 3, i + 1, 2 * i] {
                        let cons = alloc_ctor(1, 2, 0);
                        let parent = keys[j % keys.len()];
                        inc(parent);
                        ctor_set(cons, 0, parent);
                        ctor_set(cons, 1, list);
                        list = cons;
                    }
                    parents = insert(parents, key, list);
                }
                ctor_set(state, E_NODE_MAP, nodes);
                ctor_set(state, PARENTS, parents);
                let ematch = unique(ctor_get(state, EMATCH));
                ctor_set(state, EMATCH, ematch);
                dec(ctor_get(ematch, 1));
                ctor_set(ematch, 1, time);
                inc(original);
                inc(original);
                let [actual, expected] = std::array::from_fn(|_| alloc_cell(REF, original, bx(0)));
                let mut failures = 0;
                for &root in &keys {
                    let mut args = [bx(0) as u64; 12];
                    args[0] = root as u64;
                    args[1] = expected as u64;
                    args[11] = 0;
                    let reference = rt.call_borrowing(visit, &args).unwrap() as O;
                    args[1] = actual as u64;
                    let result = (update::<Native>().imp)(rt, &args).unwrap() as O;
                    assert_eq!(tag(result), tag(reference));
                    assert_eq!(ctor_get(result, 0), ctor_get(reference, 0));
                    failures += usize::from(tag(result) != 0);
                    dec(reference);
                    dec(result);
                    for (i, &key) in keys.iter().enumerate() {
                        let stamp = |goal| nodes::entry(ctor_get(ctor_get(goal, 0), E_NODE_MAP), key).map(|node| ctor_get(node, NODE_TIME));
                        assert_eq!(stamp(*cell_val(actual)), stamp(*cell_val(expected)));
                        assert_eq!(stamp(original), (!(incomplete && matches!(i, 2 | 7))).then(|| bx(i % 5)));
                    }
                }
                assert_eq!(failures > 0, incomplete);
                dec(actual);
                dec(expected);
                dec(original);
            }
            dec(prototype);
            for key in keys { dec(key); }
        }).unwrap().join().unwrap();
    }
}
