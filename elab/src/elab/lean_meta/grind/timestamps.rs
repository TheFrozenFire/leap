//! Propagate the E-matching modification time after merging congruence classes.
use super::*;
use lean_rt::typed::Fun;
use lean_rt::view::{IoResult, StRef};

lean_rt::prim! {
    /// `updateMT (root)` in `GoalM`: the goal reference, the grind contexts and state references, `MetaM`'s.
    /// Parent lists stay immutable for the entire walk. A node receives the current time before
    /// descending to its parents, so cycles and shared ancestors need no separate visited set.
    fn update[C: Core](rt: H<C>, root: Ref<lean::Expr>, goal_ref: Ref<StRef<lean::GrindGoal>>, x2: Ref, x3: Ref, x4: Ref, x5: Ref, x6: Ref, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj<IoResult<Any>> {
        let missing = goal_ref.modify(rt, |goal| {
            let parent_map = goal.borrow().to_goal_state().parents().to_owned();
            let time = goal.borrow().to_goal_state().ematch().gmt().to_owned();
            let mut untouched = Some(goal);
            let mut writable: Option<(lean::GrindGoalMut, lean::GrindGoalStateMut)> = None;
            let mut list = nodes::entry(parent_map.borrow(), root);
            let mut pending = Vec::new();
            let mut missing = None;
            loop {
                let Some(current) = list else {
                    let Some(next) = pending.pop() else { break; };
                    list = Some(next);
                    continue;
                };
                let Some((parent, tail)) = current.uncons() else {
                    list = None;
                    continue;
                };
                list = Some(tail);
                let node = if let Some((_, state)) = &writable {
                    nodes::entry(state.get().enode_map(), parent)
                } else {
                    nodes::entry(untouched.as_ref().expect("a goal").borrow().to_goal_state().enode_map(), parent)
                };
                let Some(node) = node else {
                    missing = Some(parent.to_owned());
                    break;
                };
                if !node.mt().lt(time.borrow()) { continue; }
                let node = node.to_owned();
                if writable.is_none() {
                    let mut goal = untouched.take().expect("a goal").into_mut();
                    let state = goal.take_to_goal_state().into_mut();
                    writable = Some((goal, state));
                }
                let (_, state) = writable.as_mut().expect("a writable goal");
                let mut node = node.into_mut();
                node.set_mt(time.clone());
                let map = nodes::insert_entry(state.take_enode_map(), parent.to_owned(), node.into_obj());
                state.set_enode_map(map);
                if let Some(ancestors) = nodes::entry(parent_map.borrow(), parent) {
                    if tail.uncons().is_some() { pending.push(tail); }
                    list = Some(ancestors);
                }
            }
            let goal = match writable {
                Some((mut goal, state)) => {
                    goal.set_to_goal_state(state.into_obj());
                    goal.into_obj()
                }
                None => untouched.expect("an unchanged goal"),
            };
            (goal, missing)
        })?;
        if let Some(parent) = missing {
            // Keep the updates preceding this parent, then use Goal.getENode's MetaM diagnostic.
            let goal = goal_ref.get(rt).to_owned();
            let get_node = super::super::fun(rt, "Lean.Meta.Grind.Goal.getENode");
            let get_node: Fun<(Ref<lean::GrindGoal>, Obj<lean::Expr>, Ref, Ref, Ref, Ref, Erased), Obj<IoResult<lean::GrindENode>>> = rt.typed_fn(get_node);
            let result = rt.call_fn(get_node, (goal.borrow(), parent, ctx, sref, cctx, csref, _w))?;
            return Ok(result.rethrow());
        }
        Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.updateMT", update::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    const E_NODE_MAP: usize = 1;
    const PARENTS: usize = 3;
    const EMATCH: usize = 12;
    const NODE_TIME: usize = 9;

    // Use the missing expression as the exception payload to observe the order of a failed walk.
    fn lookup<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
        unsafe {
            let state = ctor_get(a[0] as O, 0);
            let key = a[1] as O;
            let entry = nodes::entry::<lean::GrindENode>(Ref::from_raw(ctor_get(state, E_NODE_MAP)).cast(), Ref::from_raw(key).cast());
            let payload = entry.map_or(key, Ref::raw);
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
                nodes::insert_entry(Obj::from_raw(map).cast(), Obj::from_raw(key).cast(), Obj::from_raw(value).cast()).into_raw()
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
                        let stamp = |goal| nodes::entry::<lean::GrindENode>(Ref::from_raw(ctor_get(ctor_get(goal, 0), E_NODE_MAP)).cast(), Ref::from_raw(key).cast()).map(|node| node.mt().raw());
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
