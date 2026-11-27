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
                let node = node.copy_ctor();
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
mod tests;
