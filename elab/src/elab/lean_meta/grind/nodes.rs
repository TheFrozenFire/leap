//! The E-graph index is shared with Lean's internalizer, congruence closure and E-matcher.
//! Keys are the addresses of hash-consed expressions. Saved goals retain their own map roots.
use super::*;
use super::super::phm;
use lean_rt::view::{IoResult, Opt};
use lean_rt::views::{Expr, GrindENode, GrindGoal, PhmNode};

pub(super) type NodeMap = PhmNode<Expr, GrindENode>;

fn key_hash(expr: Ref<Expr>) -> u64 {
    (expr.addr() >> 3) as u64
}

pub(super) fn entry<'a, V>(map: Ref<'a, PhmNode<Expr, V>>, expr: Ref<Expr>) -> Option<Ref<'a, V>> {
    phm::phm_find(map, key_hash(expr), |key| Ok::<_, std::convert::Infallible>(key.same(expr)))
        .unwrap().map(|(_, value)| value)
}

fn root<'a>(map: Ref<'a, NodeMap>, expr: Ref<Expr>) -> Option<Ref<'a, Expr>> {
    entry(map, expr).map(|node| node.root())
}

lean_rt::prim! {
    fn find[C: Core](rt: H<C>, map: Ref<NodeMap>, expr: Ref<Expr>) -> Obj<Opt<GrindENode>> {
        Ok(match entry(map, expr) { Some(node) => Obj::some(node.to_owned()), None => Obj::none() })
    }
}

lean_rt::prim! {
    fn contains[C: Core](rt: H<C>, map: Ref<NodeMap>, expr: Ref<Expr>) -> bool {
        Ok(entry(map, expr).is_some())
    }
}

lean_rt::prim! {
    fn insert[C: Core](rt: H<C>, map: Obj<NodeMap>, key: Obj<Expr>, value: Obj<GrindENode>) -> Obj<NodeMap> {
        Ok(insert_entry(map, key, value))
    }
}

/// Insert an owned key and value into an owned E-graph map.
pub(super) fn insert_entry(map: Obj<NodeMap>, key: Obj<Expr>, value: Obj<GrindENode>) -> Obj<NodeMap> {
    phm::phm_insert(&mut ExprKeys, map, key_hash(key.borrow()), 1, key, value).unwrap()
}

pub(super) fn root_hash(map: Ref<NodeMap>, expr: Ref<Expr>) -> u64 {
    key_hash(root(map, expr).unwrap_or(expr))
}

pub(super) fn equal_roots(map: Ref<NodeMap>, lhs: Ref<Expr>, rhs: Ref<Expr>) -> bool {
    lhs.same(rhs) || root(map, lhs).is_some_and(|l| root(map, rhs).is_some_and(|r| l.same(r)))
}

lean_rt::prim! {
    fn hash_root[C: Core](rt: H<C>, map: Ref<NodeMap>, expr: Ref<Expr>) -> u64 {
        Ok(root_hash(map, expr))
    }
}

lean_rt::prim! {
    fn same_root[C: Core](rt: H<C>, map: Ref<NodeMap>, lhs: Ref<Expr>, rhs: Ref<Expr>) -> bool {
        Ok(equal_roots(map, lhs, rhs))
    }
}

lean_rt::prim! {
    /// `Goal.getENode (goal) (e)` in `MetaM`.
    fn get_node[C: Core](rt: H<C>, goal: Ref<GrindGoal>, e: Obj<Expr>, ctx: Ref, sref: Ref, cctx: Ref, csref: Ref, _w: Erased) -> Obj<IoResult<GrindENode>> {
        let map = goal.to_goal_state().enode_map();
        let Some(node) = entry(map, e.borrow()) else {
            // throwNonInternalizedExpr builds the diagnostic in MetaM.
            return rt.fallback_fn((goal, e, ctx, sref, cctx, csref, _w));
        };
        Ok(Obj::<IoResult<GrindENode>>::ok(node.to_owned()))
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
mod tests;
