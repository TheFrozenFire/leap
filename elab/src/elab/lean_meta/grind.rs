//! Lean core's E-matching argument dispatch, retaining its assignment and equality operations.
use super::{MetaHost, owned, terms};
use crate::core::Core;
use lean_rt::{interp::{R, Rt}, obj::*, typed::{Erased, Fun}, view::{IoResult, List, Opt, StRef}, views::{self as lean, ExprView}};

type H<C> = MetaHost<C>;

mod congruence;
mod maps;
mod ematch;
pub(super) use ematch::Functions as EMatchFunctions;
mod simprocs;
pub(super) use simprocs::Functions as SimprocFunctions;
pub(super) use simprocs::Simprocs;
mod nodes;
mod timestamps;

struct ExprKeys;

impl<T> super::phm::Keys<T> for ExprKeys {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref<T>) -> Result<u64, Self::Error> { Ok((key.addr() >> 3) as u64) }
    fn equal(&mut self, key: Ref<T>, other: Ref<T>) -> Result<bool, Self::Error> { Ok(key.same(other)) }
}

/// Lean's `ParentSet.insert`: retain its list order and its expression equality.
fn parent_insert<C: Core>(rt: &mut Rt<H<C>>, parents: Ref<List<lean::Expr>>, parent: Ref<lean::Expr>) -> R<Obj<List<lean::Expr>>> {
    for existing in parents.iter() {
        if terms::eq(rt, parent, existing, false)? { return Ok(parents.to_owned()); }
    }
    Ok(Obj::<List<lean::Expr>>::cons(parent.to_owned(), parents.to_owned()))
}

lean_rt::prim! {
    /// `GoalM`'s reduced argument form: parent, child, goal reference, world.
    fn register_parent[C: Core](rt: H<C>, parent: Obj<lean::Expr>, child: Obj<lean::Expr>, goal_ref: Ref<StRef<lean::GrindGoal>>, _w: Erased) -> Obj<IoResult<Any>> {
        let goal = goal_ref.get(rt).to_owned();
        let root_fn: Fun<(Ref<lean::GrindGoal>, Ref<lean::Expr>), Obj<Opt<lean::Expr>>> = rt.typed_fn(rt.host.fns.grind_root);
        let found = rt.call_fn(root_fn, (goal.borrow(), child.borrow()))?;
        let root = found.borrow().get().unwrap_or(child.borrow()).to_owned();
        let map = goal.borrow().to_goal_state().parents();
        let hash = (root.borrow().addr() >> 3) as u64;
        let old = super::phm::phm_find(map, hash, |other| Ok::<_, std::convert::Infallible>(root.borrow().same(other)))
            .unwrap().map(|(_, value)| value.to_owned()).unwrap_or_else(|| Obj::<List<lean::Expr>>::list_of(std::iter::empty()));
        let parents = parent_insert(rt, old.borrow(), parent.borrow())?;
        drop(old);
        drop(found);
        drop(goal);
        goal_ref.modify(rt, |goal| {
            let mut goal = goal.into_mut();
            let mut state = goal.take_to_goal_state().into_mut();
            let map = super::phm::phm_insert(&mut ExprKeys, state.take_parents(), hash, 1, root, parents).unwrap();
            state.set_parents(map);
            goal.set_to_goal_state(state.into_obj());
            (goal.into_obj(), ())
        })?;
        Ok(Obj::<IoResult<Any>>::ok(Obj::scalar(0)))
    }
}

/// The grind annotations tested by its expression traversals are exact application spines; metadata
/// is not transparent to `Expr.isAppOfArity`.
fn annotation_of<C: Core, const KIND: u8>(rt: &mut Rt<H<C>>, mut head: Ref<lean::Expr>) -> R<bool> {
    let (name, arity): (&[u8], _) = match KIND {
        0 => (b"simpMatchDiscrsOnly", 2),
        1 => (b"PreMatchCond", 1),
        2 => (b"MatchCond", 1),
        _ => unreachable!(),
    };
    for _ in 0..arity {
        let ExprView::App(app) = head.view(rt)? else { return Ok(false); };
        head = app.fn_(rt)?;
    }
    let ExprView::Const(constant) = head.view(rt)? else { return Ok(false); };
    Ok(congruence::named(constant.decl_name(rt)?, &[name, b"Grind", b"Lean"]))
}

lean_rt::prim! {
    fn annotation[C: Core, const KIND: u8](rt: H<C>, e: Ref<lean::Expr>) -> bool {
        annotation_of::<C, KIND>(rt, e)
    }
}

lean_rt::prim! {
    fn annotation_boxed[C: Core, const KIND: u8](rt: H<C>, e: Obj<lean::Expr>) -> Obj {
        Ok(Obj::scalar(usize::from(annotation_of::<C, KIND>(rt, e.borrow())?)))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    congruence::register(rt);
    maps::register(rt);
    nodes::register(rt);
    timestamps::register(rt);
    rt.over_typed("Lean.Meta.Grind.isSimpMatchDiscrsOnly", annotation::<C, 0>());
    rt.over_typed("Lean.Meta.Grind.isSimpMatchDiscrsOnly._boxed", annotation_boxed::<C, 0>());
    rt.over_typed("Lean.Meta.Grind.isPreMatchCond", annotation::<C, 1>());
    rt.over_typed("Lean.Meta.Grind.isPreMatchCond._boxed", annotation_boxed::<C, 1>());
    rt.over_typed("Lean.Meta.Grind.isMatchCond", annotation::<C, 2>());
    rt.over_typed("Lean.Meta.Grind.isMatchCond._boxed", annotation_boxed::<C, 2>());
    simprocs::register(rt);
    ematch::register(rt);
    rt.over_typed("Lean.Meta.Grind.registerParent._redArg", register_parent::<C>());
}

#[cfg(test)]
mod tests;
