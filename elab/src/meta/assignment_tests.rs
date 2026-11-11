use super::*;

fn setup() -> (Meta, u32, Expr, [Expr; 3]) {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let values = std::array::from_fn(|_| m.push_local_raw(Name::ANON, prop, None, BI::Default));
    let mv = m.new_mvar(prop, MKind::Natural);
    let E::MVar(id) = m.st.get(mv) else { unreachable!() };
    (m, id, mv, values)
}

#[test]
fn overwrite_restores_prior_assignment_and_invalidates_cached_instantiation() {
    let (mut m, id, mv, [p, q, _]) = setup();
    let empty = m.save();
    m.set_assignment(id, p);
    assert_eq!(m.instantiate_mvars(mv), p);
    assert_eq!(m.whnf(mv), p);
    let assigned = m.save();
    let (epoch, undo) = (m.assign_epoch, m.undo_epoch);
    m.set_assignment(id, q);
    assert!(m.assign_epoch > epoch && m.undo_epoch > undo);
    assert_eq!(m.instantiate_mvars(mv), q);
    assert_eq!(m.whnf(mv), q);
    m.restore(assigned);
    assert_eq!(m.assignment(id), Some(p));
    assert_eq!(m.instantiate_mvars(mv), p);
    assert_eq!(m.whnf(mv), p);
    m.restore(empty);
    assert_eq!(m.assignment(id), None);
}

#[test]
fn overwrite_snapshot_replay_invalidates_parent_caches() {
    let (mut m, id, mv, [p, q, r]) = setup();
    m.set_assignment(id, p);
    let base = m.save();
    m.set_assignment(id, q);
    let parent = m.snapshot(&base);
    m.goto(&base, &parent);
    m.set_assignment(id, r);
    let child = m.snapshot(&base);
    m.goto(&base, &parent);
    assert_eq!(m.instantiate_mvars(mv), q);
    assert_eq!(m.whnf(mv), q);
    let (epoch, undo) = (m.assign_epoch, m.undo_epoch);
    // The parent is already active: replaying the child does not restore any trail entries first.
    m.goto(&base, &child);
    assert!(m.assign_epoch > epoch && m.undo_epoch > undo);
    assert_eq!(m.instantiate_mvars(mv), r);
    assert_eq!(m.whnf(mv), r);
    m.restore(base);
    assert_eq!(m.assignment(id), Some(p));
    assert_eq!(m.instantiate_mvars(mv), p);
}
