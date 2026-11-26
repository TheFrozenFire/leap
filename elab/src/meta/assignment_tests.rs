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
    assert_eq!(m.whnf(mv).unwrap(), p);
    let assigned = m.save();
    let (epoch, undo) = (m.assign_epoch, m.undo_epoch);
    m.set_assignment(id, q);
    assert!(m.assign_epoch > epoch && m.undo_epoch > undo);
    assert_eq!(m.instantiate_mvars(mv), q);
    assert_eq!(m.whnf(mv).unwrap(), q);
    m.restore(assigned);
    assert_eq!(m.assignment(id), Some(p));
    assert_eq!(m.instantiate_mvars(mv), p);
    assert_eq!(m.whnf(mv).unwrap(), p);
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
    assert_eq!(m.whnf(mv).unwrap(), q);
    let (epoch, undo) = (m.assign_epoch, m.undo_epoch);
    // The parent is already active: replaying the child does not restore any trail entries first.
    m.goto(&base, &child);
    assert!(m.assign_epoch > epoch && m.undo_epoch > undo);
    assert_eq!(m.instantiate_mvars(mv), r);
    assert_eq!(m.whnf(mv).unwrap(), r);
    m.restore(base);
    assert_eq!(m.assignment(id), Some(p));
    assert_eq!(m.instantiate_mvars(mv), p);
}

#[test]
fn applied_instantiation_tracks_assignments_and_restores_shared_prefixes() {
    let (mut m, id, mv, [f, p, q]) = setup();
    let prefix = m.st.app(f, mv);
    let applied = m.st.app(prefix, prefix);
    let base = m.save();
    for value in [p, q] {
        m.set_assignment(id, value);
        let prefix = m.st.app(f, value);
        let expected = m.st.app(prefix, prefix);
        assert_eq!(m.instantiate_mvars(applied), expected);
    }
    m.restore(base);
    assert_eq!(m.instantiate_mvars(applied), applied);
    let arg = m.st.app(mv, p);
    let prop = m.st.prop();
    let body = m.st.bvar(0);
    let identity = m.st.lam(Name::ANON, BI::Default, prop, body);
    m.set_assignment(id, identity);
    assert_eq!(m.instantiate_mvars(arg), p);
}

#[test]
fn later_assignments_restart_instantiation_at_the_original_application() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let a = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let zero = m.st.bvar(0);
    let identity = m.st.lam(Name::ANON, BI::Default, prop, zero);
    let arrow = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let argument = m.new_mvar(arrow, MKind::Natural);
    let function_type = m.st.pi(Name::ANON, BI::Default, arrow, arrow);
    let function = m.new_mvar(function_type, MKind::Natural);
    let E::MVar(function_id) = m.st.get(function) else { unreachable!() };
    let outer_identity = m.st.lam(Name::ANON, BI::Default, arrow, zero);
    m.assign(function_id, outer_identity);
    let original = m.st.apps(function, &[argument, a]);
    let first = m.st.app(argument, a);
    assert_eq!(m.instantiate_mvars(original), first);
    let E::MVar(argument_id) = m.st.get(argument) else { unreachable!() };
    m.assign(argument_id, identity);
    let expected = m.st.app(identity, a);
    assert_eq!(m.instantiate_mvars(original), expected);
    assert_eq!(m.instantiate_mvars(first), a);
}

#[test]
fn assignments_since_a_save_survive_undoing_below_it() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let prop = m.st.prop();
    let ids: Vec<u32> = (0..4).map(|_| {
        let e = m.new_mvar(prop, MKind::Natural);
        let E::MVar(i) = m.st.get(e) else { unreachable!() };
        i
    }).collect();
    m.assign(ids[0], prop);
    let early = m.save();
    m.assign(ids[1], prop);
    let saved = m.save();
    assert_eq!(m.assigned_since(&saved, usize::MAX), Some(vec![]));
    m.assign(ids[2], prop);
    assert_eq!(m.assigned_since(&saved, usize::MAX), Some(vec![ids[2]]));
    // Undoing below the save point: what is assigned now is still on the trail past the lowest point.
    m.restore(early);
    m.assign(ids[3], prop);
    let since = m.assigned_since(&saved, usize::MAX).unwrap();
    assert!(since.contains(&ids[3]) && !since.contains(&ids[2]));
    assert_eq!(m.assigned_since(&saved, 0), None);
}

#[test]
fn inferred_pi_sort_tracks_assignments_in_the_domain_declaration() {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Info::default());
    let u = m.new_lmvar();
    let LNode::MVar(id) = m.st.lv.get(u) else { unreachable!() };
    let sort = m.st.sort(u);
    let alpha = m.push_local_raw(Name::ANON, sort, None, BI::Default);
    let prop = m.st.prop();
    let pi = m.st.pi(Name::ANON, BI::Default, alpha, prop);
    let saved = m.save();
    let one = m.st.lv.one();
    let two = m.st.lv.succ(one);
    m.lassign_set(id, two);
    // `inferForallType` normalizes the level without substituting level assignments.
    let level = m.get_level(pi).unwrap();
    assert!(m.st.lv.has_mvar(level));
    assert_eq!(m.normalize_level(level), two);
    m.restore(saved);
    m.lassign_set(id, one);
    let level = m.get_level(pi).unwrap();
    assert_eq!(m.normalize_level(level), one);
    // A function whose declared type is assigned differently on each branch.
    let ty = m.st.sort(one);
    let t = m.new_mvar(ty, MKind::Natural);
    let E::MVar(t_id) = m.st.get(t) else { unreachable!() };
    let f = m.push_local_raw(Name::ANON, t, None, BI::Default);
    let app = m.st.app(f, prop);
    let saved = m.save();
    let to_prop = m.st.pi(Name::ANON, BI::Default, ty, prop);
    m.assign(t_id, to_prop);
    assert_eq!(m.infer(app).unwrap(), prop);
    m.restore(saved);
    let to_type = m.st.pi(Name::ANON, BI::Default, ty, ty);
    m.assign(t_id, to_type);
    assert_eq!(m.infer(app).unwrap(), ty);
}

#[test]
fn named_hole_reuses_tactic_metavariable_and_restores_shadowed_names() {
    let (mut m, _, _, [p, q, _]) = setup();
    let prop = m.st.prop();
    let name = m.st.names.of("x");
    let empty = m.save();
    let x = m.new_mvar_in(prop, m.lctx, MKind::Natural, name);
    let E::MVar(id) = m.st.get(x) else { unreachable!() };
    m.assign(id, p);
    assert_eq!(m.synthetic_hole(name, None).unwrap(), x);
    let original = m.save();
    let y = m.new_mvar_in(prop, m.lctx, MKind::Natural, name);
    let E::MVar(yid) = m.st.get(y) else { unreachable!() };
    m.assign(yid, q);
    let later = m.snapshot(&original);
    m.restore(original.clone());
    assert_eq!(m.find_user_mvar(name), Some(id));
    m.goto(&original, &later);
    assert_eq!(m.find_user_mvar(name), Some(yid));
    m.restore(empty);
    assert_eq!(m.find_user_mvar(name), None);
}

#[test]
fn named_hole_in_a_smaller_context_reuses_only_well_formed_assignments() {
    let (mut m, _, _, [outer, _, _]) = setup();
    let prop = m.st.prop();
    let parent = m.lctx;
    let inner = m.push_local_raw(Name::ANON, prop, None, BI::Default);
    let child = m.lctx;
    let name = m.n("h");
    let hole = m.synthetic_hole(name, Some(prop)).unwrap();
    let E::MVar(id) = m.st.get(hole) else { unreachable!() };
    let open = m.save();
    m.assign(id, outer);
    m.lctx = parent;
    assert_eq!(m.synthetic_hole(name, None).unwrap(), outer);
    m.restore(open.clone());
    m.assign(id, inner);
    assert!(m.synthetic_hole(name, None).is_err());
    m.restore(open);
    let replacement = m.synthetic_hole(name, Some(prop)).unwrap();
    assert_ne!(hole, replacement);
    assert_eq!(m.assignment(id), Some(replacement));
    m.lctx = child;
    assert_eq!(m.synthetic_hole(name, None).unwrap(), replacement);
}

#[test]
fn named_hole_lookup_follows_case_tags_across_backtracking() {
    let (mut m, first, _, _) = setup();
    let tag = m.n("branch");
    let prop = m.st.prop();
    m.set_mvar_user_name(first, tag);
    let second = m.new_mvar_in(prop, m.lctx, MKind::SyntheticOpaque, tag);
    let E::MVar(second) = m.st.get(second) else { unreachable!() };
    let saved = m.save();
    m.set_mvar_user_name(first, tag);
    assert_eq!(m.find_user_mvar(tag), Some(first));
    m.set_mvar_user_name(first, Name::ANON);
    let closed = m.snapshot(&saved);
    assert_eq!(m.find_user_mvar(tag), None);
    m.restore(saved.clone());
    assert_eq!(m.mdecl(first).user_name, tag);
    assert_eq!(m.find_user_mvar(tag), Some(second));
    m.goto(&saved, &closed);
    assert_eq!(m.mdecl(first).user_name, Name::ANON);
    assert_eq!(m.find_user_mvar(tag), None);
}

#[test]
fn occurs_check_follows_delayed_chains_and_visits_assigned_arguments() {
    let (mut m, needle, argument, [p, _, _]) = setup();
    let prop = m.st.prop();
    let arrow = m.st.pi(Name::ANON, BI::Default, prop, prop);
    let function = m.new_mvar(arrow, MKind::Natural);
    let E::MVar(fid) = m.st.get(function) else { unreachable!() };
    let constant = m.st.lam(Name::ANON, BI::Default, prop, p);
    m.assign(fid, constant);
    let application = m.st.app(function, argument);
    assert_eq!(m.instantiate_mvars(application), p);
    assert!(m.occurs_mvar(needle, application));

    let [first, second, third] = std::array::from_fn(|_| {
        let e = m.new_mvar(prop, MKind::SyntheticOpaque);
        let E::MVar(id) = m.st.get(e) else { unreachable!() };
        id
    });
    let root = m.st.mvar(first);
    m.assign_delayed(first, vec![], second);
    m.assign_delayed(second, vec![], third);
    let saved = m.save();
    m.assign(third, application);
    assert!(m.occurs_mvar(needle, root));
    m.restore(saved);
    assert!(!m.occurs_mvar(needle, root));
    assert!(m.occurs_mvar(third, root));
}

#[test]
fn captured_universe_binding_replays_before_and_after_assignment() {
    let (mut m, ..) = setup();
    let u = m.new_lmvar();
    let LNode::MVar(id) = m.st.lv.get(u) else { unreachable!() };
    let sort = m.st.sort(u);
    let one = m.st.lv.one();
    let ty = m.st.sort(one);
    m.lassign_set(id, one);
    let assigned = m.save();
    m.set_level_assignment(id, None);
    let open = m.snapshot(&assigned);
    assert_eq!(m.instantiate_mvars(sort), sort);
    m.goto(&assigned, &open);
    m.lassign_set(id, Level(0));
    let zero = m.snapshot(&assigned);
    m.goto(&assigned, &open);
    assert_eq!(m.instantiate_mvars(sort), sort);
    m.goto(&assigned, &zero);
    let prop = m.st.prop();
    assert_eq!(m.instantiate_mvars(sort), prop);
    m.restore(assigned);
    assert_eq!(m.instantiate_mvars(sort), ty);
}

/// A held point comes back after the trail left it, however often and from whichever branch: from an earlier state, a
/// later one on another branch, and its own descendant; a dropped one is not kept.
#[test]
fn held_points_return_after_the_trail_leaves_them() {
    let (mut m, id, mv, [p, q, r]) = setup();
    let prop = m.st.prop();
    let other = m.new_mvar(prop, MKind::Natural);
    let E::MVar(other) = m.st.get(other) else { unreachable!() };
    let start = m.point();
    m.assign(id, p);
    let first = m.point();
    m.assign(other, q);
    let second = m.point();
    let dropped = m.point();
    drop(dropped);
    // Back to the start: the later points become branches.
    assert!(!m.goto_point(&start));
    assert_eq!((m.assignment(id), m.assignment(other)), (None, None));
    assert_eq!(m.points.len(), 1);
    m.set_assignment(id, r);
    let third = m.point();
    assert!(m.goto_point(&second));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), Some(q)));
    assert_eq!(m.instantiate_mvars(mv), p);
    // The branch the trail left for `second` comes back too.
    assert!(m.goto_point(&third));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(r), None));
    assert!(m.goto_point(&first));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), None));
    // A state the trail holds again restores by a save point.
    let again = m.point();
    m.assign(other, r);
    assert!(!m.goto_point(&again));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), None));
    assert!(m.goto_point(&second));
    assert_eq!((m.assignment(id), m.assignment(other)), (Some(p), Some(q)));
    let origin = m.origin();
    m.restore(origin);
    assert!(m.goto_point(&third));
    assert_eq!(m.assignment(id), Some(r));
}

/// A restore undoes the metavariables made since its save point; returning to a held point does not.
#[test]
fn restores_undo_the_metavariables_made_since() {
    let (mut m, _, _, _) = setup();
    let prop = m.st.prop();
    let new_id = |m: &mut Meta| { let e = m.new_mvar(prop, MKind::Natural); let E::MVar(i) = m.st.get(e) else { unreachable!() }; i };
    let kept = new_id(&mut m);
    let saved = m.save();
    let point = m.point();
    let a = new_id(&mut m);
    let b = new_id(&mut m);
    m.restore(saved);
    assert!(!m.undone.0.contains(kept) && m.undone.0.contains(a) && m.undone.0.contains(b));
    let c = new_id(&mut m);
    m.goto_point(&point);
    assert!(!m.undone.0.contains(c));
    let saved = m.save();
    let d = new_id(&mut m);
    m.restore(saved);
    assert!(m.undone.0.contains(d) && !m.undone.0.contains(c) && m.undone.0.contains(a));
}

/// A state grew since a saved one when it only made metavariables and assigned some anew; undoing, assigning one of
/// the saved state's again or renaming one is not growing, nor is a restore that undid one of its metavariables
/// without going below its trail.
#[test]
fn growth_since_a_saved_state_is_new_metavariables_and_assignments() {
    let (mut m, _, _, _) = setup();
    let prop = m.st.prop();
    let new_id = |m: &mut Meta| { let e = m.new_mvar(prop, MKind::Natural); let E::MVar(i) = m.st.get(e) else { unreachable!() }; i };
    let before = m.save();
    let made = new_id(&mut m);
    let s = m.save();
    let undone = m.undone_below(&s);
    assert!(m.grew_since(&s, &undone));
    let a = new_id(&mut m);
    m.assign(made, prop);
    m.assign(a, prop);
    assert!(m.grew_since(&s, &undone));
    let fresh = m.st.names.of("fresh");
    m.set_mvar_user_name(a, fresh);
    assert!(m.grew_since(&s, &undone));
    let t = m.save();
    let renamed = m.st.names.of("renamed");
    m.set_mvar_user_name(made, renamed);
    assert!(!m.grew_since(&s, &undone));
    m.restore(t.clone());
    let other = m.st.sort(crate::level::Level(0));
    m.reassign_pub(made, other);
    assert!(!m.grew_since(&s, &undone));
    m.restore(t);
    assert!(m.grew_since(&s, &undone));
    m.restore(s.clone());
    assert!(m.grew_since(&s, &undone));
    // Back to before `made`, with no assignment between: the trail stays, the metavariable goes.
    m.restore(before);
    assert!(!m.grew_since(&s, &undone));
}

/// Going to a branch's snapshot (an overloaded alternative chosen after the restores that tried the others) brings
/// back its metavariables, as Lean's restored context has them: those it made are no longer undone, while those a
/// restore inside it undid and those of a later branch stay undone.
#[test]
fn goto_a_snapshot_brings_back_its_metavariables() {
    let (mut m, _, _, _) = setup();
    let prop = m.st.prop();
    let new_id = |m: &mut Meta| { let e = m.new_mvar(prop, MKind::Natural); let E::MVar(i) = m.st.get(e) else { unreachable!() }; i };
    let base = m.save();
    let first = new_id(&mut m);
    m.restore(base.clone());
    let kept = new_id(&mut m);
    let inner = m.save();
    let dropped = new_id(&mut m);
    m.restore(inner);
    let assigned = new_id(&mut m);
    m.assign(assigned, prop);
    let snap = m.snapshot(&base);
    m.restore(base.clone());
    let later = new_id(&mut m);
    m.restore(base.clone());
    assert!([first, kept, dropped, assigned, later].iter().all(|&i| m.undone.0.contains(i)));
    m.goto(&base, &snap);
    assert!(!m.undone.0.contains(kept) && !m.undone.0.contains(assigned) && m.is_assigned(assigned));
    assert!(m.undone.0.contains(first) && m.undone.0.contains(dropped) && m.undone.0.contains(later));
}

/// Setting the undone IDs of a span keeps the ranges outside it and joins those that touch it.
#[test]
fn undone_span_replaces_only_its_ids() {
    let mut u = Undone::default();
    u.undo(2, 4);
    u.undo(6, 12);
    u.undo(14, 16);
    u.set_span(&UndoneSpan { lo: 3, hi: 10, undone: vec![(5, 7)] });
    assert_eq!(u.0, vec![(2, 3), (5, 7), (10, 12), (14, 16)]);
    u.set_span(&UndoneSpan { lo: 3, hi: 5, undone: vec![(3, 5)] });
    assert_eq!(u.0, vec![(2, 7), (10, 12), (14, 16)]);
    assert_eq!(u.span(4, 11).undone, vec![(4, 7), (10, 11)]);
}
