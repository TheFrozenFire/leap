//! G4 of ideas/heartbeats.md: each family of native work counts units that grow with the size of an input on which
//! Lean code would allocate nothing, and a hit, a miss and an early exit count what the family's primitive inspects.

use super::*;
use crate::env::{Const, Env, Hints, Kind, Store};
use crate::expr::BI;
use crate::units::{Path, by_path};

/// A meta context whose environment declares `Nat : Type`.
fn meta() -> Meta {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
    let one = m.st.lv.one();
    let ty = m.st.sort(one);
    m.env.push(Const { name: m.k.nat, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
    m
}

/// The units `path` counted since `before` (a [`by_path`] reading).
fn since(before: [u64; crate::units::PATHS.len()], path: Path) -> u64 {
    by_path()[path as usize] - before[path as usize]
}

/// `f c (f c (… (f c x)))`, `n` applications deep, around `x`, with `f : Nat → Nat → Nat` declared.
fn spine(m: &mut Meta, n: u32, x: Expr) -> Expr {
    let f = m.n("f");
    if m.env.get(&m.st, f).is_none() {
        let nat = m.st.cnst(m.k.nat, &[]);
        let nat_nat = m.st.pi(Name::ANON, BI::Default, nat, nat);
        let ty = m.st.pi(Name::ANON, BI::Default, nat, nat_nat);
        m.env.push(Const { name: f, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
    }
    let f = m.st.cnst(f, &[]);
    let c = m.st.nat_lit(7);
    (0..n).fold(x, |e, _| m.st.apps(f, &[c, e]))
}

#[test]
fn store_counts_a_lookup_and_one_more_for_a_new_node() {
    let mut m = meta();
    let f = m.st.nat_lit(1);
    let a = m.st.nat_lit(2);
    let before = by_path();
    let e = m.st.app(f, a);
    assert_eq!(since(before, Path::Store), 2, "a miss: the lookup and the node made");
    let before = by_path();
    assert_eq!(m.st.app(f, a), e);
    assert_eq!(since(before, Path::Store), 1, "a hit: the lookup");
}

#[test]
fn store_units_grow_with_the_nodes_made() {
    let mut m = meta();
    let x = m.st.nat_lit(0);
    let count = |m: &mut Meta, n: u32| {
        let before = by_path();
        spine(m, n, x);
        since(before, Path::Store)
    };
    let small = count(&mut m, 100);
    let mut m = meta();
    let large = count(&mut m, 200);
    assert!(small >= 200 && large >= 2 * small - 20, "{small} {large}");
}

#[test]
fn traversal_units_grow_with_the_nodes_visited_and_exit_early_without_loose_variables() {
    let mut m = meta();
    let v = m.st.nat_lit(5);
    for n in [50, 100] {
        let bvar = m.st.bvar(0);
        let open = spine(&mut m, n, bvar);
        let before = by_path();
        m.st.instantiate1(open, v);
        // Every node above the variable is probed; the variable is substituted without a probe.
        assert!(since(before, Path::Traverse) >= n as u64 - 1, "{n}: {}", since(before, Path::Traverse));
    }
    let closed = spine(&mut m, 100, v);
    let before = by_path();
    assert_eq!(m.st.instantiate1(closed, v), closed);
    assert_eq!(since(before, Path::Traverse), 0, "no loose variable: no visit");
}

#[test]
fn traversal_visits_a_shared_subterm_once_and_counts_the_hit() {
    let mut m = meta();
    let v = m.st.nat_lit(5);
    let bvar = m.st.bvar(0);
    let open = spine(&mut m, 100, bvar);
    let before = by_path();
    m.st.instantiate_rev(open, &[v, v]);
    let once = since(before, Path::Traverse);
    let f = m.n("g");
    let g = m.st.cnst(f, &[]);
    let twice = m.st.apps(g, &[open, open]);
    let before = by_path();
    m.st.instantiate_rev(twice, &[v, v]);
    let shared = since(before, Path::Traverse);
    assert!(shared > once && shared <= once + 3, "{once} {shared}");
}

/// A traversal counts the same units whatever traversals ran before it and however its terms are numbered
/// (ideas/heartbeats.md, rule 6).
#[test]
fn traversal_units_do_not_depend_on_earlier_traversals() {
    let count = |m: &mut Meta, open: Expr, v: Expr| {
        let before = by_path();
        m.st.instantiate1(open, v);
        since(before, Path::Traverse)
    };
    let mut m = meta();
    let v = m.st.nat_lit(5);
    let bvar = m.st.bvar(0);
    let open = spine(&mut m, 3000, bvar);
    let fresh = count(&mut m, open, v);
    let mut m = meta();
    let w = m.st.nat_lit(6);
    let bvar = m.st.bvar(0);
    let g = m.n("g");
    let g = m.st.cnst(g, &[]);
    // Other terms first, so that the spine's terms are numbered differently, and a large traversal that grows the
    // pooled cache.
    let other = (0..4000).fold(bvar, |e, i| { let c = m.st.nat_lit(1000 + i); m.st.apps(g, &[c, e]) });
    m.st.instantiate1(other, w);
    let v = m.st.nat_lit(5);
    let open = spine(&mut m, 3000, bvar);
    assert_eq!(count(&mut m, open, v), fresh);
}

/// `d0 := 0` and `d(i+1) := d(i)`, reducible.
fn definition_chain(m: &mut Meta, n: u32) -> Expr {
    let nat = m.st.cnst(m.k.nat, &[]);
    let mut value = m.st.nat_lit(0);
    for i in 0..=n {
        let name = m.n(&format!("d{i}"));
        m.env.push(Const {
            name, ty: nat, lparams: vec![], unsafe_: false,
            kind: Kind::Def { value, hints: Hints::Abbrev, all: crate::env::Block::Alone, partial: false },
        });
        value = m.st.cnst(name, &[]);
    }
    value
}

#[test]
fn whnf_units_grow_with_the_unfoldings_and_a_cache_hit_counts_its_probe() {
    for n in [20, 40] {
        let mut m = meta();
        let top = definition_chain(&mut m, n);
        let before = by_path();
        let r = m.whnf(top).unwrap();
        assert_eq!(r, m.st.nat_lit(0));
        assert!(since(before, Path::Whnf) >= n as u64, "{n}: {}", since(before, Path::Whnf));
        let before = by_path();
        assert_eq!(m.whnf(top).unwrap(), r);
        assert_eq!(since(before, Path::Whnf), 1, "a hit: the cache probe");
    }
    let mut m = meta();
    let literal = m.st.nat_lit(3);
    let before = by_path();
    m.whnf(literal).unwrap();
    assert_eq!(since(before, Path::Whnf), 0, "a literal is in whnf without a step");
}

/// `fun (x1 : Nat) … (xn : Nat) => x1`, its binders named after `prefix`.
fn lambdas(m: &mut Meta, n: u32, prefix: &str) -> Expr {
    let nat = m.st.cnst(m.k.nat, &[]);
    let mut e = m.st.bvar(n - 1);
    for i in 0..n {
        let x = m.n(&format!("{prefix}{i}"));
        e = m.st.lam(x, BI::Default, nat, e);
    }
    e
}

#[test]
fn unification_units_grow_with_the_pairs_and_identical_terms_exit_early() {
    for n in [20, 40] {
        let mut m = meta();
        // Equal only once `d1` unfolds to `0`, at the bottom of the spine: a pair at each level on the way down.
        let unfolds = definition_chain(&mut m, 1);
        let a = spine(&mut m, n, unfolds);
        let zero = m.st.nat_lit(0);
        let b = spine(&mut m, n, zero);
        let before = by_path();
        assert!(m.is_def_eq(a, b).unwrap());
        assert!(since(before, Path::Defeq) >= n as u64, "{n}: {}", since(before, Path::Defeq));
        let before = by_path();
        assert!(m.is_def_eq(a, a).unwrap());
        assert_eq!(since(before, Path::Defeq), 0, "the same term: no pair");
    }
}

#[test]
fn inference_units_grow_with_the_binders_visited() {
    for n in [20, 40] {
        let mut m = meta();
        let e = lambdas(&mut m, n, "x");
        let before = by_path();
        m.infer(e).unwrap();
        assert!(since(before, Path::Infer) >= n as u64, "{n}: {}", since(before, Path::Infer));
    }
}

#[test]
fn discrimination_tree_keys_count_the_nodes_an_insertion_reads() {
    for n in [20, 40] {
        let mut m = meta();
        let x = m.st.nat_lit(1);
        let e = spine(&mut m, n, x);
        let before = by_path();
        m.dt_path(e).unwrap();
        assert!(since(before, Path::Discr) >= n as u64, "{n}: {}", since(before, Path::Discr));
    }
}

/// A match counts one unit whatever else the trie holds: a lane process's tries hold other modules' entries
/// (ideas/heartbeats.md, rule 6).
#[test]
fn a_discrimination_tree_match_counts_the_same_whatever_else_the_trie_holds() {
    let mut m = meta();
    let x = m.st.nat_lit(1);
    let e = spine(&mut m, 30, x);
    let mut alone = super::discr::Trie::new();
    let path = m.dt_path(e).unwrap();
    alone.insert(&path, 0);
    alone.prepare_reads();
    let mut crowded = super::discr::Trie::new();
    crowded.insert(&path, 0);
    // Entries sharing the query's spine down to different leaves, which a match probes on its way.
    for (i, k) in [2, 3, 4, 5].into_iter().enumerate() {
        let y = m.st.nat_lit(k);
        let other = spine(&mut m, 30, y);
        let other_path = m.dt_path(other).unwrap();
        crowded.insert(&other_path, 1 + i as u32);
    }
    crowded.prepare_reads();
    let count = |m: &mut Meta, trie: &super::discr::Trie| {
        let before = by_path();
        assert_eq!(m.dt_get_match(trie, e).unwrap(), vec![0]);
        crate::units::PATHS.iter().map(|&p| since(before, p)).collect::<Vec<_>>()
    };
    let a = count(&mut m, &alone);
    let b = count(&mut m, &crowded);
    assert_eq!(a, b);
    assert_eq!(a.iter().sum::<u64>(), 1, "{a:?}");
}

/// Classes `C0 … Cn : Prop` and local instances `h0 : C0` and `h(k) : [C(k-1)] → C(k)`: the query `Cn` resolves
/// through all of them.
fn instance_chain(m: &mut Meta, n: u32) -> Expr {
    let prop = m.st.prop();
    let mut previous = None;
    for k in 0..=n {
        let class = m.n(&format!("C{k}"));
        m.env.push(Const { name: class, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false });
        m.info.classes.insert(class, crate::info::ClassInfo::default());
        let class_expr = m.st.cnst(class, &[]);
        let ty = match previous {
            None => class_expr,
            Some(p) => m.st.pi(Name::ANON, BI::Inst, p, class_expr),
        };
        let h = m.n(&format!("h{k}"));
        m.push_local(h, ty, None, BI::Inst, false);
        previous = Some(class_expr);
    }
    previous.unwrap()
}

#[test]
fn typeclass_units_grow_with_the_instances_the_search_resolves_through() {
    for n in [10, 20] {
        let mut m = meta();
        let goal = instance_chain(&mut m, n);
        let before = by_path();
        assert!(m.synth_instance(goal).unwrap().is_some());
        assert!(since(before, Path::Synth) >= n as u64, "{n}: {}", since(before, Path::Synth));
    }
}

/// A declaration's first use of a term persisted before it (by an earlier declaration, module or process) counts as
/// making the term, once, as it would have made it had it not been persisted (ideas/heartbeats.md, rule 6).
#[test]
fn a_declaration_counts_its_first_use_of_an_earlier_persisted_term_once() {
    let mut m = meta();
    let one = m.st.nat_lit(1);
    let two = m.st.nat_lit(2);
    let app = m.st.app(one, two);
    let persisted = m.st.persist(app).unwrap();
    let (f, a) = match m.st.get(persisted) {
        crate::expr::E::App(f, a) => (f, a),
        _ => unreachable!(),
    };
    for _ in 0..2 {
        // The next declaration.
        m.st.ex.rewind();
        let before = by_path();
        assert_eq!(m.st.app(f, a), persisted);
        assert_eq!(since(before, Path::Store), 2, "a lookup and the make");
        let before = by_path();
        assert_eq!(m.st.app(f, a), persisted);
        assert_eq!(since(before, Path::Store), 1, "a lookup");
    }
}

/// A term the declaration made and persisted was counted when made: a later use is not a first use.
#[test]
fn a_declaration_does_not_count_its_own_persisted_terms_again() {
    let mut m = meta();
    m.st.ex.rewind();
    let one = m.st.nat_lit(1);
    let two = m.st.nat_lit(2);
    let app = m.st.app(one, two);
    let persisted = m.st.persist(app).unwrap();
    let (f, a) = match m.st.get(persisted) {
        crate::expr::E::App(f, a) => (f, a),
        _ => unreachable!(),
    };
    let before = by_path();
    assert_eq!(m.st.app(f, a), persisted);
    assert_eq!(since(before, Path::Store), 1, "a lookup: the declaration made it");
}

/// A closed node made in the persistent segment counts as made once in its declaration, and a later declaration's use
/// of it counts as making it again, as in a process where an earlier declaration had not made it.
#[test]
fn a_closed_node_counts_once_per_declaration_that_uses_it() {
    let mut m = meta();
    m.st.ex.persist_closed();
    let one = m.st.nat_lit(1);
    let two = m.st.nat_lit(2);
    let before = by_path();
    let app = m.st.app(one, two);
    assert!(m.st.ex.is_persisted(app));
    assert_eq!(since(before, Path::Store), 2, "a lookup and the make");
    let before = by_path();
    assert_eq!(m.st.app(one, two), app);
    assert_eq!(since(before, Path::Store), 1, "a later use in the declaration is a lookup");
    // The next declaration.
    m.st.ex.rewind();
    let before = by_path();
    assert_eq!(m.st.app(one, two), app);
    assert_eq!(since(before, Path::Store), 2, "its first use counts as making it");
    let before = by_path();
    assert_eq!(m.st.app(one, two), app);
    assert_eq!(since(before, Path::Store), 1, "once");
}

/// A term decoded from an imported constant during the declaration is not the declaration's: its first use counts as
/// making it, as where the constant was decoded before (ideas/heartbeats.md, rule 6).
#[test]
fn a_term_decoded_during_the_declaration_counts_at_its_first_use() {
    let mut m = meta();
    let one = m.st.nat_lit(1);
    let two = m.st.nat_lit(2);
    let one = m.st.persist(one).unwrap();
    let two = m.st.persist(two).unwrap();
    m.st.ex.rewind();
    let node = crate::expr::Node::of(crate::expr::E::App(one, two));
    let decoded = m.st.ex.intern_persisted_shared(&m.st.lv, node).unwrap();
    let before = by_path();
    assert_eq!(m.st.app(one, two), decoded);
    assert_eq!(since(before, Path::Store), 2, "the first use counts as making it");
    let before = by_path();
    assert_eq!(m.st.app(one, two), decoded);
    assert_eq!(since(before, Path::Store), 1, "once");
}

/// Returning to a saved state counts a unit per assignment it undoes.
#[test]
fn state_units_grow_with_the_assignments_a_restore_undoes() {
    for n in [20u64, 40] {
        let mut m = meta();
        let nat = m.st.cnst(m.k.nat, &[]);
        let saved = m.save();
        let zero = m.st.nat_lit(0);
        for _ in 0..n {
            let x = m.new_mvar(nat, MKind::Natural);
            let E::MVar(i) = m.st.get(x) else { unreachable!() };
            m.assign(i, zero);
        }
        let before = by_path();
        m.restore(saved);
        assert!(since(before, Path::State) >= n, "{n}: {}", since(before, Path::State));
    }
}

/// R1 of ideas/heartbeats.md, measured in isolation: each path's instructions per unit on its G4 case, at two sizes to
/// show it does not grow with the case. A case's instructions less the other paths' units at their costs (measured by
/// the cases before it) are its path's own; its cost is its own instructions per unit of its path. Prints a row per case
/// and a `cost` row per path, at the larger size. Run with `--ignored --nocapture` on the fixed VM.
#[test]
#[ignore]
fn r1_instructions_per_unit_by_path() {
    // The cases recurse as deep as their terms.
    std::thread::Builder::new().stack_size(1 << 30).spawn(r1_cases).unwrap().join().unwrap();
}

fn r1_cases() {
    // The cases' terms are deeper than the default recursion limit.
    fn deep() -> Meta {
        let mut m = meta();
        m.opts.max_rec_depth = u32::MAX;
        m
    }
    type Case = Box<dyn FnOnce()>;
    fn row(cost: &[Option<f64>], path: Path, n: u32, setup: &mut dyn FnMut(u32) -> Case) -> f64 {
        let run = setup(n);
        let (i0, u0) = (crate::instr::count(), by_path());
        run();
        let instructions = crate::instr::count() - i0;
        let mut own = instructions as f64;
        for &p in crate::units::PATHS.iter().filter(|&&p| p != path) {
            let units = since(u0, p);
            if units > 0 {
                own -= units as f64 * cost[p as usize].unwrap_or_else(|| panic!("{}: {} is measured later", path.name(), p.name()));
            }
        }
        let units = since(u0, path);
        let per_unit = own / units as f64;
        println!("r1 {:8} {n:7} instructions {instructions:12} units {units:9} own per unit {per_unit:9.1}", path.name());
        per_unit
    }
    let mut cost = [None::<f64>; crate::units::PATHS.len()];
    let mut measure = |path: Path, sizes: [u32; 2], setup: &mut dyn FnMut(u32) -> Case| {
        row(&cost, path, sizes[0], setup);
        cost[path as usize] = Some(row(&cost, path, sizes[1], setup));
    };
    // Store: making new nodes, then looking up the same nodes again.
    measure(Path::Store, [20_000, 200_000], &mut |n| {
        let mut m = deep();
        let x = m.st.nat_lit(0);
        Box::new(move || {
            spine(&mut m, n, x);
            spine(&mut m, n, x);
        })
    });
    // Traverse: instantiating a deep open term.
    measure(Path::Traverse, [5_000, 50_000], &mut |n| {
        let mut m = deep();
        let (v, bvar) = (m.st.nat_lit(5), m.st.bvar(0));
        let open = spine(&mut m, n, bvar);
        Box::new(move || {
            m.st.instantiate1(open, v);
        })
    });
    // Eqv: two equal deep spines that are distinct terms, as their binder names differ at the bottom.
    measure(Path::Eqv, [5_000, 50_000], &mut |n| {
        let mut m = deep();
        let nat = m.st.cnst(m.k.nat, &[]);
        let (x, y) = (m.n("x"), m.n("y"));
        let body = m.st.bvar(0);
        let (a, b) = (m.st.lam(x, BI::Default, nat, body), m.st.lam(y, BI::Default, nat, body));
        let (a, b) = (spine(&mut m, n, a), spine(&mut m, n, b));
        Box::new(move || assert!(super::defeq::eqv(&m.st, a, b)))
    });
    // Whnf: a chain of reducible definitions.
    measure(Path::Whnf, [2_000, 20_000], &mut |n| {
        let mut m = deep();
        let top = definition_chain(&mut m, n);
        Box::new(move || {
            m.whnf(top).unwrap();
        })
    });
    // Infer: a deep lambda telescope.
    measure(Path::Infer, [500, 5_000], &mut |n| {
        let mut m = deep();
        let e = lambdas(&mut m, n, "x");
        Box::new(move || {
            m.infer(e).unwrap();
        })
    });
    // Defeq: two spines whose every level differs in an argument equal once a definition unfolds, so that a level's
    // structural comparison stops at once.
    measure(Path::Defeq, [1_000, 10_000], &mut |n| {
        let mut m = deep();
        let unfolds = definition_chain(&mut m, 1);
        let zero = m.st.nat_lit(0);
        spine(&mut m, 0, zero);
        let f = m.n("f");
        let f = m.st.cnst(f, &[]);
        let (a, b) = (0..n).fold((zero, zero), |(a, b), _| (m.st.apps(f, &[unfolds, a]), m.st.apps(f, &[zero, b])));
        Box::new(move || assert!(m.is_def_eq(a, b).unwrap()))
    });
    // Discr: the key of a deep term, as an insertion computes it.
    measure(Path::Discr, [500, 5_000], &mut |n| {
        let mut m = deep();
        let x = m.st.nat_lit(1);
        let e = spine(&mut m, n, x);
        Box::new(move || {
            m.dt_path(e).unwrap();
        })
    });
    // State: undoing assignments.
    measure(Path::State, [10_000, 100_000], &mut |n| {
        let mut m = deep();
        let nat = m.st.cnst(m.k.nat, &[]);
        let saved = m.save();
        let zero = m.st.nat_lit(0);
        for _ in 0..n {
            let x = m.new_mvar(nat, MKind::Natural);
            let E::MVar(i) = m.st.get(x) else { unreachable!() };
            m.assign(i, zero);
        }
        Box::new(move || m.restore(saved))
    });
    // Order: the term order between two spines that differ at the bottom, which takes steps exponential in their depth.
    measure(Path::Order, [6, 9], &mut |n| {
        let mut m = deep();
        m.opts.max_heartbeats = 0;
        let (one, two) = (m.st.nat_lit(1), m.st.nat_lit(2));
        let (a, b) = (spine(&mut m, n, one), spine(&mut m, n, two));
        let mut el = crate::elab::Elab::new(m);
        Box::new(move || {
            el.ac_lt(a, b).unwrap();
        })
    });
    // Synth: a chain of local instances.
    measure(Path::Synth, [20, 100], &mut |n| {
        let mut m = deep();
        let goal = instance_chain(&mut m, n);
        Box::new(move || assert!(m.synth_instance(goal).unwrap().is_some()))
    });
    for p in crate::units::PATHS {
        if let Some(c) = cost[p as usize] {
            println!("r1 cost {:8} {c:9.1}", p.name());
        }
    }
}

/// The declaration's and the public view share one synthesis state: through the exported view and back, the declaration's
/// view takes up that state again, not the placeholder it kept while the public view held it.
#[test]
fn a_view_shared_synthesis_state_comes_back_through_the_exported_view() {
    let mut m = meta();
    m.xcands.hits = 7;
    m.switch_view(View::Public);
    m.switch_view(View::Exported);
    assert_eq!(m.xcands.hits, 0, "the exported view has its own");
    m.switch_view(View::Declaration);
    assert_eq!(m.xcands.hits, 7);
    m.switch_view(View::Exported);
    m.switch_view(View::Public);
    assert_eq!(m.xcands.hits, 7);
}
