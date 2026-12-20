//! One bench per input class of `whnf`, `is_def_eq`, and `intern_slow`.
//!
//! Each bench repeats one shape. A miss that would be a cache hit on the next call builds a fresh
//! `Meta` outside the timer. Heartbeat budgets are off so a long sample cannot abort; the reduction
//! itself is unchanged, at default transparency.
//!
//! `intern_slow` is not mixed with `intern_app_fast`. An application hit spills the exact application
//! table into the local hash index, then drops the front, so the timed intern misses the fast path
//! and finds the node. Inserts use a distinct node each time. Persisted benches call `set_checkpoint`
//! first. Local benches never do.

use std::time::{Duration, Instant};

use criterion::{Bencher, Criterion, Throughput, black_box};

use crate::env::{Block, Const, Env, Hints, Kind, Store};
use crate::expr::{BI, Expr};
use crate::meta::{MKind, Meta};
use crate::name::Name;
use crate::units::{self, Path};

const BATCH: u64 = 128;
const BINDERS: u32 = 8;
const SHORT_UNFOLD: u32 = 2;
const LONG_UNFOLD: u32 = 32;

fn meta() -> Meta {
    let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
    m.opts.max_heartbeats = 0;
    m.opts.synth_max_heartbeats = 0;
    let one = m.st.lv.one();
    let ty = m.st.sort(one);
    m.env.push(Const {
        name: m.k.nat,
        lparams: vec![],
        ty,
        kind: Kind::Axiom,
        unsafe_: false,
    });
    m
}

fn since(before: [u64; units::PATHS.len()], path: Path) -> u64 {
    units::by_path()[path as usize] - before[path as usize]
}

/// `d0 := 0` and `d(i+1) := d(i)`, every one an abbrev. The result is `d(n)`.
fn definition_chain(m: &mut Meta, n: u32) -> Expr {
    let nat = m.st.cnst(m.k.nat, &[]);
    let mut value = m.st.nat_lit(0);
    for i in 0..=n {
        let name = m.n(&format!("d{i}"));
        m.env.push(Const {
            name,
            ty: nat,
            lparams: vec![],
            unsafe_: false,
            kind: Kind::Def {
                value,
                hints: Hints::Abbrev,
                all: Block::Alone,
                partial: false,
            },
        });
        value = m.st.cnst(name, &[]);
    }
    value
}

/// `fun (p0 : Nat) … (p(n-1) : Nat) => p0`.
fn lambdas(m: &mut Meta, n: u32, prefix: &str) -> Expr {
    let nat = m.st.cnst(m.k.nat, &[]);
    let mut e = m.st.bvar(n - 1);
    for i in 0..n {
        let x = m.n(&format!("{prefix}{i}"));
        e = m.st.lam(x, BI::Default, nat, e);
    }
    e
}

/// `f : Nat → Nat`, an axiom, applied to `arg`. `f` does not unfold, so the application is WHNF.
fn neutral(m: &mut Meta, arg: Expr) -> Expr {
    let f = m.n("f");
    if m.env.get(&m.st, f).is_none() {
        let nat = m.st.cnst(m.k.nat, &[]);
        let ty = m.st.pi(Name::ANON, BI::Default, nat, nat);
        m.env.push(Const {
            name: f,
            lparams: vec![],
            ty,
            kind: Kind::Axiom,
            unsafe_: false,
        });
    }
    let f = m.st.cnst(f, &[]);
    m.st.app(f, arg)
}

fn time_fresh<T, R>(b: &mut Bencher, mut setup: impl FnMut() -> T, mut go: impl FnMut(T) -> R) {
    b.iter_custom(|mut iters| {
        let mut total = Duration::ZERO;
        while iters > 0 {
            let n = iters.min(8);
            let mut inputs = Vec::with_capacity(n as usize);
            for _ in 0..n {
                inputs.push(setup());
            }
            let start = Instant::now();
            let mut kept = Vec::with_capacity(n as usize);
            for input in inputs {
                kept.push(go(input));
            }
            total += start.elapsed();
            drop(kept);
            iters -= n;
        }
        total
    });
}

struct Terms {
    st: Store,
    head: Expr,
    args: Vec<Expr>,
}

fn time_terms(
    b: &mut Bencher,
    mut setup: impl FnMut() -> Terms,
    mut go: impl FnMut(&mut Store, Expr, &[Expr]),
) {
    b.iter_custom(|iters| {
        let mut total = Duration::ZERO;
        for _ in 0..iters {
            let mut input = setup();
            let start = Instant::now();
            go(&mut input.st, input.head, &input.args);
            total += start.elapsed();
        }
        total
    });
}

fn check_whnf() {
    let mut m = meta();
    let literal = m.st.nat_lit(3);
    let before = units::by_path();
    assert_eq!(m.whnf(literal).unwrap(), literal);
    assert_eq!(since(before, Path::Whnf), 0, "a literal is already WHNF");

    let mut m = meta();
    let top = definition_chain(&mut m, LONG_UNFOLD);
    assert_eq!(m.whnf(top).unwrap(), m.st.nat_lit(0));
    let before = units::by_path();
    assert_eq!(m.whnf(top).unwrap(), m.st.nat_lit(0));
    assert_eq!(
        since(before, Path::Whnf),
        1,
        "the second whnf is the cache probe"
    );

    for n in [SHORT_UNFOLD, LONG_UNFOLD] {
        let mut m = meta();
        let top = definition_chain(&mut m, n);
        let before = units::by_path();
        assert_eq!(m.whnf(top).unwrap(), m.st.nat_lit(0));
        assert!(
            since(before, Path::Whnf) >= n as u64,
            "unfold {n} took {}",
            since(before, Path::Whnf)
        );
    }
}

fn whnf(c: &mut Criterion) {
    check_whnf();
    let mut g = c.benchmark_group("whnf");

    g.bench_function("already_whnf", |b| {
        let mut m = meta();
        let e = m.st.nat_lit(3);
        b.iter(|| black_box(m.whnf(black_box(e)).unwrap()));
    });

    g.bench_function("cache_hit", |b| {
        let mut m = meta();
        let top = definition_chain(&mut m, LONG_UNFOLD);
        m.whnf(top).unwrap();
        b.iter(|| black_box(m.whnf(black_box(top)).unwrap()));
    });

    g.bench_function("short_unfold", |b| {
        time_fresh(
            b,
            || {
                let mut m = meta();
                let top = definition_chain(&mut m, SHORT_UNFOLD);
                (m, top)
            },
            |(mut m, top)| {
                let r = black_box(m.whnf(black_box(top)).unwrap());
                (m, r)
            },
        );
    });

    g.bench_function("long_unfold", |b| {
        time_fresh(
            b,
            || {
                let mut m = meta();
                let top = definition_chain(&mut m, LONG_UNFOLD);
                (m, top)
            },
            |(mut m, top)| {
                let r = black_box(m.whnf(black_box(top)).unwrap());
                (m, r)
            },
        );
    });

    g.finish();
}

fn check_defeq() {
    let mut m = meta();
    let one = m.st.nat_lit(1);
    let e = neutral(&mut m, one);
    let before = units::by_path();
    assert!(m.is_def_eq(e, e).unwrap());
    assert_eq!(
        since(before, Path::Defeq),
        0,
        "pointer-equal terms return before a pair"
    );

    let mut m = meta();
    let folded = definition_chain(&mut m, 0);
    let zero = m.st.nat_lit(0);
    let left = neutral(&mut m, folded);
    let right = neutral(&mut m, zero);
    assert_ne!(left, right);
    let before = units::by_path();
    assert!(m.is_def_eq(left, right).unwrap());
    let first = since(before, Path::Defeq);
    assert!(
        !m.caches.defeq_closed.is_empty(),
        "the closed pair was not cached"
    );
    let before = units::by_path();
    assert!(m.is_def_eq(left, right).unwrap());
    let second = since(before, Path::Defeq);
    assert!(
        second < first,
        "closed cache hit did not get cheaper: first {first}, second {second}"
    );

    let mut m = meta();
    let a = lambdas(&mut m, BINDERS, "x");
    let b = lambdas(&mut m, BINDERS, "y");
    assert_ne!(a, b);
    let before = units::by_path();
    assert!(m.is_def_eq(a, b).unwrap());
    assert!(since(before, Path::Eqv) > 0, "the lambda pair did not walk");
    let once = since(before, Path::Eqv);
    let before = units::by_path();
    assert!(m.is_def_eq(a, b).unwrap());
    assert_eq!(
        since(before, Path::Eqv),
        once,
        "a lambda pair returns in quick, so the second call is not a cache hit"
    );

    let (mut m, lhs, rhs) = mvar_problem();
    let before = units::by_path();
    assert!(!m.is_def_eq(lhs, rhs).unwrap());
    assert!(
        since(before, Path::Defeq) > 0,
        "the metavariable problem returned before defeq"
    );
    assert!(
        since(before, Path::State) > 0,
        "the metavariable failure did not restore an assignment"
    );
    assert!(
        m.massign.iter().all(|a| a.is_none()),
        "the failed assignment was kept"
    );
}

/// `f ?m ?m` against `f 0 1`, with `f : Nat → Nat → Nat`. Assigning `?m` makes the two occurrences disagree.
fn mvar_problem() -> (Meta, Expr, Expr) {
    let mut m = meta();
    let nat = m.st.cnst(m.k.nat, &[]);
    let nat_nat = m.st.pi(Name::ANON, BI::Default, nat, nat);
    let ty = m.st.pi(Name::ANON, BI::Default, nat, nat_nat);
    let fname = m.n("f");
    m.env.push(Const {
        name: fname,
        lparams: vec![],
        ty,
        kind: Kind::Axiom,
        unsafe_: false,
    });
    let f = m.st.cnst(fname, &[]);
    let mv = m.new_mvar(nat, MKind::Natural);
    let lhs = m.st.apps(f, &[mv, mv]);
    let zero = m.st.nat_lit(0);
    let one = m.st.nat_lit(1);
    let rhs = m.st.apps(f, &[zero, one]);
    (m, lhs, rhs)
}

fn defeq(c: &mut Criterion) {
    check_defeq();
    let mut g = c.benchmark_group("is_def_eq");

    g.bench_function("pointer_equal", |b| {
        let mut m = meta();
        let one = m.st.nat_lit(1);
        let e = neutral(&mut m, one);
        b.iter(|| black_box(m.is_def_eq(black_box(e), black_box(e)).unwrap()));
    });

    g.bench_function("closed_cache_hit", |b| {
        let mut m = meta();
        let folded = definition_chain(&mut m, 0);
        let zero = m.st.nat_lit(0);
        let left = neutral(&mut m, folded);
        let right = neutral(&mut m, zero);
        m.is_def_eq(left, right).unwrap();
        b.iter(|| black_box(m.is_def_eq(black_box(left), black_box(right)).unwrap()));
    });

    g.bench_function("structural_lambdas", |b| {
        time_fresh(
            b,
            || {
                let mut m = meta();
                let a = lambdas(&mut m, BINDERS, "x");
                let b = lambdas(&mut m, BINDERS, "y");
                (m, a, b)
            },
            |(mut m, a, b)| {
                let r = black_box(m.is_def_eq(black_box(a), black_box(b)).unwrap());
                (m, r)
            },
        );
    });

    g.bench_function("mvar_rollback", |b| {
        time_fresh(b, mvar_problem, |(mut m, lhs, rhs)| {
            let r = black_box(m.is_def_eq(black_box(lhs), black_box(rhs)).unwrap());
            (m, r)
        });
    });

    g.finish();
}

fn const_f(st: &mut Store) -> Expr {
    let f = st.names.of("f");
    st.cnst(f, &[])
}

fn distinct_nats(st: &mut Store) -> Vec<Expr> {
    (1..=BATCH).map(|i| st.nat_lit(i)).collect()
}

/// Applications of `f` to distinct literals, not yet formed. Nothing has been checkpointed.
fn local_app_inputs() -> Terms {
    let mut st = Store::empty();
    let head = const_f(&mut st);
    let args = distinct_nats(&mut st);
    Terms { st, head, args }
}

fn persisted_app_inputs() -> Terms {
    let mut st = Store::empty();
    st.set_checkpoint();
    let head = const_f(&mut st);
    let args = distinct_nats(&mut st);
    Terms { st, head, args }
}

fn binder_inputs(persisted: bool) -> Terms {
    let mut st = Store::empty();
    if persisted {
        st.set_checkpoint();
    }
    let head = st.nat_lit(0);
    let args: Vec<Expr> = (0..BATCH as u32).map(|i| st.bvar(64 + i)).collect();
    Terms { st, head, args }
}

fn check_intern() {
    let Terms {
        mut st,
        head: f,
        args,
    } = local_app_inputs();
    let before = units::by_path();
    let made = st.app(f, args[0]);
    assert_eq!(since(before, Path::Store), 2, "a local application insert");
    assert!(
        made.0 < st.ex.persist_start(),
        "a local application landed in the persistent segment"
    );
    for &a in &args[1..] {
        st.app(f, a);
    }
    st.spill_app_intern();
    st.drop_intern_front();
    assert!(
        !st.ex.app_fast_contains(f, args[0]),
        "the fast table still holds the application"
    );
    let before = units::by_path();
    let again = st.app(f, args[0]);
    assert_eq!(
        again, made,
        "the local application hit inserted a second node"
    );
    assert_eq!(
        since(before, Path::Store),
        1,
        "a local application intern_slow hit"
    );

    let Terms {
        mut st,
        head: nat,
        args: bodies,
    } = binder_inputs(false);
    let before = units::by_path();
    let e = st.pi(Name::ANON, BI::Default, nat, bodies[0]);
    assert_eq!(since(before, Path::Store), 2, "a local binder insert");
    assert!(
        e.0 < st.ex.persist_start(),
        "a local binder landed in the persistent segment"
    );

    let Terms {
        mut st,
        head: f,
        args,
    } = persisted_app_inputs();
    assert!(
        f.0 >= st.ex.persist_start() && args[0].0 >= st.ex.persist_start(),
        "persisted inputs stayed local"
    );
    let before = units::by_path();
    let made = st.app(f, args[0]);
    assert_eq!(
        since(before, Path::Store),
        2,
        "a persisted application insert"
    );
    assert!(
        made.0 >= st.ex.persist_start(),
        "a persisted application stayed local"
    );
    for &a in &args[1..] {
        st.app(f, a);
    }
    st.drop_intern_front();
    assert!(
        !st.ex.app_fast_contains(f, args[0]),
        "the fast table still holds the persisted application"
    );
    let before = units::by_path();
    assert_eq!(
        st.app(f, args[0]),
        made,
        "the persisted application hit inserted a second node"
    );
    assert_eq!(
        since(before, Path::Store),
        1,
        "a persisted application intern_slow hit"
    );

    let Terms {
        mut st,
        head: nat,
        args: bodies,
    } = binder_inputs(true);
    let before = units::by_path();
    let e = st.pi(Name::ANON, BI::Default, nat, bodies[0]);
    assert_eq!(since(before, Path::Store), 2, "a persisted binder insert");
    assert!(
        e.0 >= st.ex.persist_start(),
        "a persisted binder stayed local"
    );
}

fn intern(c: &mut Criterion) {
    check_intern();
    let mut g = c.benchmark_group("intern_slow");
    g.throughput(Throughput::Elements(BATCH));

    g.bench_function("local_app_insert", |b| {
        time_terms(b, local_app_inputs, |st, f, args| {
            for &a in args {
                black_box(st.app(f, a));
            }
        });
    });

    g.bench_function("local_app_hit", |b| {
        time_terms(
            b,
            || {
                let Terms {
                    mut st,
                    head: f,
                    args,
                } = local_app_inputs();
                for &a in &args {
                    st.app(f, a);
                }
                st.spill_app_intern();
                st.drop_intern_front();
                Terms { st, head: f, args }
            },
            |st, f, args| {
                for &a in args {
                    black_box(st.app(f, a));
                }
            },
        );
    });

    g.bench_function("local_binder_insert", |b| {
        time_terms(
            b,
            || binder_inputs(false),
            |st, nat, bodies| {
                for &body in bodies {
                    black_box(st.pi(Name::ANON, BI::Default, nat, body));
                }
            },
        );
    });

    g.bench_function("persisted_app_insert", |b| {
        time_terms(b, persisted_app_inputs, |st, f, args| {
            for &a in args {
                black_box(st.app(f, a));
            }
        });
    });

    g.bench_function("persisted_app_hit", |b| {
        time_terms(
            b,
            || {
                let Terms {
                    mut st,
                    head: f,
                    args,
                } = persisted_app_inputs();
                for &a in &args {
                    st.app(f, a);
                }
                st.drop_intern_front();
                Terms { st, head: f, args }
            },
            |st, f, args| {
                for &a in args {
                    black_box(st.app(f, a));
                }
            },
        );
    });

    g.bench_function("persisted_binder_insert", |b| {
        time_terms(
            b,
            || binder_inputs(true),
            |st, nat, bodies| {
                for &body in bodies {
                    black_box(st.pi(Name::ANON, BI::Default, nat, body));
                }
            },
        );
    });

    g.finish();
}

pub fn benches() {
    let mut c = Criterion::default().configure_from_args();
    whnf(&mut c);
    defeq(&mut c);
    intern(&mut c);
    c.final_summary();
}
