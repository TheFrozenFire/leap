//! Runtime initialization agrees with the fixed syntax emitted for the Lean proof.
//! Fixtures construct names, levels, expressions, declarations and groups directly;
//! they do not call the JSON decoder or reference loader.
use super::*;

#[rustfmt::skip]
#[path = "images/v4_29_1.rs"]
mod v4_29_1;
#[rustfmt::skip]
#[path = "images/v4_34_1.rs"]
mod v4_34_1;
#[rustfmt::skip]
#[path = "images/v4_35_0.rs"]
mod v4_35_0;

struct ImageBuilder {
    reference: Reference,
    n: Vec<Name>,
    u: Vec<Level>,
    e: Vec<Expr>,
}
impl ImageBuilder {
    fn new(names: usize, levels: usize, expressions: usize) -> Self {
        Self {
            reference: Reference {
                input: Input::new(NonZeroUsize::MIN),
                declarations: FxHashMap::default(),
                group: FxHashMap::default(),
            },
            n: vec![0; names],
            u: vec![0; levels],
            e: vec![0; expressions],
        }
    }
    fn insert(&mut self, decl: Decl) {
        assert!(
            self.reference
                .declarations
                .insert(decl.name, decl)
                .is_none()
        );
    }
    fn group(&mut self, members: Vec<Name>) {
        for &name in &members {
            assert!(self.reference.group.insert(name, members.clone()).is_none());
        }
    }
}

fn assert_decl_eq(actual: &Decl, expected: &Decl) {
    assert_eq!(actual.name, expected.name);
    assert_eq!(actual.params, expected.params);
    assert_eq!(actual.ty, expected.ty);
    assert_eq!(actual.unsafe_, expected.unsafe_);
    assert_eq!(actual.partial, expected.partial);
    match (&actual.kind, &expected.kind) {
        (Kind::Axiom, Kind::Axiom) | (Kind::Opaque, Kind::Opaque) => {}
        (
            Kind::Definition {
                value: a,
                hints: ah,
            },
            Kind::Definition {
                value: b,
                hints: bh,
            },
        ) => {
            assert_eq!(a, b);
            match (ah, bh) {
                (Hints::Opaque, Hints::Opaque) | (Hints::Abbrev, Hints::Abbrev) => {}
                (Hints::Regular(a), Hints::Regular(b)) => assert_eq!(a, b),
                _ => panic!("definition hints differ: {actual:?} != {expected:?}"),
            }
        }
        (
            Kind::Inductive {
                params: ap,
                indices: ai,
                ctors: ac,
                recursive: ar,
                all: aa,
            },
            Kind::Inductive {
                params: bp,
                indices: bi,
                ctors: bc,
                recursive: br,
                all: ba,
            },
        ) => {
            assert_eq!((ap, ai, ac, ar, aa), (bp, bi, bc, br, ba));
        }
        (
            Kind::Constructor {
                induct: ai,
                params: ap,
                fields: af,
            },
            Kind::Constructor {
                induct: bi,
                params: bp,
                fields: bf,
            },
        ) => {
            assert_eq!((ai, ap, af), (bi, bp, bf));
        }
        (
            Kind::Recursor {
                params: ap,
                indices: ai,
                motives: am,
                minors: an,
                rules: ars,
                k: ak,
                induct: ab,
            },
            Kind::Recursor {
                params: bp,
                indices: bi,
                motives: bm,
                minors: bn,
                rules: brs,
                k: bk,
                induct: bb,
            },
        ) => {
            assert_eq!((ap, ai, am, an, ak, ab), (bp, bi, bm, bn, bk, bb));
            assert_eq!(ars.len(), brs.len());
            for (a, b) in ars.iter().zip(brs) {
                assert_eq!((a.ctor, a.nfields, a.rhs), (b.ctor, b.nfields, b.rhs));
            }
        }
        (Kind::Quot(a), Kind::Quot(b)) => assert_eq!(a, b),
        _ => panic!("declaration kinds differ: {actual:?} != {expected:?}"),
    }
}

fn assert_reference_eq(actual: &Reference, expected: &Reference) {
    let (a, b) = (&actual.input, &expected.input);
    assert_eq!(a.env.names.len(), b.env.names.len(), "name arena length");
    for i in 0..a.env.names.len() {
        assert_eq!(a.env.names[i], b.env.names[i], "display name {i}");
        assert!(
            a.env.same_name(i as Name, &b.env, i as Name),
            "structural name {i}"
        );
    }
    assert_eq!(a.env.name_map, b.env.name_map, "display lookup map");
    assert!(a.env.decls.is_empty() && b.env.decls.is_empty());
    assert_eq!(
        a.t.u.levels.len(),
        b.t.u.levels.len(),
        "universe arena length"
    );
    for i in 0..a.t.u.levels.len() {
        assert_eq!(a.t.u.levels[i], b.t.u.levels[i], "universe {i}");
    }
    assert_eq!(a.t.nodes.len(), b.t.nodes.len(), "expression arena length");
    for i in 0..a.t.nodes.len() {
        assert_eq!(a.t.nodes[i], b.t.nodes[i], "expression {i}");
        assert_eq!(a.t.meta[i], b.t.meta[i], "expression metadata {i}");
    }
    assert_eq!(actual.declarations.len(), expected.declarations.len());
    for (name, expected) in &expected.declarations {
        assert_decl_eq(&actual.declarations[name], expected);
    }
    assert_eq!(
        actual.group, expected.group,
        "complete constructor group map"
    );
}

#[test]
fn runtime_reference_initialization_yields_pinned_images() {
    for (source, expected) in [
        (REFERENCES[0], v4_34_1::image()),
        (REFERENCES[1], v4_35_0::image()),
        (REFERENCES[2], v4_29_1::image()),
    ] {
        assert_reference_eq(&Reference::load(source), &expected);
    }
}
