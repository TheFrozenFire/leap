use super::*;
use crate::{
    check::Checker,
    declaration::{Declaration, Safety, Signature},
};

const UNSAFE: &str = include_str!("../../../tests/api/unsafe.ndjson");

fn trusted() -> Input {
    let mut input = Input::new(NonZeroUsize::MIN);
    input.read_trusted(UNSAFE.as_bytes(), None).unwrap();
    input
}

#[test]
fn unsafe_packages_are_tainted_uninterpreted_signatures() {
    let mut input = trusted();
    assert_eq!(input.count, 1);
    assert_eq!(input.env.decls.len(), 3);
    assert_eq!(input.t.nodes.len(), 6, "trusted ingress generates no terms");
    for name in ["UnsafeBox", "UnsafeBox.mk", "UnsafeBox.rec"] {
        let d = input.env.get(input.env.name_map[name]).unwrap();
        assert!(d.unsafe_);
        assert!(matches!(d.kind, Kind::Axiom));
    }
    let rec = input.t.constant(input.env.name_map["UnsafeBox.rec"], &[]);
    let ctor = input.t.constant(input.env.name_map["UnsafeBox.mk"], &[]);
    let app = input.t.app(rec, ctor);
    let mut ck = Checker::new(
        std::mem::take(&mut input.t),
        &input.env,
        Store::default(),
        vec![],
    );
    assert_eq!(ck.whnf(app).unwrap(), app, "exported iota rules are inert");
    for term in [ctor, rec, app] {
        let error = ck.infer(term, true).unwrap_err();
        assert!(error.to_string().contains("unsafe or partial constant"));
    }
}

#[test]
fn checking_rejects_unsafe_packages_and_safe_constructor_uses() {
    let error = Input::new(NonZeroUsize::MIN)
        .read(UNSAFE.as_bytes(), None)
        .unwrap_err();
    assert!(error.to_string().contains("unsafe inductive declaration"));
    let mut input = trusted();
    let ty = input.t.constant(input.env.name_map["UnsafeBox"], &[]);
    let value = input.t.constant(input.env.name_map["UnsafeBox.mk"], &[]);
    let name = input.env.str_name(0, "SafeUse");
    input
        .declare(Declaration::Definition {
            signature: Signature {
                name,
                params: vec![],
                ty,
            },
            value,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    assert!(
        input
            .flush()
            .unwrap_err()
            .to_string()
            .contains("unsafe or partial constant")
    );
}

#[test]
fn unsafe_packages_do_not_support_structural_projection_or_eta() {
    let mut input = trusted();
    let name = input.env.name_map["UnsafeBox"];
    let ty = input.t.constant(name, &[]);
    let mut ck = Checker::new(
        std::mem::take(&mut input.t),
        &input.env,
        Store::default(),
        vec![],
    );
    let a = ck.local(ty, None, None);
    let b = ck.local(ty, None, None);
    // The unsafe singleton's inhabitants cannot be equated by structure eta.
    assert!(!ck.defeq(a, b).unwrap());
    let projection = ck.en.t.node(Node::Proj(name, 0, a));
    assert!(ck.infer(projection, true).is_err());
}
