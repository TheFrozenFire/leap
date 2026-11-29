use super::*;
use crate::check::Checker;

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
        assert!(error.to_string().contains("unsafe declaration"));
    }
}

#[test]
fn trusted_ingress_rejects_mixed_inductive_safety() {
    let mixed = UNSAFE.replacen(r#""isUnsafe":true"#, r#""isUnsafe":false"#, 1);
    let error = Input::new(NonZeroUsize::MIN)
        .read_trusted(mixed.as_bytes(), None)
        .unwrap_err();
    assert!(error.to_string().contains("inconsistent inductive block safety"));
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

/// A trusted definition whose body names a constant declared after it is refused, as a checked one is: else a check
/// could reach `Later` through `Alias` before `Later` is installed.
#[test]
fn a_trusted_body_names_only_earlier_declarations() {
    let forward = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Later"}}
{"in":2,"str":{"pre":0,"str":"Alias"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"ie":1,"const":{"name":1,"us":[]}}
{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":0,"value":1}}
{"ie":2,"sort":0}
{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":2}}
"#;
    let error = Input::new(NonZeroUsize::MIN).read_trusted(forward.as_bytes(), None).unwrap_err();
    assert!(error.to_string().contains("unknown constant Later"), "{error}");
    let ordered = forward.replace(r#"{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":0,"value":1}}
"#, "") + r#"{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":0,"value":1}}
"#;
    Input::new(NonZeroUsize::MIN).read_trusted(ordered.as_bytes(), None).unwrap();
}
