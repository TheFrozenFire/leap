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
    assert_eq!(input.env.decls().len(), 3);
    assert_eq!(input.t.nodes.len(), 6, "trusted ingress generates no terms");
    for name in ["UnsafeBox", "UnsafeBox.mk", "UnsafeBox.rec"] {
        let d = input.env.get(input.env.name_map()[name]).unwrap();
        assert!(d.unsafe_);
        assert!(matches!(d.kind, Kind::Axiom));
    }
    let rec = input.t.constant(input.env.name_map()["UnsafeBox.rec"], &[]);
    let ctor = input.t.constant(input.env.name_map()["UnsafeBox.mk"], &[]);
    let app = input.t.app(rec, ctor);
    let mut ck = Checker::new(
        std::mem::take(&mut input.t),
        &input.env,
        &crate::synthetic::Context::LIVE,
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
    let name = input.env.name_map()["UnsafeBox"];
    let ty = input.t.constant(name, &[]);
    let mut ck = Checker::new(
        std::mem::take(&mut input.t),
        &input.env,
        &crate::synthetic::Context::LIVE,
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

/// An unsafe trusted inductive block's rows name only earlier declarations and earlier rows of the block: a constructor
/// whose type names a declaration after the block is refused, and accepted when the declaration comes first.
#[test]
fn a_trusted_unsafe_block_names_only_earlier_declarations() {
    let later = r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":0}}
"#;
    let forward = UNSAFE
        .replace(r#"{"in":3,"str":{"pre":1,"str":"rec"}}"#, "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n{\"in\":4,\"str\":{\"pre\":0,\"str\":\"Later\"}}")
        .replace(r#"{"ie":5,"app":{"fn":4,"arg":2}}"#, "{\"ie\":5,\"app\":{\"fn\":4,\"arg\":2}}\n{\"ie\":6,\"const\":{\"name\":4,\"us\":[]}}")
        .replace(r#"{"name":2,"levelParams":[],"type":1,"induct":1"#, r#"{"name":2,"levelParams":[],"type":6,"induct":1"#);
    let refused = forward.clone() + later;
    let error = Input::new(NonZeroUsize::MIN).read_trusted(refused.as_bytes(), None).unwrap_err();
    assert!(error.to_string().contains("unknown constant Later"), "{error}");
    let (head, block) = forward.split_at(forward.find(r#"{"inductive""#).unwrap());
    let ordered = format!("{head}{later}{block}");
    Input::new(NonZeroUsize::MIN).read_trusted(ordered.as_bytes(), None).unwrap();
}

/// A safe trusted inductive block names only earlier declarations, through its validator: a type naming a definition
/// after the block is refused, and accepted when the definition comes first.
#[test]
fn a_trusted_safe_block_names_only_earlier_declarations() {
    const PRELUDE: &str = include_str!("../../../tests/reserved/prelude.ndjson");
    let end = PRELUDE.find(r#"{"forallE":{"binderInfo":"default","body":2,"name":9,"type":7},"ie":363}"#).unwrap();
    let prefix = PRELUDE[..end].replace(r#""str":"Nat"}"#, r#""str":"Numbers"}"#);
    let (head, block) = prefix.split_at(prefix.rfind(r#"{"inductive""#).unwrap());
    let block = block.replace(r#""name":71,"numIndices":0,"numNested":0,"numParams":0,"type":138"#, r#""name":71,"numIndices":0,"numNested":0,"numParams":0,"type":901"#);
    let later = r#"{"in":900,"str":{"pre":0,"str":"Later"}}
{"il":50,"succ":2}
{"ie":900,"sort":50}
{"ie":901,"const":{"name":900,"us":[]}}
{"def":{"all":[900],"hints":"abbrev","levelParams":[],"name":900,"safety":"safe","type":900,"value":138}}
"#;
    let (names, definition) = later.split_at(later.find(r#"{"def""#).unwrap());
    let refused = format!("{head}{names}{block}{definition}");
    let error = Input::new(NonZeroUsize::MIN).read_trusted(refused.as_bytes(), None).unwrap_err();
    assert!(error.to_string().contains("unknown constant Later"), "{error}");
    let ordered = format!("{head}{later}{block}");
    Input::new(NonZeroUsize::MIN).read_trusted(ordered.as_bytes(), None).unwrap();
}
