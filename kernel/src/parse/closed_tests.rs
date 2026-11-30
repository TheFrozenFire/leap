//! Declarations read from NDJSON reach the same closedness check as typed ones.
//! The reader has no free-variable record, so these tests bind an export
//! index to a free local directly.
use super::*;
use crate::{error::KernelException, json::Document};

const PREFIX: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"N"}}
{"in":2,"str":{"pre":1,"str":"z"}}
{"in":3,"str":{"pre":1,"str":"rec"}}
{"in":4,"str":{"pre":0,"str":"c"}}
{"in":5,"str":{"pre":0,"str":"Quot"}}
{"in":6,"str":{"pre":0,"str":"u"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"ie":1,"const":{"name":1,"us":[]}}
"#;

/// Expression index 2 is the free local.
fn rejected(record: &str, name: &str) {
    let mut input = Input::new(NonZeroUsize::MIN);
    input.read(PREFIX.as_bytes(), None).unwrap();
    let free = input.t.node(Node::Free(0));
    input.exprs.insert(Index::Small(2), free);
    let mut doc = Document::default();
    let error = input.record(doc.parse(record).unwrap()).unwrap_err();
    let n = input.env.name_map()[name];
    assert!(
        matches!(error.exception(), KernelException::DeclHasFVars { name: m, expr } if *m == n && *expr == free),
        "{record}: {error:?}"
    );
    assert_eq!(error.to_string(), format!("declaration has free variables '{name}'"));
    assert_eq!(input.count, 0);
    assert!(!input.env.decls().contains_key(&n));
}

fn block(former: u32, ctor: u32, recs: &str) -> String {
    format!(
        r#"{{"inductive":{{"types":[{{"name":1,"levelParams":[],"type":{former},"numParams":0,"numIndices":0,"all":[1],"ctors":[2],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":2,"levelParams":[],"type":{ctor},"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{recs}]}}}}"#
    )
}
fn rec(ty: u32, rhs: u32) -> String {
    format!(
        r#"{{"name":3,"levelParams":[],"type":{ty},"all":[1],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":2,"nfields":0,"rhs":{rhs}}}],"k":false,"isUnsafe":false}}"#
    )
}

#[test]
fn plain_records_with_a_free_local_are_rejected() {
    for record in [
        r#"{"axiom":{"name":4,"levelParams":[],"type":2,"isUnsafe":false}}"#,
        r#"{"axiom":{"name":4,"levelParams":[],"type":2,"isUnsafe":true}}"#,
        r#"{"def":{"name":4,"levelParams":[],"type":2,"value":1,"hints":"opaque","safety":"safe","all":[4]}}"#,
        r#"{"def":{"name":4,"levelParams":[],"type":0,"value":2,"hints":"opaque","safety":"partial","all":[4]}}"#,
        r#"{"thm":{"name":4,"levelParams":[],"type":0,"value":2,"all":[4]}}"#,
        r#"{"opaque":{"name":4,"levelParams":[],"type":0,"value":2,"isUnsafe":false,"all":[4]}}"#,
    ] {
        rejected(record, "c");
    }
}

#[test]
fn inductive_records_with_a_free_local_are_rejected() {
    rejected(&block(2, 1, ""), "N");
    rejected(&block(0, 2, ""), "N.z");
    rejected(&block(0, 1, &rec(2, 1)), "N.rec");
    rejected(&block(0, 1, &rec(0, 2)), "N.rec");
}

#[test]
fn quotient_records_with_a_free_local_are_rejected() {
    rejected(r#"{"quot":{"kind":"type","levelParams":[6],"name":5,"type":2}}"#, "Quot");
}
