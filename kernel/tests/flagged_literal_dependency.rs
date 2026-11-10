//! Literal dependencies include constructors outside the approved axiom fragment.
use leap_kernel::{env::Kind, parse::Input};
use std::num::NonZeroUsize;

#[test]
fn safe_literal_over_an_excluded_axiom_can_depend_on_flagged_constructors() {
    let source = include_bytes!("../verification/counterexamples/flagged-literal-dependency.ndjson");
    let mut input = Input::new(NonZeroUsize::MIN);
    input.read(&source[..], None).unwrap();
    assert_eq!(input.count, 4);

    let nat = input.env.str_name(0, "Nat");
    let zero = input.env.str_name(nat, "zero");
    let succ = input.env.str_name(nat, "succ");
    let value = input.env.str_name(0, "literalValue");
    let declaration = input.env.get(value).unwrap();
    assert!(matches!(declaration.kind, Kind::Definition { .. }));
    assert!(!declaration.unsafe_ && !declaration.partial);
    assert!(matches!(input.env.get(nat).unwrap().kind, Kind::Axiom));
    assert!(input.env.get(zero).unwrap().unsafe_);
    assert!(input.env.get(succ).unwrap().unsafe_);
}
