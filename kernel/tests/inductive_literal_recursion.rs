//! Actual literal expansion can conceal a negative current-block occurrence.
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature},
    parse::Input,
    term::Node,
};
use std::{num::NonZeroUsize, sync::Arc};

fn definition(input: &mut Input, name: u32, params: Vec<u32>, ty: u32, value: u32) {
    input
        .declare(Declaration::Definition {
            signature: Signature { name, params, ty },
            value,
            hints: leap_kernel::env::Hints::Abbrev,
            safety: leap_kernel::declaration::Safety::Safe,
        })
        .unwrap();
}

fn literal_block(recursive: bool) -> Result<(), leap_kernel::error::Error> {
    let mut input = Input::new(NonZeroUsize::MIN);
    let one = input.t.succ(0);
    let two = input.t.succ(one);
    let type0 = input.t.node(Node::Sort(one));
    let type1 = input.t.node(Node::Sort(two));
    let prop = input.t.node(Node::Sort(0));
    let bound = input.t.node(Node::Bound(0));
    let string = input.env.str_name(0, "String");
    definition(&mut input, string, vec![], type1, type0);
    let of_list = input.env.str_name(string, "ofList");
    let identity_type = input.t.node(Node::Pi(type0, type0));
    let identity_value = input.t.node(Node::Lam(type0, bound));
    definition(&mut input, of_list, vec![], identity_type, identity_value);
    let list = input.env.str_name(0, "List");
    let nil = input.env.str_name(list, "nil");
    let cons = input.env.str_name(list, "cons");
    let u = input.env.str_name(0, "u");
    let level = input.t.level(leap_kernel::term::Univ::Param(u));
    let successor = input.t.succ(level);
    let universe = input.t.node(Node::Sort(successor));
    let nil_type = input.t.node(Node::Pi(universe, universe));
    let nil_value = input.t.node(Node::Lam(universe, bound));
    definition(&mut input, nil, vec![u], nil_type, nil_value);
    definition(&mut input, cons, vec![u], type1, type0);
    let char_ = input.env.str_name(0, "Char");
    let of_nat = input.env.str_name(char_, "ofNat");
    definition(&mut input, of_nat, vec![], type1, type0);
    let nat = input.env.str_name(0, "Nat");
    let zero = input.env.str_name(nat, "zero");
    let succ = input.env.str_name(nat, "succ");
    let nat_type = input.t.constant(nat, &[]);
    let successor_type = input.t.node(Node::Pi(nat_type, nat_type));
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name: nat,
                    params: vec![],
                    ty: type0,
                },
                indices: 0,
                constructors: vec![
                    Constructor {
                        signature: Signature {
                            name: zero,
                            params: vec![],
                            ty: nat_type,
                        },
                        fields: 0,
                        unsafe_: false,
                    },
                    Constructor {
                        signature: Signature {
                            name: succ,
                            params: vec![],
                            ty: successor_type,
                        },
                        fields: 1,
                        unsafe_: false,
                    },
                ],
                unsafe_: false,
            }],
        }))
        .unwrap();
    let empty = input.env.str_name(0, "Empty");
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name: empty,
                    params: vec![],
                    ty: prop,
                },
                indices: 0,
                constructors: vec![],
                unsafe_: false,
            }],
        }))
        .unwrap();
    input.flush().unwrap();
    let literal = input.t.node(Node::Str(Arc::new(String::new())));
    let empty_type = input.t.constant(empty, &[]);
    let negative = input.t.node(Node::Pi(literal, empty_type));
    let family_name = if recursive {
        char_
    } else {
        definition(&mut input, char_, vec![], type0, nat_type);
        input.env.str_name(0, "Safe")
    };
    let family = input.t.constant(family_name, &[]);
    let mk = input.env.str_name(family_name, "mk");
    let constructor_type = input.t.node(Node::Pi(negative, family));
    input.declare(Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: Signature {
                name: family_name,
                params: vec![],
                ty: type0,
            },
            indices: 0,
            constructors: vec![Constructor {
                signature: Signature {
                    name: mk,
                    params: vec![],
                    ty: constructor_type,
                },
                fields: 1,
                unsafe_: false,
            }],
            unsafe_: false,
        }],
    }))?;
    input.flush()?;
    if recursive {
        let rec_name = input.env.str_name(char_, "rec");
        let recursor = input.t.constant(rec_name, &[0]);
        let motive = input.t.node(Node::Lam(family, empty_type));
        let mk_term = input.t.constant(mk, &[]);
        let mk_arg = input.t.app(mk_term, bound);
        let residue = input.t.app(bound, mk_arg);
        let minor = input.t.node(Node::Lam(negative, residue));
        let applied = input.t.app(recursor, motive);
        let applied = input.t.app(applied, minor);
        let body = input.t.app(applied, bound);
        let bad_value = input.t.node(Node::Lam(family, body));
        let bad_type = input.t.node(Node::Pi(family, empty_type));
        let bad = input.env.str_name(0, "diagonal");
        definition(&mut input, bad, vec![], bad_type, bad_value);
        input.flush().unwrap();
        let bad_term = input.t.constant(bad, &[]);
        let major = input.t.app(mk_term, bad_term);
        let contradiction = input.t.app(bad_term, major);
        let contradiction_name = input.env.str_name(0, "contradiction");
        definition(
            &mut input,
            contradiction_name,
            vec![],
            empty_type,
            contradiction,
        );
        input.flush().unwrap();
        assert_eq!(input.env.get(contradiction_name).unwrap().ty, empty_type);
        for name in [
            string,
            of_list,
            nil,
            cons,
            of_nat,
            nat,
            zero,
            succ,
            empty,
            char_,
            mk,
            rec_name,
            bad,
            contradiction_name,
        ] {
            let declaration = input.env.get(name).unwrap();
            assert!(!declaration.unsafe_ && !declaration.partial);
            assert!(!matches!(declaration.kind, leap_kernel::env::Kind::Axiom));
        }
    }
    Ok(())
}

#[test]
fn empty_string_expansion_cannot_hide_negative_recursion() {
    // Expands to Char. With a negative Char constructor, diagonalization
    // through Char.rec would produce a closed inhabitant of Empty.
    let error = literal_block(true).unwrap_err();
    assert!(
        error.to_string().contains("inductive occurrence"),
        "{error}"
    );
}

#[test]
fn constructor_fields_reject_strings_without_the_support_schema() {
    let error = literal_block(false).unwrap_err();
    assert!(error.to_string().contains("missing literal support: List"), "{error}");
}

#[test]
fn ndjson_rejects_the_same_hidden_negative_block() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let error = input
        .read(
            include_bytes!("inductive-literal-negative.ndjson").as_slice(),
            None,
        )
        .unwrap_err();
    assert!(
        error.to_string().contains("inductive occurrence"),
        "{error}"
    );
}
