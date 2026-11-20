//! A type former's terminal is read as Lean's `ensure_sort` does: its certified
//! weak head normal form must be a literal sort.
use leap_kernel::{
    declaration::{Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature},
    env::Hints,
    error::KernelException,
    parse::Input,
    term::{Expr, Name, Node},
};
use std::num::NonZeroUsize;

fn signature(name: Name, ty: Expr) -> Signature {
    Signature {
        name,
        params: vec![],
        ty,
    }
}
/// The block `A : former` with the single constructor `A.mk : A`.
fn block(input: &mut Input, former: Expr) -> Declaration {
    let a = input.env.name("A");
    let mk = input.env.name("A.mk");
    let at = input.t.constant(a, &[]);
    Declaration::Inductive(InductiveBlock {
        params: 0,
        types: vec![Inductive {
            signature: signature(a, former),
            indices: 0,
            constructors: vec![Constructor {
                signature: signature(mk, at),
                fields: 0,
                unsafe_: false,
            }],
            unsafe_: false,
        }],
    })
}
fn sort(input: &mut Input, level: u32) -> Expr {
    let mut l = 0;
    for _ in 0..level {
        l = input.t.succ(l);
    }
    input.t.node(Node::Sort(l))
}

/// `T : Type 1 := Type` and `A : T`: the terminal unfolds to `Type`.
#[test]
fn former_ending_in_an_alias_of_type_is_accepted() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = sort(&mut input, 1);
    let ty1 = sort(&mut input, 2);
    let t = input.env.name("T");
    input
        .declare(Declaration::Definition {
            signature: signature(t, ty1),
            value: ty,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    let former = input.t.constant(t, &[]);
    let block = block(&mut input, former);
    input.declare(block).unwrap();
    input.flush().unwrap();
    let rec = input.env.name("A.rec");
    input.env.get(rec).unwrap();
}

/// `X : Type` and `A : X`: the terminal is a type but not a sort.
#[test]
fn former_ending_in_a_non_sort_is_rejected() {
    let mut input = Input::new(NonZeroUsize::MIN);
    let ty = sort(&mut input, 1);
    let x = input.env.name("X");
    input
        .declare(Declaration::Axiom {
            signature: signature(x, ty),
            unsafe_: false,
        })
        .unwrap();
    let former = input.t.constant(x, &[]);
    let block = block(&mut input, former);
    let error = input.declare(block).unwrap_err();
    assert!(
        matches!(error.exception(), KernelException::TypeExpected { expr, .. } if *expr == former),
        "{error:?}"
    );
    let a = input.env.name_map["A"];
    assert!(!input.env.decls.contains_key(&a));
}
