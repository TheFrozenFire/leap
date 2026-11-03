//! Declarations whose meanings are fixed by the semantic theorem or fast paths.
//! Names alone never authorize a primitive interpretation.
use crate::{
    check::{Checker, Result},
    env::{Decl, Environment, Kind},
    term::{Expr, Node, Terms, Univ},
};

enum Shape {
    Inductive(usize, usize, &'static [&'static str]),
    Constructor(&'static str, usize, usize),
    Axiom,
}

/// Check canonical signatures syntactically (up to universe parameter names).
/// The independent inductive validator additionally checks the complete package,
/// including universes, positivity, elimination permissions and recursor rules.
pub fn validate(t: &mut Terms, env: &Environment, d: &Decl) -> Result<()> {
    let name = env.names[d.name as usize].as_ref();
    // Other axioms and every constant depending on them are excluded from the
    // membership conclusion. They still undergo ordinary signature checking.
    if matches!(d.kind, Kind::Axiom)
        && !matches!(name, "propext" | "Classical.choice" | "Quot.sound")
    {
        return Ok(());
    }
    if matches!(name, "Quot" | "Quot.mk" | "Quot.lift" | "Quot.ind") {
        return if matches!(d.kind, Kind::Quot(_)) {
            Ok(())
        } else {
            Err("reserved quotient name is not a quotient declaration".into())
        };
    }
    let (arity, shape) = match name {
        "False" => (0, Shape::Inductive(0, 0, &[])),
        "True" => (0, Shape::Inductive(0, 0, &["True.intro"])),
        "True.intro" => (0, Shape::Constructor("True", 0, 0)),
        "Eq" => (1, Shape::Inductive(2, 1, &["Eq.refl"])),
        "Eq.refl" => (1, Shape::Constructor("Eq", 2, 0)),
        "Nat" => (0, Shape::Inductive(0, 0, &["Nat.zero", "Nat.succ"])),
        "Nat.zero" => (0, Shape::Constructor("Nat", 0, 0)),
        "Nat.succ" => (0, Shape::Constructor("Nat", 0, 1)),
        "Bool" => (0, Shape::Inductive(0, 0, &["Bool.false", "Bool.true"])),
        "Bool.false" | "Bool.true" => (0, Shape::Constructor("Bool", 0, 0)),
        "Nonempty" => (1, Shape::Inductive(1, 0, &["Nonempty.intro"])),
        "Nonempty.intro" => (1, Shape::Constructor("Nonempty", 1, 1)),
        "Iff" => (0, Shape::Inductive(2, 0, &["Iff.intro"])),
        "Iff.intro" => (0, Shape::Constructor("Iff", 2, 2)),
        "propext" => (0, Shape::Axiom),
        "Classical.choice" | "Quot.sound" => (1, Shape::Axiom),
        "Lean.trustCompiler" => (0, Shape::Axiom),
        _ => return Ok(()),
    };
    if d.params.len() != arity {
        return Err(format!("reserved declaration universe arity: {name}").into());
    }
    match (shape, &d.kind) {
        (
            Shape::Inductive(np, ni, expected),
            Kind::Inductive {
                params,
                indices,
                ctors,
                all,
                ..
            },
        ) => {
            if *params != np
                || *indices != ni
                || all.as_slice() != [d.name]
                || ctors.len() != expected.len()
                || ctors
                    .iter()
                    .zip(expected)
                    .any(|(&c, n)| env.names[c as usize].as_ref() != *n)
            {
                return Err(format!("reserved inductive package mismatch: {name}").into());
            }
        }
        (
            Shape::Constructor(parent, np, nf),
            Kind::Constructor {
                induct,
                params,
                fields,
            },
        ) => {
            if env.names[*induct as usize].as_ref() != parent || *params != np || *fields != nf {
                return Err(format!("reserved constructor mismatch: {name}").into());
            }
        }
        (Shape::Axiom, Kind::Axiom) => {}
        _ => return Err(format!("reserved declaration kind mismatch: {name}").into()),
    }
    let u = if arity == 1 {
        t.level(Univ::Param(d.params[0]))
    } else {
        0
    };
    let one = t.succ(0);
    let mut store = crate::nbe::Store::default();
    let mut ck = Checker::new(t, env, &mut store, d.params.clone());
    let prop = ck.t.node(Node::Sort(0));
    let type_ = ck.t.node(Node::Sort(one));
    let sort_u = ck.t.node(Node::Sort(u));
    let expected: Expr = match name {
        "False" | "True" => prop,
        "Nat" | "Bool" => type_,
        "True.intro" => ck.named_const("True", &[])?,
        "Nat.zero" => ck.named_const("Nat", &[])?,
        "Nat.succ" => {
            let nat = ck.named_const("Nat", &[])?;
            let x = ck.local(nat, None);
            ck.bind(&[x], nat, false)
        }
        "Bool.false" | "Bool.true" => ck.named_const("Bool", &[])?,
        "Eq" | "Eq.refl" => {
            let a = ck.local(sort_u, None);
            let x = ck.local(a, None);
            if name == "Eq" {
                let y = ck.local(a, None);
                ck.bind(&[a, x, y], prop, false)
            } else {
                let eq = ck.named_const("Eq", &[u])?;
                let r = ck.t.apps(eq, &[a, x, x]);
                ck.bind(&[a, x], r, false)
            }
        }
        "Nonempty" | "Nonempty.intro" | "Classical.choice" => {
            let a = ck.local(sort_u, None);
            if name == "Nonempty" {
                ck.bind(&[a], prop, false)
            } else {
                let ne = ck.named_const("Nonempty", &[u])?;
                let ne = ck.t.app(ne, a);
                if name == "Nonempty.intro" {
                    let x = ck.local(a, None);
                    ck.bind(&[a, x], ne, false)
                } else {
                    let h = ck.local(ne, None);
                    ck.bind(&[a, h], a, false)
                }
            }
        }
        "Iff" | "Iff.intro" | "propext" => {
            let a = ck.local(prop, None);
            let b = ck.local(prop, None);
            if name == "Iff" {
                ck.bind(&[a, b], prop, false)
            } else {
                let iff = ck.named_const("Iff", &[])?;
                let iff = ck.t.apps(iff, &[a, b]);
                if name == "Iff.intro" {
                    let x = ck.local(a, None);
                    let ab = ck.bind(&[x], b, false);
                    let y = ck.local(b, None);
                    let ba = ck.bind(&[y], a, false);
                    let h = ck.local(ab, None);
                    let k = ck.local(ba, None);
                    ck.bind(&[a, b, h, k], iff, false)
                } else {
                    let h = ck.local(iff, None);
                    let eq = ck.named_const("Eq", &[one])?;
                    let eq = ck.t.apps(eq, &[prop, a, b]);
                    ck.bind(&[a, b, h], eq, false)
                }
            }
        }
        "Quot.sound" => {
            let a = ck.local(sort_u, None);
            let x = ck.local(a, None);
            let y = ck.local(a, None);
            let relation_type = ck.bind(&[x, y], prop, false);
            let relation = ck.local(relation_type, None);
            let rxy = ck.t.apps(relation, &[x, y]);
            let h = ck.local(rxy, None);
            let q = ck.named_const("Quot", &[u])?;
            let q = ck.t.apps(q, &[a, relation]);
            let mk = ck.named_const("Quot.mk", &[u])?;
            let qx = ck.t.apps(mk, &[a, relation, x]);
            let qy = ck.t.apps(mk, &[a, relation, y]);
            let eq = ck.named_const("Eq", &[u])?;
            let eq = ck.t.apps(eq, &[q, qx, qy]);
            ck.bind(&[a, relation, x, y, h], eq, false)
        }
        "Lean.trustCompiler" => ck.named_const("True", &[])?,
        _ => unreachable!(),
    };
    if !ck.t.same_structure(d.ty, expected) {
        return Err(format!("reserved declaration signature mismatch: {name}").into());
    }
    Ok(())
}
