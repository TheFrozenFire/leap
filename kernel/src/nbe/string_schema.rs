use super::Known;
use crate::{
    check::Result,
    env::{Decl, Environment},
    term::*,
};
use std::sync::{Arc, Mutex};

/// A certificate for the exact immutable declarations used by string expansion.
#[derive(Default)]
pub(crate) struct Cache(Mutex<Option<Vec<Arc<Decl>>>>);

pub(super) fn validate(t: &Terms, env: &Environment, known: Known) -> Result<()> {
    let names = [
        known.string,
        known.string_of_list,
        known.char_,
        known.char_of_nat,
        known.list,
        known.list_nil,
        known.list_cons,
        known.nat,
        known.nat_zero,
        known.nat_succ,
    ];
    let mut cache = env
        .string_support
        .0
        .lock()
        .expect("string support cache poisoned");
    if let Some(bindings) = &*cache
        && names.iter().zip(bindings).all(|(name, d)| {
            name.and_then(|n| env.decls.get(&n))
                .is_some_and(|current| Arc::ptr_eq(current, d))
        })
    {
        return Ok(());
    }
    *cache = None;
    let bindings: Vec<_> = names
        .iter()
        .zip(STRING_LITERAL_NAMES)
        .map(|(n, name)| {
            let n = n.ok_or_else(|| format!("missing literal support: {name}"))?;
            env.decls
                .get(&n)
                .cloned()
                .ok_or_else(|| format!("missing literal support: {name}").into())
        })
        .collect::<Result<_>>()?;
    let [string, of_list, char_, of_nat, list, nil, cons, nat, _, _] = bindings.as_slice() else {
        unreachable!()
    };
    let syntax = Syntax(t);
    let mono = |d: &Decl| d.params.is_empty();
    let type_one = |d: &Decl| mono(d) && syntax.sort(d.ty, |l| syntax.succ(l, |l| syntax.zero(l)));
    let list_type = |e, u, i| {
        syntax.app(
            e,
            |f| {
                syntax.constant(f, list.name, |ls| {
                    ls.len() == 1 && matches!(t.u.levels[ls[0] as usize], Univ::Param(p) if p == u)
                })
            },
            |a| syntax.bound(a, i),
        )
    };
    let poly = |d: &Decl| d.params.first().copied().filter(|_| d.params.len() == 1);
    let domain = |e, u| {
        syntax.sort(e, |l| {
            syntax.succ(
                l,
                |l| matches!(t.u.levels[l as usize], Univ::Param(p) if p == u),
            )
        })
    };
    let checks = [
        type_one(string),
        mono(of_list)
            && syntax.pi(
                of_list.ty,
                |a| {
                    syntax.app(
                        a,
                        |f| syntax.constant(f, list.name, |ls| ls.len() == 1 && syntax.zero(ls[0])),
                        |a| syntax.constant(a, char_.name, |ls| ls.is_empty()),
                    )
                },
                |b| syntax.constant(b, string.name, |ls| ls.is_empty()),
            ),
        type_one(char_),
        mono(of_nat)
            && syntax.pi(
                of_nat.ty,
                |a| syntax.constant(a, nat.name, |ls| ls.is_empty()),
                |b| syntax.constant(b, char_.name, |ls| ls.is_empty()),
            ),
        poly(list).is_some_and(|u| syntax.pi(list.ty, |a| domain(a, u), |b| domain(b, u))),
        poly(nil).is_some_and(|u| syntax.pi(nil.ty, |a| domain(a, u), |b| list_type(b, u, 0))),
        poly(cons).is_some_and(|u| {
            syntax.pi(
                cons.ty,
                |a| domain(a, u),
                |b| {
                    syntax.pi(
                        b,
                        |a| syntax.bound(a, 0),
                        |b| syntax.pi(b, |a| list_type(a, u, 1), |b| list_type(b, u, 2)),
                    )
                },
            )
        }),
    ];
    for (ok, name) in checks.into_iter().zip(STRING_LITERAL_NAMES) {
        if !ok {
            return Err(format!("string literal support signature mismatch: {name}").into());
        }
    }
    *cache = Some(bindings);
    Ok(())
}

struct Syntax<'a>(&'a Terms);
impl Syntax<'_> {
    fn zero(&self, l: Level) -> bool {
        matches!(self.0.u.levels[l as usize], Univ::Zero)
    }
    fn succ(&self, l: Level, f: impl FnOnce(Level) -> bool) -> bool {
        matches!(self.0.u.levels[l as usize], Univ::Succ(a) if f(a))
    }
    fn sort(&self, e: Expr, f: impl FnOnce(Level) -> bool) -> bool {
        matches!(self.0.nodes[e as usize], Node::Sort(l) if f(l))
    }
    fn bound(&self, e: Expr, i: u32) -> bool {
        matches!(self.0.nodes[e as usize], Node::Bound(j) if i == j)
    }
    fn constant(&self, e: Expr, n: Name, f: impl FnOnce(&[Level]) -> bool) -> bool {
        matches!(&self.0.nodes[e as usize], Node::Const(m, ls) if *m == n && f(ls.as_ref()))
    }
    fn pi(&self, e: Expr, a: impl FnOnce(Expr) -> bool, b: impl FnOnce(Expr) -> bool) -> bool {
        matches!(self.0.nodes[e as usize], Node::Pi(x, y) if a(x) && b(y))
    }
    fn app(&self, e: Expr, f: impl FnOnce(Expr) -> bool, a: impl FnOnce(Expr) -> bool) -> bool {
        matches!(self.0.nodes[e as usize], Node::App(x, y) if f(x) && a(y))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        declaration::{Declaration, Signature},
        parse::Input,
    };
    use std::num::NonZeroUsize;

    fn input() -> Input {
        let mut i = Input::new(NonZeroUsize::new(2).unwrap());
        i.read(
            include_str!("../../verification/counterexamples/string-ordinary.ndjson").as_bytes(),
            None,
        )
        .unwrap();
        i
    }

    fn rejects_signature(name: &str) {
        let mut i = input();
        let n = i.env.name(name);
        let original = i.env.get(n).unwrap().ty;
        let one = i.t.succ(0);
        let type_ = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let wrapped = i.t.node(Node::Let(type_, prop, original));
        let mut d = i.env.get(n).unwrap().clone();
        d.ty = wrapped;
        crate::env::copy_on_write(&mut i.env.decls).insert(n, Arc::new(d));
        let error = super::validate(&i.t, &i.env, Known::new(&i.env)).unwrap_err();
        assert_eq!(
            error.to_string(),
            format!("string literal support signature mismatch: {name}")
        );
    }

    #[test]
    fn string_requires_its_stored_type() {
        rejects_signature("String");
    }
    #[test]
    fn char_requires_its_stored_type() {
        rejects_signature("Char");
    }
    #[test]
    fn list_requires_its_stored_type() {
        rejects_signature("List");
    }
    #[test]
    fn nil_requires_its_stored_type() {
        rejects_signature("List.nil");
    }
    #[test]
    fn cons_requires_its_stored_type() {
        rejects_signature("List.cons");
    }
    #[test]
    fn of_nat_requires_its_stored_type() {
        rejects_signature("Char.ofNat");
    }
    #[test]
    fn of_list_requires_its_stored_type() {
        rejects_signature("String.ofList");
    }

    #[test]
    fn universe_arities_are_exact() {
        for name in &STRING_LITERAL_NAMES[..7] {
            let mut i = input();
            let n = i.env.name(name);
            let mut d = i.env.get(n).unwrap().clone();
            d.params.push(i.env.name("extra"));
            crate::env::copy_on_write(&mut i.env.decls).insert(n, Arc::new(d));
            assert!(
                super::validate(&i.t, &i.env, Known::new(&i.env))
                    .unwrap_err()
                    .to_string()
                    .contains(name)
            );
        }
    }

    #[test]
    fn cons_checks_bound_indices_constant_names_and_universe_arguments() {
        for variant in 0..6 {
            let mut i = input();
            let cons = i.env.name("List.cons");
            let list = i.env.name("List");
            let mut d = i.env.get(cons).unwrap().clone();
            let Node::Pi(domain, body) = i.t.nodes[d.ty as usize] else {
                unreachable!()
            };
            let Node::Pi(head, body) = i.t.nodes[body as usize] else {
                unreachable!()
            };
            let Node::Pi(tail, result) = i.t.nodes[body as usize] else {
                unreachable!()
            };
            let Node::App(former, _) = i.t.nodes[result as usize] else {
                unreachable!()
            };
            let (mut domain, mut head, mut tail, mut result) = (domain, head, tail, result);
            match variant {
                0 => {
                    let b = i.t.node(Node::Bound(1));
                    result = i.t.app(former, b);
                }
                1 => {
                    let b = i.t.node(Node::Bound(0));
                    tail = i.t.app(former, b);
                }
                2 => head = i.t.node(Node::Bound(1)),
                3 => {
                    let u = i.t.level(Univ::Param(d.params[0]));
                    domain = i.t.node(Node::Sort(u));
                }
                4 => {
                    let former = i.t.constant(list, &[0]);
                    let b = i.t.node(Node::Bound(2));
                    result = i.t.app(former, b);
                }
                5 => {
                    let other = i.env.name("OtherList");
                    let u = i.t.level(Univ::Param(d.params[0]));
                    let former = i.t.constant(other, &[u]);
                    let b = i.t.node(Node::Bound(2));
                    result = i.t.app(former, b);
                }
                _ => unreachable!(),
            }
            let body = i.t.node(Node::Pi(tail, result));
            let body = i.t.node(Node::Pi(head, body));
            d.ty = i.t.node(Node::Pi(domain, body));
            crate::env::copy_on_write(&mut i.env.decls).insert(cons, Arc::new(d));
            assert!(
                super::validate(&i.t, &i.env, Known::new(&i.env))
                    .unwrap_err()
                    .to_string()
                    .contains("List.cons")
            );
        }
    }

    #[test]
    fn direct_engine_literal_evaluation_requires_the_schema() {
        let mut i = input();
        let string = i.env.name("String");
        let mut d = i.env.get(string).unwrap().clone();
        d.ty = i.t.node(Node::Sort(0));
        crate::env::copy_on_write(&mut i.env.decls).insert(string, Arc::new(d));
        let literal = i.t.node(Node::Str(Arc::new("direct literal".into())));
        let mut en = super::super::Engine::new(
            std::mem::take(&mut i.t),
            None,
            None,
            &i.env,
            super::super::Store::default(),
            vec![],
            false,
            false,
        );
        assert!(
            en.eval_term(literal)
                .unwrap_err()
                .to_string()
                .contains("string literal support signature mismatch: String")
        );
    }

    #[test]
    fn missing_list_and_changed_name_bindings_invalidate_the_certificate() {
        let mut i = input();
        let list = i.env.name("List");
        let saved = Arc::clone(i.env.decls.get(&list).unwrap());
        assert!(crate::env::copy_on_write(&mut i.env.decls).remove(&list));
        assert!(
            super::validate(&i.t, &i.env, Known::new(&i.env))
                .unwrap_err()
                .to_string()
                .contains("missing literal support: List")
        );
        crate::env::copy_on_write(&mut i.env.decls).insert(list, saved);
        let char_ = i.env.name("Char");
        crate::env::copy_on_write(&mut i.env.name_map).insert(Arc::from("String"), char_);
        assert!(super::validate(&i.t, &i.env, Known::new(&i.env)).is_err());
    }

    #[test]
    fn fresh_appends_and_snapshots_retain_the_certificate() {
        let mut i = input();
        let n = i.env.name("unrelated");
        let prop = i.t.node(Node::Sort(0));
        i.declare(Declaration::Axiom {
            signature: Signature {
                name: n,
                params: vec![],
                ty: prop,
            },
            unsafe_: false,
        })
        .unwrap();
        i.flush().unwrap();
        let cache = Arc::clone(&i.env.string_support);
        let snapshot = i.env.snapshot_for_checking();
        assert!(Arc::ptr_eq(&cache, &snapshot.string_support));
        super::validate(&i.t, &snapshot, Known::new(&snapshot)).unwrap();
    }

    #[test]
    fn typed_declarations_validate_literals_in_safe_and_uninterpreted_bodies() {
        for unsafe_ in [false, true] {
            let mut i = input();
            let string = i.env.name("String");
            let prop = i.t.node(Node::Sort(0));
            let mut d = i.env.get(string).unwrap().clone();
            d.ty = prop;
            crate::env::copy_on_write(&mut i.env.decls).insert(string, Arc::new(d));
            let name = i.env.name("badLiteral");
            let value = i.t.node(Node::Str(Arc::new("typed literal".into())));
            let error = i
                .declare(Declaration::Opaque {
                    signature: Signature {
                        name,
                        params: vec![],
                        ty: prop,
                    },
                    value,
                    unsafe_,
                })
                .unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("string literal support signature mismatch: String")
            );
        }
    }
}
