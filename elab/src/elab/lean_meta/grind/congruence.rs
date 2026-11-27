//! Hashing and equality for the congruence table, in the E-graph named by its key type.
use super::*;
use lean_rt::name::mix_hash;
use lean_rt::views::NameView;

type Term<'a> = Ref<'a, lean::Expr>;

enum Pattern<'a> {
    Forall(Term<'a>, Term<'a>),
    Proof(Term<'a>),
    Decidable(Term<'a>),
    Eq(Term<'a>, Term<'a>),
    Other,
}

/// Components in innermost-first order, as stored in Lean names.
pub(super) fn named(mut name: Ref<lean::Name>, parts: &[&[u8]]) -> bool {
    for part in parts {
        let NameView::Str(component) = name.view() else { return false; };
        if component.str().bytes() != *part { return false; }
        name = component.pre();
    }
    matches!(name.view(), NameView::Anonymous)
}

/// `e` with its annotations removed (`cleanupAnnotations`), borrowed from `e`.
fn cleanup<'a, C: Core>(rt: &mut Rt<H<C>>, e: Term<'a>) -> R<Term<'a>> {
    e.cleanup_annotations(rt)
}

fn pattern<'a, C: Core>(rt: &mut Rt<H<C>>, expr: Term<'a>) -> R<Pattern<'a>> {
    if let ExprView::ForallE(v) = expr.view(rt)? {
        return Ok(Pattern::Forall(v.binder_type(rt)?, v.body(rt)?));
    }
    let mut cursor = cleanup(rt, expr)?;
    let mut args = smallvec::SmallVec::<[Term<'_>; 3]>::new();
    while let ExprView::App(app) = cursor.view(rt)? {
        if args.len() == 3 { return Ok(Pattern::Other); }
        args.push(app.arg(rt)?);
        let f = app.fn_(rt)?;
        cursor = cleanup(rt, f)?;
    }
    let ExprView::Const(v) = cursor.view(rt)? else { return Ok(Pattern::Other); };
    let name = v.decl_name(rt)?;
    match args.as_slice() {
        &[rhs, lhs, _] if named(name, &[b"Eq"]) => Ok(Pattern::Eq(lhs, rhs)),
        &[_, ty] if named(name, &[b"nestedProof", b"Grind", b"Lean"]) => Ok(Pattern::Proof(ty)),
        &[_, ty] if named(name, &[b"nestedDecidable", b"Grind", b"Lean"]) => Ok(Pattern::Decidable(ty)),
        _ => Ok(Pattern::Other),
    }
}

fn fun_cc(map: Ref<nodes::NodeMap>, expr: Term) -> bool {
    nodes::entry(map, expr).is_some_and(|node| node.fun_c_c())
}

lean_rt::prim! {
    fn congr_hash[C: Core](rt: H<C>, map: Ref<nodes::NodeMap>, expr: Obj<lean::Expr>) -> u64 {
        congr_hash_of(rt, map, expr.borrow())
    }
}

fn congr_hash_of<C: Core>(rt: &mut Rt<H<C>>, map: Ref<nodes::NodeMap>, expr: Term) -> R<u64> {
    let hash = |e: Term| nodes::root_hash(map, e);
    Ok(match pattern(rt, expr)? {
        Pattern::Forall(domain, body) => mix_hash(hash(domain), hash(body)),
        Pattern::Proof(p) => hash(p),
        Pattern::Decidable(p) => mix_hash(13, hash(p)),
        Pattern::Eq(lhs, rhs) => {
            let (l, r) = (hash(lhs), hash(rhs));
            mix_hash(l.min(r), l.max(r))
        }
        Pattern::Other => {
            let ExprView::App(app) = expr.view(rt)? else { return Ok(hash(expr)); };
            let mut f = app.fn_(rt)?;
            let mut h = hash(app.arg(rt)?);
            if fun_cc(map, expr) { return Ok(mix_hash(hash(f), h)); }
            while let ExprView::App(app) = f.view(rt)? {
                h = mix_hash(h, hash(app.arg(rt)?));
                f = app.fn_(rt)?;
            }
            mix_hash(h, hash(f))
        }
    })
}

lean_rt::prim! {
    fn congr_eq[C: Core](rt: H<C>, map: Ref<nodes::NodeMap>, lhs: Obj<lean::Expr>, rhs: Obj<lean::Expr>) -> bool {
        congr_eq_of(rt, map, lhs.borrow(), rhs.borrow())
    }
}

fn congr_eq_of<C: Core>(rt: &mut Rt<H<C>>, map: Ref<nodes::NodeMap>, lhs: Term, rhs: Term) -> R<bool> {
    let same = |l: Term, r: Term| nodes::equal_roots(map, l, r);
    let equal = match pattern(rt, lhs)? {
        Pattern::Forall(d, b) => match rhs.view(rt)? {
            ExprView::ForallE(v) => same(d, v.binder_type(rt)?) && same(b, v.body(rt)?),
            _ => false,
        },
        Pattern::Eq(l, r) => matches!(pattern(rt, rhs)?, Pattern::Eq(a, b) if same(l, a) && same(r, b) || same(l, b) && same(r, a)),
        Pattern::Proof(p) => matches!(pattern(rt, rhs)?, Pattern::Proof(q) if same(p, q)),
        Pattern::Decidable(p) => matches!(pattern(rt, rhs)?, Pattern::Decidable(q) if same(p, q)),
        Pattern::Other => {
            let (ExprView::App(mut l), ExprView::App(mut r)) = (lhs.view(rt)?, rhs.view(rt)?) else { return Ok(false); };
            let higher_order = fun_cc(map, lhs);
            if higher_order != fun_cc(map, rhs) { return Ok(false); }
            loop {
                if !same(l.arg(rt)?, r.arg(rt)?) { break false; }
                let (lf, rf) = (l.fn_(rt)?, r.fn_(rt)?);
                if higher_order { break same(lf, rf); }
                match (lf.view(rt)?, rf.view(rt)?) {
                    (ExprView::App(x), ExprView::App(y)) => { l = x; r = y; }
                    (ExprView::App(_), _) | (_, ExprView::App(_)) => break false,
                    _ => break same(lf, rf),
                }
            }
        }
    };
    Ok(equal)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.congrHash", congr_hash::<C>());
    rt.over_typed("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.isCongruent", congr_eq::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super as boundary;
    use boundary::frame::Owned;

    type Native = crate::meta::Meta;
    use super::super::super::handles::tags::{APP, CONST, FORALL};

    fn apply(rt: &mut Rt<H<Native>>, mut head: O, args: &[O], terms: &mut Vec<Owned>) -> O {
        for arg in args {
            head = rt.call_borrowing(rt.host.hs.expr_ctor[APP], &[head as u64, *arg as u64]).unwrap() as O;
            terms.push(Owned(head));
        }
        head
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn congruence_keys_match_ir_on_annotated_and_heterogeneous_classes() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| unsafe {
            boundary::set_imports(&["Lean".into()]);
            let mut layer = boundary::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let name = elab.m.st().names.of("outer");
            let atom = elab.m.st().cnst(name, &[]);
            let outer = elab.m.st().app(atom, atom);
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let [hash, equal] = ["congrHash", "isCongruent"].map(|name| {
                let id = boundary::fun(rt, &format!("_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.{name}"));
                rt.fns[id as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[id as usize].host = false;
                id
            });
            let mut expressions = Vec::new();
            let [eq, proof, decidable, fun, a, b, c, out_param, auto_param] =
                ["Eq", "Lean.Grind.nestedProof", "Lean.Grind.nestedDecidable", "f", "a", "b", "c", "outParam", "autoParam"].map(|name| {
                    let name = lean_rt::images::mk_name(name);
                    let term = rt.call(rt.host.hs.expr_ctor[CONST], &[name as u64, bx(0) as u64]).unwrap() as O;
                    expressions.push(Owned(term));
                    term
                });
            let outer = boundary::handles::expr(&mut rt.host, outer).into_raw();
            expressions.push(Owned(outer));
            for head in [eq, proof, decidable, fun, outer] {
                for args in [[a, b, c], [a, c, b], [b, b, a]] {
                    let term = apply(rt, head, &args, &mut expressions);
                    apply(rt, term, &[b], &mut expressions);
                    let meta = rt.call_borrowing(rt.host.hs.expr_ctor[10], &[bx(0) as u64, term as u64]).unwrap() as O;
                    expressions.push(Owned(meta));
                    apply(rt, out_param, &[term], &mut expressions);
                    apply(rt, auto_param, &[term, c], &mut expressions);
                }
            }
            let meta_eq = rt.call_borrowing(rt.host.hs.expr_ctor[10], &[bx(0) as u64, eq as u64]).unwrap() as O;
            expressions.push(Owned(meta_eq));
            apply(rt, meta_eq, &[a, b, c], &mut expressions);
            let binder = rt.call_borrowing(rt.host.hs.expr_ctor[FORALL], &[bx(0) as u64, a as u64, b as u64, 0]).unwrap() as O;
            expressions.push(Owned(binder));
            let init = boundary::fun(rt, "Lean.Meta.Grind.instInhabitedENode");
            let prototype = Owned(rt.call(init, &[]).unwrap() as O);
            let empty = alloc_ctor(0, 1, 0);
            ctor_set(empty, 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
            let mut map = empty;
            for (i, e) in expressions.iter().enumerate() {
                if i % 4 == 0 { continue; }
                let n = copy_ctor(prototype.0);
                let root = if i % 3 == 0 { a } else { e.0 };
                dec(ctor_get(n, 2)); inc(root); ctor_set(n, 2, root);
                *ctor_scalar(n, 12, 5) = (i % 5 == 0) as u8;
                inc(e.0);
                map = nodes::insert_entry(Obj::from_raw(map).cast(), Obj::from_raw(e.0).cast(), Obj::from_raw(n).cast()).into_raw();
            }
            let map = Owned(map);
            for (i, lhs) in expressions.iter().enumerate() {
                let args = [map.0 as u64, lhs.0 as u64];
                assert_eq!(congr_hash_of(rt, unsafe { Ref::from_raw(map.0) }, unsafe { Ref::from_raw(lhs.0).cast() }).unwrap(), rt.call_borrowing(hash, &args).unwrap(), "hash {i}");
                for (j, rhs) in expressions.iter().enumerate() {
                    let args = [map.0 as u64, lhs.0 as u64, rhs.0 as u64];
                    let r = |o: O| unsafe { Ref::from_raw(o) };
                    assert_eq!(congr_eq_of(rt, r(map.0), r(lhs.0).cast(), r(rhs.0).cast()).unwrap() as u64, rt.call_borrowing(equal, &args).unwrap(), "congruence {i} {j}");
                }
            }
        }).unwrap().join().unwrap();
    }
}
