//! Hashing and equality for the congruence table, in the E-graph named by its key type.
use super::*;
use lean_rt::name::mix_hash;
use terms::{field, tag_of};

const CONST: usize = 4;
const APP: usize = 5;
const FORALL: usize = 7;

enum Pattern<'a> {
    Forall(Ref<'a>, Ref<'a>),
    Proof(Ref<'a>),
    Decidable(Ref<'a>),
    Eq(Ref<'a>, Ref<'a>),
    Other,
}

/// Components in innermost-first order, as stored in Lean names.
pub(super) fn named(mut name: Ref, parts: &[&[u8]]) -> bool {
    for part in parts {
        if name.is_scalar() || name.tag() != 1 || name.field(1).bytes() != *part { return false; }
        name = name.field(0);
    }
    name.same(Ref::scalar(0))
}

/// `e` with its annotations removed (`cleanupAnnotations`), borrowed from `e`.
fn cleanup<'a, C: Core>(rt: &mut Rt<H<C>>, e: Ref<'a>) -> R<Ref<'a>> {
    rt.cleanup_annotations_borrowed(e.raw()).map(|o| unsafe { Ref::from_raw(o) })
}

fn pattern<'a, C: Core>(rt: &mut Rt<H<C>>, expr: Ref<'a>) -> R<Pattern<'a>> {
    if tag_of(rt, expr)? == FORALL {
        return Ok(Pattern::Forall(field(rt, expr, 1)?, field(rt, expr, 2)?));
    }
    let mut cursor = cleanup(rt, expr)?;
    let mut args = [Ref::scalar(0); 3];
    let mut n = 0;
    while tag_of(rt, cursor)? == APP {
        if n == args.len() { return Ok(Pattern::Other); }
        args[n] = field(rt, cursor, 1)?;
        let f = field(rt, cursor, 0)?;
        cursor = cleanup(rt, f)?;
        n += 1;
    }
    if tag_of(rt, cursor)? != CONST { return Ok(Pattern::Other); }
    let name = field(rt, cursor, 0)?;
    if n == 3 && named(name, &[b"Eq"]) { return Ok(Pattern::Eq(args[1], args[0])); }
    if n == 2 {
        if named(name, &[b"nestedProof", b"Grind", b"Lean"]) { return Ok(Pattern::Proof(args[1])); }
        if named(name, &[b"nestedDecidable", b"Grind", b"Lean"]) { return Ok(Pattern::Decidable(args[1])); }
    }
    Ok(Pattern::Other)
}

fn fun_cc(map: Ref, expr: Ref) -> bool {
    nodes::entry(map.raw(), expr.raw()).is_some_and(|n| unsafe { *ctor_scalar(n, 12, 5) != 0 })
}

lean_rt::prim! {
    fn congr_hash[C: Core](rt: H<C>, map: Ref, expr: Obj) -> u64 {
        congr_hash_of(rt, map, expr.borrow())
    }
}

fn congr_hash_of<C: Core>(rt: &mut Rt<H<C>>, map: Ref, expr: Ref) -> R<u64> {
    let hash = |e: Ref| nodes::root_hash(map.raw(), e.raw());
    Ok(match pattern(rt, expr)? {
        Pattern::Forall(domain, body) => mix_hash(hash(domain), hash(body)),
        Pattern::Proof(p) => hash(p),
        Pattern::Decidable(p) => mix_hash(13, hash(p)),
        Pattern::Eq(lhs, rhs) => {
            let (l, r) = (hash(lhs), hash(rhs));
            mix_hash(l.min(r), l.max(r))
        }
        Pattern::Other if tag_of(rt, expr)? == APP => {
            let mut f = field(rt, expr, 0)?;
            let mut h = hash(field(rt, expr, 1)?);
            if fun_cc(map, expr) { return Ok(mix_hash(hash(f), h)); }
            while tag_of(rt, f)? == APP {
                h = mix_hash(h, hash(field(rt, f, 1)?));
                f = field(rt, f, 0)?;
            }
            mix_hash(h, hash(f))
        }
        Pattern::Other => hash(expr),
    })
}

lean_rt::prim! {
    fn congr_eq[C: Core](rt: H<C>, map: Ref, lhs: Obj, rhs: Obj) -> bool {
        congr_eq_of(rt, map, lhs.borrow(), rhs.borrow())
    }
}

fn congr_eq_of<C: Core>(rt: &mut Rt<H<C>>, map: Ref, lhs: Ref, rhs: Ref) -> R<bool> {
    let same = |l: Ref, r: Ref| nodes::equal_roots(map.raw(), l.raw(), r.raw());
    let equal = match pattern(rt, lhs)? {
        Pattern::Forall(d, b) => tag_of(rt, rhs)? == FORALL && same(d, field(rt, rhs, 1)?) && same(b, field(rt, rhs, 2)?),
        Pattern::Eq(l, r) => matches!(pattern(rt, rhs)?, Pattern::Eq(a, b) if same(l, a) && same(r, b) || same(l, b) && same(r, a)),
        Pattern::Proof(p) => matches!(pattern(rt, rhs)?, Pattern::Proof(q) if same(p, q)),
        Pattern::Decidable(p) => matches!(pattern(rt, rhs)?, Pattern::Decidable(q) if same(p, q)),
        Pattern::Other => {
            if tag_of(rt, lhs)? != APP || tag_of(rt, rhs)? != APP { return Ok(false); }
            let higher_order = fun_cc(map, lhs);
            if higher_order != fun_cc(map, rhs) { return Ok(false); }
            let (mut l, mut r) = (lhs, rhs);
            loop {
                if !same(field(rt, l, 1)?, field(rt, r, 1)?) { break false; }
                l = field(rt, l, 0)?;
                r = field(rt, r, 0)?;
                if higher_order { break same(l, r); }
                match (tag_of(rt, l)? == APP, tag_of(rt, r)? == APP) {
                    (true, true) => (),
                    (false, false) => break same(l, r),
                    _ => break false,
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
                map = nodes::insert_entry(map, e.0, n).unwrap();
            }
            let map = Owned(map);
            for (i, lhs) in expressions.iter().enumerate() {
                let args = [map.0 as u64, lhs.0 as u64];
                assert_eq!(congr_hash_of(rt, unsafe { Ref::from_raw(map.0) }, unsafe { Ref::from_raw(lhs.0) }).unwrap(), rt.call_borrowing(hash, &args).unwrap(), "hash {i}");
                for (j, rhs) in expressions.iter().enumerate() {
                    let args = [map.0 as u64, lhs.0 as u64, rhs.0 as u64];
                    let r = |o: O| unsafe { Ref::from_raw(o) };
                    assert_eq!(congr_eq_of(rt, r(map.0), r(lhs.0), r(rhs.0)).unwrap() as u64, rt.call_borrowing(equal, &args).unwrap(), "congruence {i} {j}");
                }
            }
        }).unwrap().join().unwrap();
    }
}
