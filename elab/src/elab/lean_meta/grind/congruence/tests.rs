use super::*;
use super::super::super as boundary;

struct Owned(O);
impl Drop for Owned {
    fn drop(&mut self) { dec(self.0); }
}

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
            assert_eq!(congr_hash_of(rt, unsafe { Ref::from_raw(map.0).cast() }, unsafe { Ref::from_raw(lhs.0).cast() }).unwrap(), rt.call_borrowing(hash, &args).unwrap(), "hash {i}");
            for (j, rhs) in expressions.iter().enumerate() {
                let args = [map.0 as u64, lhs.0 as u64, rhs.0 as u64];
                let r = |o: O| unsafe { Ref::from_raw(o) };
                assert_eq!(congr_eq_of(rt, r(map.0).cast(), r(lhs.0).cast(), r(rhs.0).cast()).unwrap() as u64, rt.call_borrowing(equal, &args).unwrap(), "congruence {i} {j}");
            }
        }
    }).unwrap().join().unwrap();
}
