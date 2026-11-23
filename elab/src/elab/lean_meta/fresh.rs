//! Fresh compiler names and core identifiers, using Lean's state references and Nat counters.
use super::*;

const CORE_ID: &str = "Lean.mkFreshId._at_.Lean.mkFreshFVarId._at_._private.Lean.Compiler.LCNF.Internalize.0.Lean.Compiler.LCNF.Internalize.mkNewFVarId.spec_0.spec_0";
const FVAR_ID: &str = "Lean.mkFreshFVarId._at_._private.Lean.Compiler.LCNF.Internalize.0.Lean.Compiler.LCNF.Internalize.mkNewFVarId.spec_0";
const REFRESH: &str = "_private.Lean.Compiler.LCNF.Internalize.0.Lean.Compiler.LCNF.Internalize.refreshBinderName";

fn unique(o: O) -> O {
    if unsafe { is_exclusive(o) } { o } else {
        let copy = unsafe { copy_ctor(o) };
        dec(o); copy
    }
}

fn successor(n: O) -> O {
    if is_scalar(n) && unbx(n) < usize::MAX >> 1 { bx(unbx(n) + 1) }
    else { lean_rt::prims::num::mk_nat(lean_rt::prims::num::big(n) + 1u8) }
}

/// Take ownership as `ST.Prim.Ref.take` does, retaining the other fields on a shared state.
fn take(reference: O) -> O {
    unsafe {
        let slot = cell_val(reference);
        let state = *slot;
        *slot = bx(0);
        unique(state)
    }
}

fn core_id<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    let reference = a[a.len() - 2] as O;
    unsafe {
        let state = take(reference);
        let generator = unique(ctor_get(state, 2));
        let (prefix, index) = (ctor_get(generator, 0), ctor_get(generator, 1));
        inc(prefix); inc(index);
        let name = lean_rt::name::name_node(prefix, index, 2);
        let next = successor(index);
        dec(ctor_get(generator, 1)); ctor_set(generator, 1, next);
        ctor_set(state, 2, generator);
        lean_rt::prims::sys::ref_set(rt, reference, state)?;
        Ok(lean_rt::prims::sys::io_ok(name) as u64)
    }
}

fn binder<C: Core>(rt: &mut Rt<MetaHost<C>>, prefix: O, reference: O) -> lean_rt::interp::R<u64> {
    unsafe {
        let state = take(reference);
        let index = ctor_get(state, 1);
        inc(prefix); inc(index);
        let name = lean_rt::name::name_node(prefix, index, 2);
        let next = successor(index);
        dec(ctor_get(state, 1)); ctor_set(state, 1, next);
        lean_rt::prims::sys::ref_set(rt, reference, state)?;
        Ok(lean_rt::prims::sys::io_ok(name) as u64)
    }
}

fn fresh_binder<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    binder(rt, a[0] as O, a[if a.len() == 3 { 1 } else { 2 }] as O)
}

fn refresh_binder<C: Core>(rt: &mut Rt<MetaHost<C>>, a: &[u64]) -> lean_rt::interp::R<u64> {
    let (name, unique_idents, reference) = if a.len() == 4 { (a[0] as O, a[1], a[2] as O) }
        else { (a[1] as O, a[2], a[5] as O) };
    if !is_scalar(name) && unsafe { tag(name) } == 2 {
        binder(rt, unsafe { ctor_get(name, 0) }, reference)
    } else if unique_idents != 0 { binder(rt, name, reference) }
    else { inc(name); Ok(lean_rt::prims::sys::io_ok(name) as u64) }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over(FVAR_ID, core_id, Own::Borrow);
    for (name, f) in [(CORE_ID, core_id as lean_rt::interp::Prim<MetaHost<C>>),
        ("Lean.Compiler.LCNF.mkFreshBinderName", fresh_binder), (REFRESH, refresh_binder)] {
        rt.over(name, f, Own::Borrow);
        rt.over(&format!("{name}._redArg"), f, Own::Borrow);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn object(fields: &[O]) -> O {
        unsafe {
            let o = alloc_ctor(0, fields.len(), 0);
            for (i, &field) in fields.iter().enumerate() { inc(field); ctor_set(o, i, field); }
            o
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn fresh_names_match_lean_shared_states_and_large_counters() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            set_imports(&["Lean".into()]);
            let mut layer = Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            for (base, native) in [(CORE_ID, core_id as lean_rt::interp::Prim<MetaHost<Native>>),
                (FVAR_ID, core_id), ("Lean.Compiler.LCNF.mkFreshBinderName", fresh_binder), (REFRESH, refresh_binder)] {
                let full = fun(rt, base);
                let reduced = if base == FVAR_ID { full } else { fun(rt, &format!("{base}._redArg")) };
                let functions = if base == FVAR_ID { vec![full] } else { vec![full, reduced] };
                for &f in &functions {
                    rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                    rt.fns[f as usize].host = false;
                }
                for &f in &functions {
                    for large in [false, true] {
                        for shared in [false, true] {
                            for kind in 0..3 {
                                let prefix = mk_name("freshTest");
                                let numbered = lean_rt::name::mk_name_num(mk_name("numbered"), 37);
                                let input = if kind == 2 { numbered } else { prefix };
                                let index = if large { lean_rt::prims::num::mk_nat(num_bigint::BigInt::from(1u8) << 70) } else { bx(41) };
                                let core = matches!(base, CORE_ID | FVAR_ID);
                                let generator = object(&[prefix, index]);
                                let initial = if core {
                                    let mut fields = [bx(0); 9]; fields[2] = generator; object(&fields)
                                } else { object(&[prefix, index]) };
                                let expected_ref = unsafe { alloc_cell(REF, initial, bx(0)) };
                                inc(initial);
                                let actual_ref = unsafe { alloc_cell(REF, initial, bx(0)) };
                                if shared { unsafe {
                                    set_cell_context(expected_ref, ESCAPED_CONTEXT);
                                    set_cell_context(actual_ref, ESCAPED_CONTEXT);
                                } }
                                let mut retained = Vec::new();
                                for _ in 0..4 {
                                    let (expected_before, actual_before) = unsafe { (*cell_val(expected_ref), *cell_val(actual_ref)) };
                                    if shared { inc(expected_before); inc(actual_before); retained.push((expected_before, actual_before)); }
                                    let args = |reference: O| {
                                        if f == reduced && base != FVAR_ID {
                                            if core { vec![reference as u64, 0] }
                                            else if base == REFRESH { vec![input as u64, u64::from(kind != 0), reference as u64, 0] }
                                            else { vec![input as u64, reference as u64, 0] }
                                        } else if core { vec![0, bx(0) as u64, bx(0) as u64, bx(0) as u64, bx(0) as u64, reference as u64, 0] }
                                        else if base == REFRESH { vec![0, input as u64, u64::from(kind != 0), bx(0) as u64, bx(0) as u64, reference as u64, bx(0) as u64, bx(0) as u64, 0] }
                                        else { vec![input as u64, bx(0) as u64, reference as u64, bx(0) as u64, bx(0) as u64, 0] }
                                    };
                                    let expected = rt.call_borrowing(f, &args(expected_ref)).unwrap() as O;
                                    let actual = native(rt, &args(actual_ref)).unwrap() as O;
                                    assert!(unsafe { lean_rt::name::name_eq(Ref::from_raw(ctor_get(actual, 0)), Ref::from_raw(ctor_get(expected, 0))) }, "{base}");
                                    let (mut es, mut actual_state) = unsafe { (*cell_val(expected_ref), *cell_val(actual_ref)) };
                                    if core { es = unsafe { ctor_get(es, 2) }; actual_state = unsafe { ctor_get(actual_state, 2) }; }
                                    assert_eq!(lean_rt::prims::num::big(unsafe { ctor_get(es, 1) }), lean_rt::prims::num::big(unsafe { ctor_get(actual_state, 1) }));
                                    for &(old_expected, old_actual) in &retained {
                                        let old_expected = if core { unsafe { ctor_get(old_expected, 2) } } else { old_expected };
                                        let old_actual = if core { unsafe { ctor_get(old_actual, 2) } } else { old_actual };
                                        assert_eq!(lean_rt::prims::num::big(unsafe { ctor_get(old_expected, 1) }), lean_rt::prims::num::big(unsafe { ctor_get(old_actual, 1) }));
                                    }
                                    dec(expected); dec(actual);
                                }
                                for (a, b) in retained { dec(a); dec(b); }
                                dec(expected_ref); dec(actual_ref); dec(generator); dec(index); dec(prefix); dec(numbered);
                            }
                        }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }
}
