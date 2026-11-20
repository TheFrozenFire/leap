//! Application-spine array construction through Lean's expression views.
use super::*;
use super::super::env::State;
use lean_rt::interp::Own;
use num_traits::{ToPrimitive, Zero};

fn arguments<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], bounded: bool) -> R<u64> {
    let mut e = State(a[0] as O);
    let mut array = State(a[1] as O);
    let index = State(a[2] as O);
    let mut small = is_scalar(index.0).then(|| unbx(index.0));
    let mut big = if small.is_none() { lean_rt::prims::num::big(index.0) } else { Default::default() };
    loop {
        if bounded && small.map_or_else(|| big.is_zero(), |n| n == 0) { break; }
        if tag_of(rt, e.0)? != APP { break; }
        let f = field(rt, e.0, 0)?;
        let value = State(field(rt, e.0, 1)?);
        inc(f); inc(value.0);
        e = State(f);
        if bounded {
            if let Some(n) = &mut small { *n -= 1; } else { big -= 1; }
        }
        let i = small.or_else(|| big.to_usize());
        if let Some(i) = i && i < unsafe { array_size(array.0) } {
            unsafe {
                array.0 = lean_rt::prims::array::exclusive(array.0, 0);
                let slot = array_data(array.0).add(i);
                dec(*slot);
                *slot = value.0;
            }
            std::mem::forget(value);
        }
        if !bounded {
            if let Some(n) = &mut small { *n = n.saturating_sub(1); }
            else if !big.is_zero() { big -= 1; }
        }
    }
    let result = array.0 as u64;
    std::mem::forget(array);
    Ok(result)
}

fn reversed<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let mut e = State(a[0] as O);
    let mut array = State(a[1] as O);
    while tag_of(rt, e.0)? == APP {
        let f = field(rt, e.0, 0)?;
        let value = field(rt, e.0, 1)?;
        inc(f); inc(value);
        e = State(f);
        unsafe {
            array.0 = lean_rt::prims::array::exclusive(array.0, 1);
            let n = array_size(array.0);
            *array_data(array.0).add(n) = value;
            set_array_size(array.0, n + 1);
        }
    }
    let result = array.0 as u64;
    std::mem::forget(array);
    Ok(result)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("_private.Lean.Expr.0.Lean.Expr.getAppArgsAux", |rt, a| arguments(rt, a, false), Own::Decl);
    rt.over("_private.Lean.Expr.0.Lean.Expr.getBoundedAppArgsAux", |rt, a| arguments(rt, a, true), Own::Decl);
    rt.over("_private.Lean.Expr.0.Lean.Expr.getAppRevArgsAux", reversed, Own::Decl);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn application_arrays_match_lean_for_partial_spines_and_shared_arrays() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            crate::elab::lean_meta::set_imports(&["Lean".into()]);
            let mut layer = crate::elab::lean_meta::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let functions = ["getAppArgsAux", "getBoundedAppArgsAux", "getAppRevArgsAux"]
                .map(|name| crate::elab::lean_meta::fun(rt, &format!("_private.Lean.Expr.0.Lean.Expr.{name}")));
            let mut nodes = vec![build(rt, BVAR, &[bx(0) as u64]).unwrap()];
            for n in 0..8 {
                let f = *nodes.last().unwrap();
                let arg = build(rt, BVAR, &[bx(n + 1) as u64]).unwrap();
                inc(f);
                nodes.push(build(rt, APP, &[f as u64, arg as u64]).unwrap());
                if n == 3 {
                    let e = *nodes.last().unwrap(); inc(e);
                    nodes.push(build(rt, MDATA, &[bx(0) as u64, e as u64]).unwrap());
                }
            }
            let mut native = elab.m.st.bvar(0);
            nodes.push(crate::elab::lean_meta::handles::expr(&mut rt.host, native).into_raw());
            for n in 0..8 {
                let argument = elab.m.st.bvar(n + 1);
                native = elab.m.st.app(native, argument);
                nodes.push(crate::elab::lean_meta::handles::expr(&mut rt.host, native).into_raw());
            }
            let huge = lean_rt::prims::num::mk_nat(num_bigint::BigInt::from(1u8) << 100);
            let indices: Vec<_> = (0..12).map(bx).chain([huge]).collect();
            for &e in &nodes {
                for len in [0, 1, 4, 12] {
                    let values: Vec<_> = (0..len).map(|i| { let e = nodes[i % nodes.len()]; inc(e); e }).collect();
                    let original = State(lean_rt::prims::array::mk_array(&values));
                    for (i, shared) in indices.iter().copied().flat_map(|i| [(i, false), (i, true)]) {
                        for (k, &f) in functions.iter().enumerate() {
                            let args = [e as u64, original.0 as u64, i as u64];
                            let args = &args[..if k == 2 { 2 } else { 3 }];
                            for &v in args { inc(v as O); }
                            let expected = State(rt.call_ir(f, args).unwrap() as O);
                            let mut actual_args = args.to_vec();
                            inc(e);
                            if k != 2 { inc(i); }
                            if shared { inc(original.0); }
                            else {
                                for &value in &values { inc(value); }
                                actual_args[1] = lean_rt::prims::array::mk_array(&values) as u64;
                            }
                            let actual = State(if k == 2 { reversed(rt, &actual_args) } else { arguments(rt, &actual_args, k == 1) }.unwrap() as O);
                            unsafe {
                                assert_eq!(array_size(actual.0), array_size(expected.0));
                                for j in 0..array_size(actual.0) {
                                    assert_eq!(array_get(actual.0, j), array_get(expected.0, j), "helper {k}, index {i:?}, len {len}");
                                }
                                for (j, &value) in values.iter().enumerate() { assert_eq!(array_get(original.0, j), value); }
                            }
                        }
                    }
                }
            }
            dec(huge);
            for e in nodes { dec(e); }
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
