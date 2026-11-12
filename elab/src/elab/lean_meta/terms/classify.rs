//! Lean's approximate proposition and proof classifiers, on immutable expression spines.
use super::*;
use lean_rt::interp::Own;

fn answer(value: usize) -> R<u64> {
    Ok(lean_rt::prims::sys::io_ok(bx(value)) as u64)
}

fn original<C: Core>(rt: &mut Rt<H<C>>, f: u32, args: &[u64]) -> R<u64> {
    for (p, &a) in rt.fns[f as usize].head.as_ref().expect("IR signature").params.iter().zip(args) {
        if p.ty.is_obj() && !p.borrow { inc(a as O); }
    }
    rt.call_ir(f, args)
}

fn quick<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let f = rt.current();
    let mut e = args[0] as O;
    loop {
        match tag_of(rt, e)? {
            BVAR | PROJ => return answer(2),
            SORT | 9 => return answer(0),
            LAM if !PROOF => return answer(0),
            FORALL if PROOF => return answer(0),
            LAM | FORALL => e = field(rt, e, 2)?,
            LET => e = field(rt, e, 3)?,
            MDATA => e = field(rt, e, 1)?,
            _ => {
                let mut a = [0; 6];
                a.copy_from_slice(args);
                a[0] = e as u64;
                return original(rt, f, &a);
            }
        }
    }
}

fn quick_app<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let f = rt.current();
    if !is_scalar(args[1] as O) { return original(rt, f, args); }
    let (mut e, mut n) = (args[0] as O, unbx(args[1] as O));
    loop {
        match tag_of(rt, e)? {
            APP if n < usize::MAX >> 1 => { e = field(rt, e, 0)?; n += 1; }
            MDATA => e = field(rt, e, 1)?,
            LET => e = field(rt, e, 3)?,
            LAM if n != 0 => { e = field(rt, e, 2)?; n -= 1; }
            LAM if !PROOF => return answer(0),
            CONST | FVAR | MVAR | LAM | APP => {
                let mut a = [0; 7];
                a.copy_from_slice(args);
                a[0] = e as u64;
                a[1] = bx(n) as u64;
                return original(rt, f, &a);
            }
            _ => return answer(2),
        }
    }
}

fn always_zero<C: Core>(rt: &mut Rt<H<C>>, u: O) -> R<bool> {
    if is_scalar(u) { return Ok(true); }
    Ok(match tag_of(rt, u)? {
        0 => true,
        2 => {
            let a = field(rt, u, 0)?;
            let b = field(rt, u, 1)?;
            always_zero(rt, a)? && always_zero(rt, b)?
        }
        3 => { let b = field(rt, u, 1)?; always_zero(rt, b)? }
        _ => false,
    })
}

fn arrow_prop<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let f = rt.current();
    if !is_scalar(args[1] as O) { return original(rt, f, args); }
    let (mut e, mut n) = (args[0] as O, unbx(args[1] as O));
    loop {
        match tag_of(rt, e)? {
            SORT if n == 0 => {
                let u = field(rt, e, 0)?;
                let data = if is_scalar(u) { 0 }
                    else if unsafe { tag(u) } == EXTERNAL { super::super::handles::level_data(rt, u)? }
                    else { unsafe { *(ctor_scalar(u, ctor_num_objs(u), 0) as *const u64) } };
                if data & (1 << 32) == 0 { return answer(usize::from(always_zero(rt, u)?)); }
                let mut a = [0; 7];
                a.copy_from_slice(args);
                a[0] = e as u64; a[1] = bx(0) as u64;
                return original(rt, f, &a);
            }
            FORALL if n == 0 => return answer(0),
            FORALL => { e = field(rt, e, 2)?; n -= 1; }
            LET => e = field(rt, e, 3)?,
            MDATA => e = field(rt, e, 1)?,
            _ => return answer(2),
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Lean.Meta.isPropQuick", quick::<C, false>, Own::Borrow);
    rt.over("Lean.Meta.isProofQuick", quick::<C, true>, Own::Borrow);
    rt.over("_private.Lean.Meta.InferType.0.Lean.Meta.isPropQuickApp", quick_app::<C, false>, Own::Borrow);
    rt.over("_private.Lean.Meta.InferType.0.Lean.Meta.isProofQuickApp", quick_app::<C, true>, Own::Borrow);
    rt.over("_private.Lean.Meta.InferType.0.Lean.Meta.isArrowProp", arrow_prop, Own::Borrow);
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::interp::{Kind, Prim};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn classifiers_match_lean_on_binder_spines_and_universe_shapes() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let natives: &[(&str, Prim<H<Native>>, usize)] = &[
                ("Lean.Meta.isPropQuick", quick::<Native, false>, 6),
                ("Lean.Meta.isProofQuick", quick::<Native, true>, 6),
                ("_private.Lean.Meta.InferType.0.Lean.Meta.isPropQuickApp", quick_app::<Native, false>, 7),
                ("_private.Lean.Meta.InferType.0.Lean.Meta.isProofQuickApp", quick_app::<Native, true>, 7),
                ("_private.Lean.Meta.InferType.0.Lean.Meta.isArrowProp", arrow_prop, 7),
            ];
            let functions: Vec<_> = natives.iter().map(|&(name, native, n)| {
                let f = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == name).unwrap() as u32;
                assert_eq!(rt.arity(f), Some(n));
                (f, native, n)
            }).collect();
            let name = lean_rt::images::mk_name("a");
            let param = rt.call_borrowing(rt.host.hs.level_ctor[4], &[name as u64]).unwrap() as O;
            let one = rt.call_borrowing(rt.host.hs.level_ctor[1], &[bx(0) as u64]).unwrap() as O;
            let mut levels = vec![bx(0), param, one];
            for tag in [2, 3] {
                for a in [bx(0), param, one] {
                    for b in [bx(0), param, one] {
                        levels.push(rt.call_borrowing(rt.host.hs.level_ctor[tag], &[a as u64, b as u64]).unwrap() as O);
                    }
                }
            }
            let mut pool = vec![mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 1).unwrap()];
            for &u in &levels {
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[SORT], &[u as u64]).unwrap() as O);
            }
            for u in [crate::level::LevelStore::ZERO] {
                let handle = super::super::super::handles::level(&mut rt.host, u);
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[SORT], &[handle as u64]).unwrap() as O);
            }
            let ty = pool[2];
            for _ in 0..2 {
                let old = pool.clone();
                for e in old {
                    for t in [APP, LAM, FORALL, LET, MDATA, PROJ] {
                        let args = match t {
                            APP => vec![e as u64, ty as u64],
                            LAM | FORALL => vec![name as u64, ty as u64, e as u64, 0],
                            LET => vec![name as u64, ty as u64, ty as u64, e as u64, 0],
                            MDATA => vec![bx(0) as u64, e as u64],
                            _ => vec![name as u64, bx(0) as u64, e as u64],
                        };
                        pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[t], &args).unwrap() as O);
                    }
                }
            }
            let big = lean_rt::prims::num::mk_nat_u64(u64::MAX);
            let meta_state = unsafe {
                let state = alloc_ctor(0, 5, 0);
                for i in 0..5 { ctor_set(state, i, bx(0)); }
                alloc_cell(REF, state, bx(0))
            };
            for &(f, _, n) in &functions {
                for &e in &pool {
                    for arity in [bx(0), bx(1), bx(2), bx(3), bx(usize::MAX >> 1), big] {
                        let mut args = vec![e as u64];
                        if n == 7 { args.push(arity as u64); }
                        args.extend([bx(0) as u64, meta_state as u64, bx(0) as u64, bx(0) as u64, 0]);
                        for &(g, _, _) in &functions { rt.fns[g as usize].kind = Kind::Ir; rt.fns[g as usize].host = false; }
                        let expected = rt.call_borrowing(f, &args).unwrap() as O;
                        for &(g, native, _) in &functions { rt.fns[g as usize].kind = Kind::Prim(native, Own::Borrow); rt.fns[g as usize].host = true; }
                        let actual = rt.call_borrowing(f, &args).unwrap() as O;
                        unsafe {
                            assert_eq!(tag(actual), 0);
                            assert_eq!(ctor_get(actual, 0), ctor_get(expected, 0));
                        }
                        dec(actual); dec(expected);
                        if n == 6 { break; }
                    }
                }
            }
            for e in pool { dec(e); }
            for u in levels { dec(u); }
            dec(name); dec(big); dec(meta_state);
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
