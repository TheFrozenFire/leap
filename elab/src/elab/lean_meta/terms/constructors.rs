//! Lean's binding constructors, including their computed `Expr.data` fields.
use super::*;
use lean_rt::interp::Own;
use lean_rt::name::mix_hash;

fn binding<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], kind: usize) -> R<u64> {
    let n = if kind == LET { 4 } else { 3 };
    let ty = expr_data(rt, a[1] as O)?;
    let body = expr_data(rt, a[n - 1] as O)?;
    let mut depth = ((ty >> 32) & 255).max((body >> 32) & 255);
    let mut range = (ty >> 44).max((body >> 44).saturating_sub(1));
    let mut flags = ty | body;
    let mut hash = body as u32 as u64;
    if kind == LET {
        let value = expr_data(rt, a[2] as O)?;
        depth = depth.max((value >> 32) & 255);
        range = range.max(value >> 44);
        flags |= value;
        hash = mix_hash(value as u32 as u64, hash);
    }
    depth += 1;
    // The hash uses the depth before `mkData` clamps its stored approximation to 255.
    hash = mix_hash(depth, mix_hash(ty as u32 as u64, hash));
    let data = (hash as u32 as u64) | (depth.min(255) << 32) | (flags & (15 << 40)) | (range << 44);
    unsafe {
        let out = alloc_ctor(kind as u8, n, 9);
        for (i, &arg) in a[..n].iter().enumerate() { ctor_set(out, i, arg as O); }
        *(ctor_scalar(out, n, 0) as *mut u64) = data;
        *ctor_scalar(out, n, 8) = a[n] as u8;
        Ok(out as u64)
    }
}

fn lam<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { binding(rt, a, LAM) }
fn forall<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { binding(rt, a, FORALL) }
fn let_expr<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { binding(rt, a, LET) }

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Lean.Expr.lam._override", lam, Own::Decl);
    rt.over("Lean.Expr.forallE._override", forall, Own::Decl);
    rt.over("Lean.Expr.letE._override", let_expr, Own::Decl);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn binding_constructors_equal_lean_on_objects_and_handles() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let native = elab.m.st().prop();
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            for kind in [LAM, FORALL, LET] {
                let f = rt.host.hs.expr_ctor[kind];
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
            }
            let name = lean_rt::images::mk_name("x");
            let mut terms = Vec::new();
            unsafe {
                for depth in [0, 1, 254, 255] {
                    for range in [0, 1, 2, 1048575] {
                        for flags in [0, 1, 2, 4, 8, 15] {
                            let e = alloc_ctor(0, 1, 8);
                            ctor_set(e, 0, bx(0));
                            *(ctor_scalar(e, 1, 0) as *mut u64) = 0xabcdef01 | (depth << 32) | (flags << 40) | (range << 44);
                            terms.push(e);
                        }
                    }
                }
            }
            terms.push(expr(&mut rt.host, native));
            for (i, &ty) in terms.iter().enumerate() {
                for &body in &terms {
                    let value = terms[(i + 1) % terms.len()];
                    for kind in [LAM, FORALL, LET] {
                        let mut args = vec![name as u64, ty as u64];
                        if kind == LET { args.push(value as u64); }
                        args.extend([body as u64, (i % if kind == LET { 2 } else { 4 }) as u64]);
                        let f = rt.host.hs.expr_ctor[kind];
                        let expected = rt.call_borrowing(f, &args).unwrap() as O;
                        for &arg in &args[..args.len() - 1] { inc(arg as O); }
                        let actual = binding(rt, &args, kind).unwrap() as O;
                        let n = args.len() - 1;
                        unsafe {
                            assert_eq!(tag(actual), tag(expected));
                            assert_eq!(expr_data(rt, actual).unwrap(), expr_data(rt, expected).unwrap(), "kind {kind}, type {i}");
                            assert_eq!(*ctor_scalar(actual, n, 8), *ctor_scalar(expected, n, 8));
                            for j in 0..n { assert_eq!(ctor_get(actual, j), ctor_get(expected, j)); }
                        }
                        dec(actual);
                        dec(expected);
                    }
                }
            }
            for e in terms { dec(e); }
            dec(name);
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
