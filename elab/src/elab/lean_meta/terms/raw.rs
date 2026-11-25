//! Untyped helpers of the term primitives that take Lean's arguments as words (`&[u64]`) and read terms by
//! constructor index.
use super::*;
pub(super) use super::super::owned;

/// Lean's constructor of tag `t` on the owned `fields`, then the scalar arguments `scalars`.
pub(super) fn build<C: Core>(rt: &mut Rt<H<C>>, t: usize, fields: impl IntoIterator<Item = Obj>, scalars: &[u64]) -> R<Obj> {
    let f = rt.host.hs.expr_ctor[t];
    let args: smallvec::SmallVec<[u64; 6]> = fields.into_iter().map(|o| o.into_raw() as u64).chain(scalars.iter().copied()).collect();
    owned(rt.call(f, &args))
}

/// An override's owned result, as the IR takes it.
pub(super) fn done<T>(r: Obj<T>) -> R<u64> {
    Ok(r.into_raw() as u64)
}

/// Run the IR of `f` on an override's argument words `args`, which the override borrows: the IR's owned parameters
/// get references of their own.
pub(super) fn original<H: Host>(rt: &mut Rt<H>, f: u32, args: &[u64]) -> R<u64> {
    let params = &rt.fns[f as usize].head.as_ref().expect("IR signature").params;
    let words: smallvec::SmallVec<[u64; 12]> = args.iter().enumerate().map(|(i, &w)| match params.get(i) {
        Some(p) if p.ty.is_obj() && !p.borrow => unsafe { lean_rt::typed::arg(args, i) }.to_owned().into_raw() as u64,
        _ => w,
    }).collect();
    rt.call_ir(f, &words)
}

/// The binder info (or `letE`'s `nonDep`) of a term of `n` object fields, a handle or Lean's object.
pub(super) fn binder_byte<C: Core>(rt: &mut Rt<H<C>>, o: Ref, n: usize) -> R<u64> {
    if o.is_external() { super::super::handles::sproj(rt, o, n, 8) } else { Ok(o.scalar_field::<u8>(n, 8) as u64) }
}

/// The Lean closure `f` applied to `args` (`Rt::apply`, all consumed).
pub(super) fn apply_closure<H: Host>(rt: &mut Rt<H>, f: Obj, args: impl IntoIterator<Item = Obj>) -> R<Obj> {
    rt.apply_obj(f, args)
}

/// `<` on natural numbers.
pub(crate) fn nat_lt(x: Ref, y: Ref) -> bool {
    unsafe { x.cast::<Nat>() }.lt(unsafe { y.cast() })
}

/// The term `o`, which the caller's Lean code passed as one, owned.
pub(super) fn term_obj(o: Obj) -> Obj<lean::Expr> {
    unsafe { o.cast() }
}

/// The term `o`, which the caller's Lean code passed as one.
pub(super) fn term<'a>(o: Ref<'a>) -> E<'a> {
    unsafe { o.cast() }
}
