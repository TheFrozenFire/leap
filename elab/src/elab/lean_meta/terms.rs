//! Lean's C++ term primitives on Lean objects (`kernel/instantiate.cpp`, `abstract.cpp`), for terms that
//! mention free variables or metavariables Lean code made and the engine does not know yet. Nodes are rebuilt
//! with Lean's constructors (`Lean.Expr.app._override`, ...), so their `data` is Lean's; subterms may be
//! handles, read through the same views as the interpreter's `case` and `proj`.
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, owned};
use super::handles::{expr, expr_data, known_expr, sproj};
use crate::core::Core;
use lean_rt::interp::{Host, R, Rt};
use lean_rt::name::name_eq;
use lean_rt::obj::*;
use rustc_hash::{FxHashMap, FxHashSet};

mod levels;
pub(super) mod constructors;
mod queries;
mod trees;
mod sharing;
mod normalize;
pub(super) mod transform;
mod classify;
mod mark;
mod apps;
pub(super) mod debug;

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    levels::register(rt);
    constructors::register(rt);
    queries::register(rt);
    trees::register(rt);
    sharing::register(rt);
    normalize::register(rt);
    transform::register(rt);
    classify::register(rt);
    mark::register(rt);
    apps::register(rt);
}

type H<C> = MetaHost<C>;

const BVAR: usize = 0;
const FVAR: usize = 1;
const MVAR: usize = 2;
const SORT: usize = 3;
const CONST: usize = 4;
const APP: usize = 5;
const LAM: usize = 6;
const FORALL: usize = 7;
const LET: usize = 8;
const MDATA: usize = 10;
const PROJ: usize = 11;

/// The constructor index of a boxed scalar, an object or a handle (the interpreter's `case`).
pub fn tag_of<H: Host>(rt: &mut Rt<H>, o: Ref) -> R<usize> {
    if o.is_scalar() { return Ok(o.unbox()); }
    if o.is_external() { H::ext_tag(rt, o.raw()) } else { Ok(o.tag() as usize) }
}
/// Field `i` of a constructor or a handle (the interpreter's `proj`), borrowed as long as `o`.
pub fn field<'a, H: Host>(rt: &mut Rt<H>, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
    if o.is_external() { H::ext_proj(rt, o.raw(), i).map(|f| unsafe { Ref::from_raw(f) }) } else { Ok(o.field(i)) }
}
fn binder_byte<C: Core>(rt: &mut Rt<H<C>>, o: Ref, n: usize) -> R<u64> {
    if o.is_external() { sproj(rt, o, n, 8) } else { Ok(o.scalar_field::<u8>(n, 8) as u64) }
}

fn has_fvar<C: Core>(rt: &mut Rt<H<C>>, o: Ref) -> R<bool> {
    Ok((super::handles::expr_flags(rt, o)? >> 40) & 1 == 1)
}
fn has_mvar<C: Core>(rt: &mut Rt<H<C>>, o: Ref) -> R<bool> {
    Ok((super::handles::expr_flags(rt, o)? >> 41) & 1 == 1)
}

/// Lean's constructor of tag `t` on the owned `fields`, then the scalar arguments `scalars`.
fn build<C: Core>(rt: &mut Rt<H<C>>, t: usize, fields: impl IntoIterator<Item = Obj>, scalars: &[u64]) -> R<Obj> {
    let f = rt.host.hs.expr_ctor[t];
    let args: smallvec::SmallVec<[u64; 6]> = fields.into_iter().map(|o| o.into_raw() as u64).chain(scalars.iter().copied()).collect();
    owned(rt.call(f, &args))
}
pub fn mk_bvar<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<Obj> {
    build(rt, BVAR, [Obj::scalar(i)], &[])
}

/// The Lean closure `f` applied to `args` (`Rt::apply`, all consumed).
fn apply_closure<H: Host>(rt: &mut Rt<H>, f: Obj, args: impl IntoIterator<Item = Obj>) -> R<Obj> {
    let args: smallvec::SmallVec<[O; 2]> = args.into_iter().map(Obj::into_raw).collect();
    owned(rt.apply(f.into_raw(), &args).map(|o| o as u64))
}

/// An override's owned result, as the IR takes it.
fn done(r: Obj) -> R<u64> {
    Ok(r.into_raw() as u64)
}

/// `EST.Out.ok v` (`v` consumed).
fn io_ok(v: Obj) -> Obj {
    unsafe { Obj::from_raw(lean_rt::prims::sys::io_ok(v.into_raw())) }
}

/// Run the IR of `f` on an override's argument words `args`, which the override borrows: the IR's owned parameters
/// get references of their own.
fn original<H: Host>(rt: &mut Rt<H>, f: u32, args: &[u64]) -> R<u64> {
    let params = &rt.fns[f as usize].head.as_ref().expect("IR signature").params;
    let words: smallvec::SmallVec<[u64; 12]> = args.iter().enumerate().map(|(i, &w)| match params.get(i) {
        Some(p) if p.ty.is_obj() && !p.borrow => unsafe { lean_rt::typed::arg(args, i) }.to_owned().into_raw() as u64,
        _ => w,
    }).collect();
    rt.call_ir(f, &words)
}

/// A replacement callback: a subterm and its binder depth, and the replacement or `None` to visit its children.
type Replace<'f, C> = dyn FnMut(&mut Rt<H<C>>, Ref, u32) -> R<Option<Obj>> + 'f;

/// `replace`: the term with `f`'s replacements, `f` seeing each subterm and its binder depth.
fn replace<C: Core>(rt: &mut Rt<H<C>>, e: Ref, f: &mut Replace<C>) -> R<Obj> {
    let mut cache: FxHashMap<(usize, u32), Obj> = FxHashMap::default();
    go(rt, e, 0, f, &mut cache)
}

fn go<C: Core>(rt: &mut Rt<H<C>>, e: Ref, off: u32, f: &mut Replace<C>, cache: &mut FxHashMap<(usize, u32), Obj>) -> R<Obj> {
    let shared = e.is_shared();
    if shared && let Some(r) = cache.get(&(e.addr(), off)) {
        return Ok(r.clone());
    }
    let r = match f(rt, e, off)? {
        Some(r) => r,
        None => {
            let t = tag_of(rt, e)?;
            let own = |rt: &mut Rt<H<C>>, i: usize| -> R<Obj> { Ok(field(rt, e, i)?.to_owned()) };
            match t {
                APP => {
                    let (x, y) = (field(rt, e, 0)?, field(rt, e, 1)?);
                    let a = go(rt, x, off, f, cache)?;
                    let b = go(rt, y, off, f, cache)?;
                    if a.borrow().same(x) && b.borrow().same(y) { drop((a, b)); e.to_owned() }
                    else { build(rt, APP, [a, b], &[])? }
                }
                LAM | FORALL => {
                    let (x, y) = (field(rt, e, 1)?, field(rt, e, 2)?);
                    let ty = go(rt, x, off, f, cache)?;
                    let b = go(rt, y, off + 1, f, cache)?;
                    if ty.borrow().same(x) && b.borrow().same(y) { drop((ty, b)); e.to_owned() }
                    else {
                        let n = own(rt, 0)?;
                        let bi = binder_byte(rt, e, 3)?;
                        build(rt, t, [n, ty, b], &[bi])?
                    }
                }
                LET => {
                    let (x, y, z) = (field(rt, e, 1)?, field(rt, e, 2)?, field(rt, e, 3)?);
                    let ty = go(rt, x, off, f, cache)?;
                    let v = go(rt, y, off, f, cache)?;
                    let b = go(rt, z, off + 1, f, cache)?;
                    if ty.borrow().same(x) && v.borrow().same(y) && b.borrow().same(z) { drop((ty, v, b)); e.to_owned() }
                    else {
                        let n = own(rt, 0)?;
                        let nd = binder_byte(rt, e, 4)?;
                        build(rt, LET, [n, ty, v, b], &[nd])?
                    }
                }
                MDATA => {
                    let old = field(rt, e, 1)?;
                    let x = go(rt, old, off, f, cache)?;
                    if x.borrow().same(old) { drop(x); e.to_owned() }
                    else { let d = own(rt, 0)?; build(rt, MDATA, [d, x], &[])? }
                }
                PROJ => {
                    let old = field(rt, e, 2)?;
                    let x = go(rt, old, off, f, cache)?;
                    if x.borrow().same(old) { drop(x); e.to_owned() }
                    else { let s = own(rt, 0)?; let i = own(rt, 1)?; build(rt, PROJ, [s, i, x], &[])? }
                }
                _ => e.to_owned(),
            }
        }
    };
    if shared {
        cache.insert((e.addr(), off), r.clone());
    }
    Ok(r)
}

fn keep(e: Ref) -> R<Option<Obj>> {
    Ok(Some(e.to_owned()))
}


/// `f a₁ … aₙ`.
fn apply<C: Core>(rt: &mut Rt<H<C>>, mut f: Obj, args: &[Ref]) -> R<Obj> {
    for &a in args {
        f = build(rt, APP, [f, a.to_owned()], &[])?;
    }
    Ok(f)
}


/// `abstract e xs`: occurrences of the free variables or metavariables `xs[i]` become loose bound variables,
/// `xs[n - 1]` the innermost.
pub fn abstract_<C: Core>(rt: &mut Rt<H<C>>, e: Ref, xs: &[Ref]) -> R<Obj> {
    if !has_fvar(rt, e)? && !has_mvar(rt, e)? {
        return Ok(e.to_owned());
    }
    let mut keys = Vec::new();
    for &x in xs {
        let t = tag_of(rt, x)?;
        keys.push((t, if t == FVAR || t == MVAR { field(rt, x, 0)? } else { Ref::scalar(0) }));
    }
    let n = xs.len();
    replace(rt, e, &mut |rt, m, off| {
        if !has_fvar(rt, m)? && !has_mvar(rt, m)? {
            return keep(m);
        }
        let t = tag_of(rt, m)?;
        if t == FVAR || t == MVAR {
            let id = field(rt, m, 0)?;
            for i in (0..n).rev() {
                if keys[i].0 == t && name_eq(keys[i].1, id) {
                    return Ok(Some(mk_bvar(rt, off as usize + n - i - 1)?));
                }
            }
        }
        Ok(None)
    })
}


/// The tag and fields of a level (scalar `zero`, handle or Lean's object).
fn level_view<'a, C: Core>(rt: &mut Rt<H<C>>, l: Ref<'a>) -> R<(usize, smallvec::SmallVec<[Ref<'a>; 2]>)> {
    if l.is_scalar() {
        return Ok((0, smallvec::SmallVec::new()));
    }
    let t = tag_of(rt, l)?;
    let n = [0, 1, 2, 2, 1, 1][t];
    let mut v = smallvec::SmallVec::new();
    for i in 0..n {
        v.push(field(rt, l, i)?);
    }
    Ok((t, v))
}
pub fn level_eq<C: Core>(rt: &mut Rt<H<C>>, a: Ref, b: Ref) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    let (ta, fa) = level_view(rt, a)?;
    let (tb, fb) = level_view(rt, b)?;
    if ta != tb {
        return Ok(false);
    }
    if ta >= 4 {
        return Ok(name_eq(fa[0], fb[0]));
    }
    for (x, y) in fa.into_iter().zip(fb) {
        if !level_eq(rt, x, y)? {
            return Ok(false);
        }
    }
    Ok(true)
}
fn levels_eq<C: Core>(rt: &mut Rt<H<C>>, mut a: Ref, mut b: Ref) -> R<bool> {
    loop {
        match (a.is_scalar(), b.is_scalar()) {
            (true, true) => return Ok(true),
            (false, false) => {}
            _ => return Ok(false),
        }
        if !level_eq(rt, a.field(0), b.field(0))? {
            return Ok(false);
        }
        a = a.field(1);
        b = b.field(1);
    }
}

/// Structural equality of terms on Lean objects: `Expr.equal` with `binders`, `Expr.eqv` (binder names and
/// infos ignored) without.
pub fn eq<C: Core>(rt: &mut Rt<H<C>>, a: Ref, b: Ref, binders: bool) -> R<bool> {
    let names_eq = |x: Ref, y: Ref| name_eq(x, y);
    let mut todo = vec![(a, b)];
    while let Some((a, b)) = todo.pop() {
        if a.same(b) {
            continue;
        }
        if expr_data(rt, a)? as u32 != expr_data(rt, b)? as u32 {
            return Ok(false);
        }
        let (ta, tb) = (tag_of(rt, a)?, tag_of(rt, b)?);
        if ta != tb {
            return Ok(false);
        }
        let f = |rt: &mut Rt<H<C>>, o, i: usize| field(rt, o, i);
        match ta {
            BVAR | 9 => {
                let (x, y) = (f(rt, a, 0)?, f(rt, b, 0)?);
                let same = if ta == BVAR { x.same(y) } else { lit_eq(x, y) };
                if !same {
                    return Ok(false);
                }
            }
            FVAR | MVAR => {
                if !names_eq(f(rt, a, 0)?, f(rt, b, 0)?) {
                    return Ok(false);
                }
            }
            3 => {
                let (x, y) = (f(rt, a, 0)?, f(rt, b, 0)?);
                if !level_eq(rt, x, y)? {
                    return Ok(false);
                }
            }
            4 => {
                if !names_eq(f(rt, a, 0)?, f(rt, b, 0)?) {
                    return Ok(false);
                }
                let (x, y) = (f(rt, a, 1)?, f(rt, b, 1)?);
                if !levels_eq(rt, x, y)? {
                    return Ok(false);
                }
            }
            APP => todo.extend([(f(rt, a, 0)?, f(rt, b, 0)?), (f(rt, a, 1)?, f(rt, b, 1)?)]),
            LAM | FORALL => {
                if binders && (!names_eq(f(rt, a, 0)?, f(rt, b, 0)?) || binder_byte(rt, a, 3)? != binder_byte(rt, b, 3)?) {
                    return Ok(false);
                }
                todo.extend([(f(rt, a, 1)?, f(rt, b, 1)?), (f(rt, a, 2)?, f(rt, b, 2)?)]);
            }
            LET => {
                if binder_byte(rt, a, 4)? != binder_byte(rt, b, 4)? || (binders && !names_eq(f(rt, a, 0)?, f(rt, b, 0)?)) {
                    return Ok(false);
                }
                todo.extend([(f(rt, a, 1)?, f(rt, b, 1)?), (f(rt, a, 2)?, f(rt, b, 2)?), (f(rt, a, 3)?, f(rt, b, 3)?)]);
            }
            MDATA => todo.push((f(rt, a, 1)?, f(rt, b, 1)?)),
            PROJ => {
                if !names_eq(f(rt, a, 0)?, f(rt, b, 0)?) || !f(rt, a, 1)?.same(f(rt, b, 1)?) {
                    return Ok(false);
                }
                todo.push((f(rt, a, 2)?, f(rt, b, 2)?));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// Equality of `Literal`s: `natVal` (small or big) or `strVal`.
fn lit_eq(x: Ref, y: Ref) -> bool {
    if x.tag() != y.tag() {
        return false;
    }
    let (a, b) = (x.field(0), y.field(0));
    if x.tag() == 0 {
        lean_rt::prims::num::big(a.raw()) == lean_rt::prims::num::big(b.raw())
    } else {
        a.bytes() == b.bytes()
    }
}


/// `findImpl?` and `findExtImpl?` on Lean objects, including variables outside the engine's context.
/// The extended predicate returns `FindStep` and skips partial applications, as Lean's `for_each_fn<false>`.
pub fn find<H: Host>(rt: &mut Rt<H>, e: Ref, p: Ref, extended: bool) -> R<Obj> {
    let mut seen = FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        let t = tag_of(rt, x)?;
        if !matches!(t, CONST | BVAR | SORT) && x.is_shared() && !seen.insert(x.addr()) {
            continue;
        }
        let step = apply_closure(rt, p.to_owned(), [x.to_owned()])?.borrow().unbox();
        if if extended { step == 0 } else { step != 0 } {
            return Ok(Obj::ctor(1, [x.to_owned()], 0));
        }
        if extended && step == 2 {
            continue;
        }
        match t {
            APP => {
                todo.push(field(rt, x, 1)?);
                let mut f = field(rt, x, 0)?;
                if extended {
                    while tag_of(rt, f)? == APP {
                        todo.push(field(rt, f, 1)?);
                        f = field(rt, f, 0)?;
                    }
                }
                todo.push(f);
            }
            LAM | FORALL => todo.extend([field(rt, x, 2)?, field(rt, x, 1)?]),
            LET => todo.extend([field(rt, x, 3)?, field(rt, x, 2)?, field(rt, x, 1)?]),
            PROJ => todo.push(field(rt, x, 2)?),
            MDATA => todo.push(field(rt, x, 1)?),
            _ => {}
        }
    }
    Ok(Obj::scalar(0))
}

/// `Expr.lt` (`hash` false) and `Expr.quickLt` (`hash` true): `is_lt` of Lean's `library/expr_lt.cpp`, a total
/// order on terms by kind, then (with `hash`) hash, then structure; names by `name::cmp`.
pub fn lt<C: Core>(rt: &mut Rt<H<C>>, a: Ref, b: Ref, hash: bool) -> R<bool> {
    if a.same(b) {
        return Ok(false);
    }
    let (ta, tb) = (tag_of(rt, a)?, tag_of(rt, b)?);
    if ta != tb {
        return Ok(ta < tb);
    }
    if hash {
        let (ha, hb) = (expr_data(rt, a)? as u32, expr_data(rt, b)? as u32);
        if ha != hb {
            return Ok(ha < hb);
        }
    }
    if eq(rt, a, b, false)? {
        return Ok(false);
    }
    let f = |rt: &mut Rt<H<C>>, o, i: usize| field(rt, o, i);
    // The first of the fields `is` on which the terms differ decides.
    macro_rules! first_diff {
        ($($i:expr),*) => {{
            $(
                let (x, y) = (f(rt, a, $i)?, f(rt, b, $i)?);
                if !eq(rt, x, y, false)? {
                    return lt(rt, x, y, hash);
                }
            )*
            Ok(false)
        }};
    }
    match ta {
        BVAR => Ok(nat_lt(f(rt, a, 0)?, f(rt, b, 0)?)),
        FVAR | MVAR => Ok(name_cmp(f(rt, a, 0)?, f(rt, b, 0)?).is_lt()),
        3 => {
            let (x, y) = (f(rt, a, 0)?, f(rt, b, 0)?);
            level_lt(rt, x, y, hash)
        }
        4 => {
            let c = name_cmp(f(rt, a, 0)?, f(rt, b, 0)?);
            if c.is_ne() {
                return Ok(c.is_lt());
            }
            let (x, y) = (f(rt, a, 1)?, f(rt, b, 1)?);
            levels_lt(rt, x, y, hash)
        }
        APP => first_diff!(0, 1),
        LAM | FORALL => first_diff!(1, 2),
        LET => {
            let (x, y) = (binder_byte(rt, a, 4)?, binder_byte(rt, b, 4)?);
            if x != y {
                return Ok(x < y);
            }
            first_diff!(1, 2, 3)
        }
        MDATA => {
            let (x, y) = (f(rt, a, 1)?, f(rt, b, 1)?);
            if !eq(rt, x, y, false)? {
                return lt(rt, x, y, hash);
            }
            Ok(kvmap_lt(f(rt, a, 0)?, f(rt, b, 0)?))
        }
        PROJ => {
            let (x, y) = (f(rt, a, 2)?, f(rt, b, 2)?);
            if !eq(rt, x, y, false)? {
                return lt(rt, x, y, hash);
            }
            let c = name_cmp(f(rt, a, 0)?, f(rt, b, 0)?);
            if c.is_ne() {
                return Ok(c.is_lt());
            }
            Ok(nat_lt(f(rt, a, 1)?, f(rt, b, 1)?))
        }
        // Literals: `natVal` before `strVal`, then by value.
        _ => {
            let (x, y) = (f(rt, a, 0)?, f(rt, b, 0)?);
            Ok(if x.tag() != y.tag() {
                x.tag() < y.tag()
            } else if x.tag() == 0 {
                nat_lt(x.field(0), y.field(0))
            } else {
                x.field(0).bytes() < y.field(0).bytes()
            })
        }
    }
}
pub(super) fn nat_lt(x: Ref, y: Ref) -> bool {
    if x.is_scalar() && y.is_scalar() { x.unbox() < y.unbox() } else { lean_rt::prims::num::big(x.raw()) < lean_rt::prims::num::big(y.raw()) }
}
/// `name::cmp`: component-wise from the root, a numeral before a string, a prefix first.
fn name_cmp(a: Ref, b: Ref) -> std::cmp::Ordering {
    use lean_rt::name::{Comp, components};
    use std::cmp::Ordering;
    let (x, y) = unsafe { (components(a.raw()), components(b.raw())) };
    for (p, q) in x.iter().zip(&y) {
        let c = match (p, q) {
            (Comp::Num(m), Comp::Num(n)) => m.cmp(n),
            (Comp::Str(s), Comp::Str(t)) => s.as_bytes().cmp(t.as_bytes()),
            (Comp::Num(_), Comp::Str(_)) => Ordering::Less,
            (Comp::Str(_), Comp::Num(_)) => Ordering::Greater,
        };
        if c.is_ne() {
            return c;
        }
    }
    x.len().cmp(&y.len())
}
/// A level's data word (`Level.data`): hash in the low 32 bits, depth from bit 40.
fn level_data_of<C: Core>(rt: &mut Rt<H<C>>, l: Ref) -> R<u64> {
    if l.is_scalar() {
        Ok(rt.call(rt.host.hs.level_data_fn, &[bx(0) as u64])?)
    } else if l.is_external() {
        super::handles::level_data(rt, l)
    } else {
        Ok(l.scalar_field::<u64>(l.num_objs(), 0))
    }
}
/// `is_lt` on levels (`kernel/level.cpp`): by depth, kind, (with `hash`) hash, then structure.
fn level_lt<C: Core>(rt: &mut Rt<H<C>>, a: Ref, b: Ref, hash: bool) -> R<bool> {
    if a.same(b) {
        return Ok(false);
    }
    let (da, db) = (level_data_of(rt, a)?, level_data_of(rt, b)?);
    if da >> 40 != db >> 40 {
        return Ok(da >> 40 < db >> 40);
    }
    let (ta, fa) = level_view(rt, a)?;
    let (tb, fb) = level_view(rt, b)?;
    if ta != tb {
        return Ok(ta < tb);
    }
    if hash && da as u32 != db as u32 {
        return Ok((da as u32) < db as u32);
    }
    if level_eq(rt, a, b)? {
        return Ok(false);
    }
    if ta >= 4 {
        return Ok(name_cmp(fa[0], fb[0]).is_lt());
    }
    for (x, y) in fa.into_iter().zip(fb) {
        if !level_eq(rt, x, y)? {
            return level_lt(rt, x, y, hash);
        }
    }
    Ok(false)
}
fn levels_lt<C: Core>(rt: &mut Rt<H<C>>, mut a: Ref, mut b: Ref, hash: bool) -> R<bool> {
    loop {
        if a.is_scalar() {
            return Ok(!b.is_scalar());
        }
        if b.is_scalar() {
            return Ok(false);
        }
        let (x, y) = (a.field(0), b.field(0));
        if !level_eq(rt, x, y)? {
            return level_lt(rt, x, y, hash);
        }
        a = a.field(1);
        b = b.field(1);
    }
}
/// `kvmap`'s `<`: entries in order, each by key, then value (`data_value`'s `<`: by kind, then string, `Bool`,
/// name or `Nat` value; `Int` and `Syntax` values compare equal).
fn kvmap_lt(mut a: Ref, mut b: Ref) -> bool {
    while !a.is_scalar() && !b.is_scalar() {
        if a.same(b) {
            return false;
        }
        let (p, q) = (a.field(0), b.field(0));
        let c = name_cmp(p.field(0), q.field(0));
        if c.is_ne() {
            return c.is_lt();
        }
        let (v, w) = (p.field(1), q.field(1));
        let (lt, gt) = if v.tag() != w.tag() {
            (v.tag() < w.tag(), v.tag() > w.tag())
        } else {
            match v.tag() {
                0 => (v.field(0).bytes() < w.field(0).bytes(), v.field(0).bytes() > w.field(0).bytes()),
                1 => {
                    let (x, y) = (v.scalar_field::<u8>(0, 0), w.scalar_field::<u8>(0, 0));
                    (x < y, x > y)
                }
                2 => {
                    let c = name_cmp(v.field(0), w.field(0));
                    (c.is_lt(), c.is_gt())
                }
                3 => (nat_lt(v.field(0), w.field(0)), nat_lt(w.field(0), v.field(0))),
                _ => (false, false),
            }
        };
        if lt || gt {
            return lt;
        }
        a = a.field(1);
        b = b.field(1);
    }
    a.is_scalar() && !b.is_scalar()
}


fn range<C: Core>(rt: &mut Rt<H<C>>, o: Ref) -> R<u32> {
    super::handles::expr_range(rt, o)
}

/// `instantiateMVars e`: each largest subterm with metavariables that the engine knows instantiated by the engine.
pub fn instantiate_mvars<C: Core>(rt: &mut Rt<H<C>>, e: Ref) -> R<Obj> {
    replace(rt, e, &mut |rt, m, _| {
        if (super::handles::expr_flags(rt, m)? >> 41) & 3 == 0 {
            return keep(m);
        }
        if let Some(x) = known_expr(&mut rt.host, m)? {
            let r = rt.elab().m.instantiate_mvars(x);
            return Ok(Some(expr(&mut rt.host, r)));
        }
        // An application of a metavariable the engine assigned, over terms of Lean code's own: the value applied to
        // the instantiated arguments, beta-reduced (`instantiateMVars`' `betaRev`).
        if tag_of(rt, m)? != APP {
            return Ok(None);
        }
        let mut args = Vec::new();
        let mut h = m;
        while tag_of(rt, h)? == APP {
            args.push(field(rt, h, 1)?);
            h = field(rt, h, 0)?;
        }
        if tag_of(rt, h)? != MVAR {
            return Ok(None);
        }
        let Some(x) = known_expr(&mut rt.host, h)? else { return Ok(None) };
        let r = rt.elab().m.instantiate_mvars(x);
        if r == x {
            return Ok(None);
        }
        let head = expr(&mut rt.host, r);
        args.reverse();
        let args = args.iter().map(|&a| instantiate_mvars(rt, a)).collect::<R<Vec<Obj>>>()?;
        let args: Vec<Ref> = args.iter().map(Obj::borrow).collect();
        beta(rt, head.borrow(), &args).map(Some)
    })
}


/// `liftLooseBVars e s d`: loose bound variables `≥ s` raised by `d`.
pub fn lift<C: Core>(rt: &mut Rt<H<C>>, e: Ref, s: u32, d: u32) -> R<Obj> {
    if d == 0 || s >= range(rt, e)? {
        return Ok(e.to_owned());
    }
    replace(rt, e, &mut |rt, m, off| {
        let s1 = s + off;
        if s1 >= range(rt, m)? {
            return keep(m);
        }
        if tag_of(rt, m)? == BVAR {
            let i = field(rt, m, 0)?.unbox() as u32;
            return Ok(Some(mk_bvar(rt, (i + d) as usize)?));
        }
        Ok(None)
    })
}

/// `lowerLooseBVars e s d`: loose bound variables `≥ s` lowered by `d`.
pub fn lower<C: Core>(rt: &mut Rt<H<C>>, e: Ref, s: u32, d: u32) -> R<Obj> {
    if d == 0 || s >= range(rt, e)? {
        return Ok(e.to_owned());
    }
    replace(rt, e, &mut |rt, m, off| {
        let s1 = s + off;
        if s1 >= range(rt, m)? {
            return keep(m);
        }
        if tag_of(rt, m)? == BVAR {
            let i = field(rt, m, 0)?.unbox() as u32;
            return Ok(Some(mk_bvar(rt, (i - d) as usize)?));
        }
        Ok(None)
    })
}

/// `instantiate e s subst`: a loose bound variable `s + i` becomes `subst[i]` (or `subst[n - 1 - i]` when
/// `rev`), lifted under binders; those beyond are lowered by `n`.
pub fn instantiate<C: Core>(rt: &mut Rt<H<C>>, e: Ref, s: u32, subst: &[Ref], rev: bool) -> R<Obj> {
    let n = subst.len() as u32;
    if n == 0 || s >= range(rt, e)? {
        return Ok(e.to_owned());
    }
    replace(rt, e, &mut |rt, m, off| {
        let s1 = s + off;
        if s1 >= range(rt, m)? {
            return keep(m);
        }
        if tag_of(rt, m)? == BVAR {
            let i = field(rt, m, 0)?.unbox() as u32;
            if i >= s1 {
                if i < s1 + n {
                    let k = (i - s1) as usize;
                    let v = if rev { subst[n as usize - 1 - k] } else { subst[k] };
                    return Ok(Some(lift(rt, v, 0, off)?));
                }
                return Ok(Some(mk_bvar(rt, (i - n) as usize)?));
            }
        }
        Ok(None)
    })
}

/// `hasLooseBVar e i`.
pub fn has_loose_bvar<C: Core>(rt: &mut Rt<H<C>>, e: Ref, i: u32) -> R<bool> {
    if i >= range(rt, e)? { return Ok(false); }
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![(e, 0u32)];
    while let Some((m, off)) = todo.pop() {
        if !seen.insert((m.addr(), off)) || i + off >= range(rt, m)? {
            continue;
        }
        match tag_of(rt, m)? {
            BVAR => if field(rt, m, 0)?.unbox() as u32 == i + off { return Ok(true); },
            APP => { let x = field(rt, m, 0)?; let y = field(rt, m, 1)?; todo.extend([(x, off), (y, off)]) },
            LAM | FORALL => { let x = field(rt, m, 1)?; let y = field(rt, m, 2)?; todo.extend([(x, off), (y, off + 1)]) },
            LET => { let x = field(rt, m, 1)?; let y = field(rt, m, 2)?; let z = field(rt, m, 3)?; todo.extend([(x, off), (y, off), (z, off + 1)]) },
            MDATA => { let x = field(rt, m, 1)?; todo.push((x, off)) },
            PROJ => { let x = field(rt, m, 2)?; todo.push((x, off)) },
            _ => {}
        }
    }
    Ok(false)
}

/// `replaceImpl f? e` on Lean objects: `f?` (a Lean closure) gives replacements, top-down.
pub fn replace_with<C: Core>(rt: &mut Rt<H<C>>, e: Ref, f: Ref) -> R<Obj> {
    replace(rt, e, &mut |rt, m, _| {
        let r = apply_closure(rt, f.to_owned(), [m.to_owned()])?;
        if r.borrow().is_scalar() {
            return Ok(None);
        }
        Ok(Some(r.borrow().field(0).to_owned()))
    })
}

/// `instantiateMVars e` under Lean's metavariable context `mctx`, which assigns metavariables the engine leaves
/// unassigned (values with locals it does not know): the engine's instantiation, then each application of a
/// metavariable `mctx` assigns replaced by its value applied to the arguments (beta-reduced), and of a delayed-assigned
/// one whose pending metavariable is assigned by that value with its locals the arguments, as Lean's
/// `instantiateMVars` does.
pub fn instantiate_mvars_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref, e: Ref) -> R<Obj> {
    let e = instantiate_mvars(rt, e)?;
    instantiate_lean_assigned(rt, mctx, e.borrow())
}


fn instantiate_lean_assigned<C: Core>(rt: &mut Rt<H<C>>, mctx: Ref, e: Ref) -> R<Obj> {
    let [assigned, delayed] = rt.host.fns.assignment_helpers;
    replace(rt, e, &mut |rt, m, _| {
        if !has_mvar(rt, m)? {
            return keep(m);
        }
        let t = tag_of(rt, m)?;
        if t != MVAR && t != APP {
            return Ok(None);
        }
        let mut args = Vec::new();
        let mut h = m;
        while tag_of(rt, h)? == APP {
            args.push(field(rt, h, 1)?);
            h = field(rt, h, 0)?;
        }
        args.reverse();
        if tag_of(rt, h)? != MVAR {
            return Ok(None);
        }
        let name = field(rt, h, 0)?;
        let v = owned(rt.call_borrowing(assigned, &[mctx.raw() as u64, name.raw() as u64]))?;
        if !v.borrow().is_scalar() {
            let value = instantiate_mvars_in(rt, mctx, v.borrow().field(0));
            drop(v);
            let value = value?;
            let args = args.iter().map(|&a| instantiate_mvars_in(rt, mctx, a)).collect::<R<Vec<Obj>>>()?;
            let args: Vec<Ref> = args.iter().map(Obj::borrow).collect();
            return beta(rt, value.borrow(), &args).map(Some);
        }
        let d = owned(rt.call_borrowing(delayed, &[mctx.raw() as u64, name.raw() as u64]))?;
        if d.borrow().is_scalar() {
            return Ok(None);
        }
        // `DelayedMetavarAssignment { fvars, mvarIdPending }`.
        let a = d.borrow().field(0);
        let (fvars, pending) = (a.field(0), a.field(1));
        let n = fvars.array_size();
        if args.len() < n {
            return Ok(None);
        }
        let pending = build(rt, MVAR, [pending.to_owned()], &[])?;
        let value = instantiate_mvars_in(rt, mctx, pending.borrow());
        drop(pending);
        let value = value?;
        if has_mvar(rt, value.borrow())? {
            return Ok(None);
        }
        let xs: Vec<Ref> = (0..n).map(|i| fvars.array_get(i)).collect();
        let body = abstract_(rt, value.borrow(), &xs);
        drop(xs);
        drop(value);
        drop(d);
        let body = body?;
        let args = args.iter().map(|&a| instantiate_mvars_in(rt, mctx, a)).collect::<R<Vec<Obj>>>()?;
        let args: Vec<Ref> = args.iter().map(Obj::borrow).collect();
        let r = instantiate(rt, body.borrow(), 0, &args[..n], true)?;
        apply(rt, r, &args[n..]).map(Some)
    })
}

/// `f args` with the leading lambdas of `f` applied (Lean's `betaRev`).
fn beta<C: Core>(rt: &mut Rt<H<C>>, f: Ref, args: &[Ref]) -> R<Obj> {
    let mut body = f;
    let mut k = 0;
    while k < args.len() && tag_of(rt, body)? == LAM {
        body = field(rt, body, 2)?;
        k += 1;
    }
    let r = instantiate(rt, body, 0, &args[..k], true)?;
    apply(rt, r, &args[k..])
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::interp::{Kind, Own};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn replacement_preserves_unchanged_expression_nodes() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let name = lean_rt::images::mk_name("replace.unassigned");
            let var = build(rt, MVAR, [unsafe { Obj::from_raw(name) }], &[]).unwrap();
            let ty = build(rt, SORT, [Obj::scalar(0)], &[]).unwrap();
            let mut nodes = vec![var.clone(), ty.clone()];
            let zero = || Obj::scalar(0);
            for (kind, fields, scalars) in [
                (APP, vec![var.clone(), var.clone()], vec![]),
                (LAM, vec![zero(), ty.clone(), var.clone()], vec![1]),
                (FORALL, vec![zero(), ty.clone(), var.clone()], vec![2]),
                (LET, vec![zero(), ty.clone(), var.clone(), var.clone()], vec![0]),
                (MDATA, vec![zero(), var.clone()], vec![]),
                (PROJ, vec![zero(), Obj::scalar(1), var.clone()], vec![]),
            ] {
                nodes.push(build(rt, kind, fields, &scalars).unwrap());
            }
            for node in &nodes {
                for shared in [false, true] {
                    let extra = shared.then(|| node.clone());
                    let replaced = replace(rt, node.borrow(), &mut |_, _, _| Ok(None)).unwrap();
                    assert!(replaced.borrow().same(node.borrow()));
                    drop((replaced, extra));
                }
            }
        }).unwrap().join().unwrap();
    }

    struct FindHost {
        target: O,
        skip: O,
        extended: bool,
        visited: Vec<O>,
    }

    impl Host for FindHost {
        fn ext_tag(_: &mut Rt<Self>, _: O) -> R<usize> { unreachable!() }
        fn ext_proj(_: &mut Rt<Self>, _: O, _: usize) -> R<O> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: O, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    fn predicate(rt: &mut Rt<FindHost>, args: &[u64]) -> R<u64> {
        let x = args[0] as O;
        rt.host.visited.push(x);
        let step = if rt.host.extended {
            if x == rt.host.target { 0 } else if x == rt.host.skip { 2 } else { 1 }
        } else {
            usize::from(x == rt.host.target)
        };
        dec(x);
        Ok(bx(step) as u64)
    }

    fn setup(target: O) -> (Rt<FindHost>, O) {
        let mut rt = Rt::new(FindHost { target, skip: std::ptr::null_mut(), extended: false, visited: Vec::new() });
        let f = rt.fun_id(lean_rt::name::mk_name_str(bx(0), "findPredicate"));
        rt.fns[f as usize].kind = Kind::Prim(predicate, Own::Decl);
        let p = unsafe { alloc_closure(f as usize, 1, 0) };
        (rt, p)
    }

    // Expression constructors with owned fields; find only reads their tag and object fields.
    fn node(t: usize, fields: &[O]) -> O {
        unsafe {
            let e = alloc_ctor(t as u8, fields.len(), 8);
            for (i, &f) in fields.iter().enumerate() {
                ctor_set(e, i, f);
            }
            e
        }
    }

    fn var(s: &str) -> O {
        node(FVAR, &[lean_rt::name::mk_name_str(bx(0), s)])
    }

    #[test]
    fn find_keeps_unregistered_variable_result_alive() {
        let x = var("unregistered");
        let e = node(APP, &[var("f"), x]);
        let (mut rt, p) = setup(x);
        let result = find(&mut rt, unsafe { Ref::from_raw(e) }, unsafe { Ref::from_raw(p) }, false).unwrap();
        dec(e);
        let found = result.borrow().field(0);
        assert_eq!(result.borrow().tag(), 1);
        assert_eq!(found.tag() as usize, FVAR);
        assert_eq!(lean_rt::name::name_string(found.field(0).raw()), "unregistered");
        drop(result);
        dec(p);
    }

    #[test]
    fn find_ext_skips_partial_applications_and_prunes() {
        let (f, a, b) = (var("f"), var("a"), var("b"));
        let partial = node(APP, &[f, a]);
        let e = node(APP, &[partial, b]);
        let (mut rt, p) = setup(partial);
        let r = |o: O| unsafe { Ref::from_raw(o) };
        let result = find(&mut rt, r(e), r(p), false).unwrap();
        assert!(!result.borrow().is_scalar());
        drop(result);
        rt.host.extended = true;
        rt.host.visited.clear();
        assert_eq!(find(&mut rt, r(e), r(p), true).unwrap().into_raw(), bx(0));
        assert_eq!(rt.host.visited, [e, f, a, b]);
        // The same application in argument position is visited and can prune its children.
        inc(partial);
        let g = var("g");
        let outer = node(APP, &[g, partial]);
        rt.host.target = a;
        rt.host.skip = partial;
        rt.host.visited.clear();
        assert_eq!(find(&mut rt, r(outer), r(p), true).unwrap().into_raw(), bx(0));
        assert_eq!(rt.host.visited, [outer, g, partial]);
        rt.host.skip = std::ptr::null_mut();
        let result = find(&mut rt, r(outer), r(p), true).unwrap();
        assert_eq!(result.borrow().field(0).raw(), a);
        drop(result);
        dec(outer);
        dec(e);
        dec(p);
    }
}

