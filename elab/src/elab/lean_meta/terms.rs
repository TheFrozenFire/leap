//! Lean's C++ term primitives on Lean objects (`kernel/instantiate.cpp`, `abstract.cpp`), for terms that
//! mention free variables or metavariables Lean code made and the engine does not know yet. Nodes are rebuilt
//! with Lean's constructors (`Lean.Expr.app._override`, ...), so their `data` is Lean's; subterms may be
//! handles, read through the same views as the interpreter's `case` and `proj`.
use super::MetaHost;
use super::handles::{case_tag, expr_data, proj, sproj};
use crate::core::Core;
use lean_rt::interp::{R, Rt};
use lean_rt::name::name_eq;
use lean_rt::obj::*;
use rustc_hash::FxHashMap;

type H<C> = MetaHost<C>;

const BVAR: usize = 0;
const FVAR: usize = 1;
const MVAR: usize = 2;
const APP: usize = 5;
const LAM: usize = 6;
const FORALL: usize = 7;
const LET: usize = 8;
const MDATA: usize = 10;
const PROJ: usize = 11;

pub fn tag_of<C: Core>(rt: &mut Rt<H<C>>, o: O) -> R<usize> {
    if unsafe { tag(o) } == EXTERNAL { case_tag(rt, o) } else { Ok(unsafe { tag(o) } as usize) }
}
/// Field `i` (borrowed).
pub fn field<C: Core>(rt: &mut Rt<H<C>>, o: O, i: usize) -> R<O> {
    if unsafe { tag(o) } == EXTERNAL { proj(rt, o, i) } else { Ok(unsafe { ctor_get(o, i) }) }
}
fn binder_byte<C: Core>(rt: &mut Rt<H<C>>, o: O, n: usize) -> R<u64> {
    if unsafe { tag(o) } == EXTERNAL { sproj(rt, o, n, 8) } else { Ok(unsafe { *ctor_scalar(o, n, 8) } as u64) }
}
fn range<C: Core>(rt: &mut Rt<H<C>>, o: O) -> R<u32> {
    Ok((expr_data(rt, o)? >> 44) as u32)
}
fn has_fvar<C: Core>(rt: &mut Rt<H<C>>, o: O) -> R<bool> {
    Ok((expr_data(rt, o)? >> 40) & 1 == 1)
}
fn has_mvar<C: Core>(rt: &mut Rt<H<C>>, o: O) -> R<bool> {
    Ok((expr_data(rt, o)? >> 41) & 1 == 1)
}

/// Lean's constructor of tag `t` on owned arguments.
fn build<C: Core>(rt: &mut Rt<H<C>>, t: usize, args: &[u64]) -> R<O> {
    let f = rt.host.hs.expr_ctor[t];
    Ok(rt.call(f, args)? as O)
}
pub fn mk_bvar<C: Core>(rt: &mut Rt<H<C>>, i: usize) -> R<O> {
    build(rt, BVAR, &[bx(i) as u64])
}

/// `replace`: the term with `f`'s replacements (owned), `f` seeing each subterm and its binder depth.
fn replace<C: Core>(rt: &mut Rt<H<C>>, e: O, f: &mut dyn FnMut(&mut Rt<H<C>>, O, u32) -> R<Option<O>>) -> R<O> {
    let mut cache: FxHashMap<(usize, u32), O> = FxHashMap::default();
    let r = go(rt, e, 0, f, &mut cache);
    for (_, v) in cache {
        dec(v);
    }
    r
}

fn go<C: Core>(rt: &mut Rt<H<C>>, e: O, off: u32, f: &mut dyn FnMut(&mut Rt<H<C>>, O, u32) -> R<Option<O>>, cache: &mut FxHashMap<(usize, u32), O>) -> R<O> {
    if let Some(&r) = cache.get(&(e as usize, off)) {
        inc(r);
        return Ok(r);
    }
    let r = match f(rt, e, off)? {
        Some(r) => r,
        None => {
            let t = tag_of(rt, e)?;
            let own = |rt: &mut Rt<H<C>>, i: usize| -> R<u64> {
                let x = field(rt, e, i)?;
                inc(x);
                Ok(x as u64)
            };
            match t {
                APP => {
                    let a = { let x = field(rt, e, 0)?; go(rt, x, off, f, cache)? };
                    let b = { let x = field(rt, e, 1)?; go(rt, x, off, f, cache)? };
                    build(rt, APP, &[a as u64, b as u64])?
                }
                LAM | FORALL => {
                    let n = own(rt, 0)?;
                    let ty = { let x = field(rt, e, 1)?; go(rt, x, off, f, cache)? };
                    let b = { let x = field(rt, e, 2)?; go(rt, x, off + 1, f, cache)? };
                    let bi = binder_byte(rt, e, 3)?;
                    build(rt, t, &[n, ty as u64, b as u64, bi])?
                }
                LET => {
                    let n = own(rt, 0)?;
                    let ty = { let x = field(rt, e, 1)?; go(rt, x, off, f, cache)? };
                    let v = { let x = field(rt, e, 2)?; go(rt, x, off, f, cache)? };
                    let b = { let x = field(rt, e, 3)?; go(rt, x, off + 1, f, cache)? };
                    let nd = binder_byte(rt, e, 4)?;
                    build(rt, LET, &[n, ty as u64, v as u64, b as u64, nd])?
                }
                MDATA => {
                    let d = own(rt, 0)?;
                    let x = { let x = field(rt, e, 1)?; go(rt, x, off, f, cache)? };
                    build(rt, MDATA, &[d, x as u64])?
                }
                PROJ => {
                    let s = own(rt, 0)?;
                    let i = own(rt, 1)?;
                    let x = { let x = field(rt, e, 2)?; go(rt, x, off, f, cache)? };
                    build(rt, PROJ, &[s, i, x as u64])?
                }
                _ => {
                    inc(e);
                    e
                }
            }
        }
    };
    inc(r);
    cache.insert((e as usize, off), r);
    Ok(r)
}

fn keep(e: O) -> R<Option<O>> {
    inc(e);
    Ok(Some(e))
}

/// `liftLooseBVars e s d`: loose bound variables `≥ s` raised by `d` (owned).
pub fn lift<C: Core>(rt: &mut Rt<H<C>>, e: O, s: u32, d: u32) -> R<O> {
    if d == 0 || s >= range(rt, e)? {
        inc(e);
        return Ok(e);
    }
    replace(rt, e, &mut |rt, m, off| {
        let s1 = s + off;
        if s1 >= range(rt, m)? {
            return keep(m);
        }
        if tag_of(rt, m)? == BVAR {
            let i = unbx(field(rt, m, 0)?) as u32;
            return Ok(Some(mk_bvar(rt, (i + d) as usize)?));
        }
        Ok(None)
    })
}

/// `lowerLooseBVars e s d`: loose bound variables `≥ s` lowered by `d` (owned).
pub fn lower<C: Core>(rt: &mut Rt<H<C>>, e: O, s: u32, d: u32) -> R<O> {
    if d == 0 || s >= range(rt, e)? {
        inc(e);
        return Ok(e);
    }
    replace(rt, e, &mut |rt, m, off| {
        let s1 = s + off;
        if s1 >= range(rt, m)? {
            return keep(m);
        }
        if tag_of(rt, m)? == BVAR {
            let i = unbx(field(rt, m, 0)?) as u32;
            return Ok(Some(mk_bvar(rt, (i - d) as usize)?));
        }
        Ok(None)
    })
}

/// `instantiate e s subst`: a loose bound variable `s + i` becomes `subst[i]` (or `subst[n - 1 - i]` when
/// `rev`), lifted under binders; those beyond are lowered by `n` (owned).
pub fn instantiate<C: Core>(rt: &mut Rt<H<C>>, e: O, s: u32, subst: &[O], rev: bool) -> R<O> {
    let n = subst.len() as u32;
    if n == 0 || s >= range(rt, e)? {
        inc(e);
        return Ok(e);
    }
    replace(rt, e, &mut |rt, m, off| {
        let s1 = s + off;
        if s1 >= range(rt, m)? {
            return keep(m);
        }
        if tag_of(rt, m)? == BVAR {
            let i = unbx(field(rt, m, 0)?) as u32;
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

/// `abstract e xs`: occurrences of the free variables or metavariables `xs[i]` become loose bound variables,
/// `xs[n - 1]` the innermost (owned).
pub fn abstract_<C: Core>(rt: &mut Rt<H<C>>, e: O, xs: &[O]) -> R<O> {
    if !has_fvar(rt, e)? && !has_mvar(rt, e)? {
        inc(e);
        return Ok(e);
    }
    let mut keys = Vec::new();
    for &x in xs {
        let t = tag_of(rt, x)?;
        keys.push((t, if t == FVAR || t == MVAR { field(rt, x, 0)? } else { bx(0) }));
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
                if keys[i].0 == t && unsafe { name_eq(keys[i].1, id) } {
                    return Ok(Some(mk_bvar(rt, off as usize + n - i - 1)?));
                }
            }
        }
        Ok(None)
    })
}

/// `hasLooseBVar e i`.
pub fn has_loose_bvar<C: Core>(rt: &mut Rt<H<C>>, e: O, i: u32) -> R<bool> {
    let mut found = false;
    let mut seen = rustc_hash::FxHashSet::default();
    let mut todo = vec![(e, 0u32)];
    while let Some((m, off)) = todo.pop() {
        if found || !seen.insert((m as usize, off)) || i + off >= range(rt, m)? {
            continue;
        }
        match tag_of(rt, m)? {
            BVAR => found = unbx(field(rt, m, 0)?) as u32 == i + off,
            APP => { let x = field(rt, m, 0)?; let y = field(rt, m, 1)?; todo.extend([(x, off), (y, off)]) },
            LAM | FORALL => { let x = field(rt, m, 1)?; let y = field(rt, m, 2)?; todo.extend([(x, off), (y, off + 1)]) },
            LET => { let x = field(rt, m, 1)?; let y = field(rt, m, 2)?; let z = field(rt, m, 3)?; todo.extend([(x, off), (y, off), (z, off + 1)]) },
            MDATA => { let x = field(rt, m, 1)?; todo.push((x, off)) },
            PROJ => { let x = field(rt, m, 2)?; todo.push((x, off)) },
            _ => {}
        }
    }
    Ok(found)
}

/// The tag and fields of a level (scalar `zero`, handle or Lean's object).
fn level_view<C: Core>(rt: &mut Rt<H<C>>, l: O) -> R<(usize, Vec<O>)> {
    if is_scalar(l) {
        return Ok((0, Vec::new()));
    }
    let t = tag_of(rt, l)?;
    let n = [0, 1, 2, 2, 1, 1][t];
    let mut v = Vec::with_capacity(n);
    for i in 0..n {
        v.push(field(rt, l, i)?);
    }
    Ok((t, v))
}
pub fn level_eq<C: Core>(rt: &mut Rt<H<C>>, a: O, b: O) -> R<bool> {
    if a == b {
        return Ok(true);
    }
    let (ta, fa) = level_view(rt, a)?;
    let (tb, fb) = level_view(rt, b)?;
    if ta != tb {
        return Ok(false);
    }
    if ta >= 4 {
        return Ok(unsafe { name_eq(fa[0], fb[0]) });
    }
    for (x, y) in fa.into_iter().zip(fb) {
        if !level_eq(rt, x, y)? {
            return Ok(false);
        }
    }
    Ok(true)
}
fn levels_eq<C: Core>(rt: &mut Rt<H<C>>, mut a: O, mut b: O) -> R<bool> {
    loop {
        match (is_scalar(a), is_scalar(b)) {
            (true, true) => return Ok(true),
            (false, false) => {}
            _ => return Ok(false),
        }
        if !level_eq(rt, unsafe { ctor_get(a, 0) }, unsafe { ctor_get(b, 0) })? {
            return Ok(false);
        }
        a = unsafe { ctor_get(a, 1) };
        b = unsafe { ctor_get(b, 1) };
    }
}

/// Structural equality of terms on Lean objects: `Expr.equal` with `binders`, `Expr.eqv` (binder names and
/// infos ignored) without.
pub fn eq<C: Core>(rt: &mut Rt<H<C>>, a: O, b: O, binders: bool) -> R<bool> {
    let mut todo = vec![(a, b)];
    while let Some((a, b)) = todo.pop() {
        if a == b {
            continue;
        }
        if expr_data(rt, a)? as u32 != expr_data(rt, b)? as u32 {
            return Ok(false);
        }
        let (ta, tb) = (tag_of(rt, a)?, tag_of(rt, b)?);
        if ta != tb {
            return Ok(false);
        }
        let f = |rt: &mut Rt<H<C>>, o: O, i: usize| field(rt, o, i);
        match ta {
            BVAR | 9 => {
                let (x, y) = (f(rt, a, 0)?, f(rt, b, 0)?);
                let same = if ta == BVAR { x == y } else { lit_eq(x, y) };
                if !same {
                    return Ok(false);
                }
            }
            FVAR | MVAR => {
                if !unsafe { name_eq(f(rt, a, 0)?, f(rt, b, 0)?) } {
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
                if !unsafe { name_eq(f(rt, a, 0)?, f(rt, b, 0)?) } {
                    return Ok(false);
                }
                let (x, y) = (f(rt, a, 1)?, f(rt, b, 1)?);
                if !levels_eq(rt, x, y)? {
                    return Ok(false);
                }
            }
            APP => todo.extend([(f(rt, a, 0)?, f(rt, b, 0)?), (f(rt, a, 1)?, f(rt, b, 1)?)]),
            LAM | FORALL => {
                if binders && (!unsafe { name_eq(f(rt, a, 0)?, f(rt, b, 0)?) } || binder_byte(rt, a, 3)? != binder_byte(rt, b, 3)?) {
                    return Ok(false);
                }
                todo.extend([(f(rt, a, 1)?, f(rt, b, 1)?), (f(rt, a, 2)?, f(rt, b, 2)?)]);
            }
            LET => {
                if binder_byte(rt, a, 4)? != binder_byte(rt, b, 4)? || (binders && !unsafe { name_eq(f(rt, a, 0)?, f(rt, b, 0)?) }) {
                    return Ok(false);
                }
                todo.extend([(f(rt, a, 1)?, f(rt, b, 1)?), (f(rt, a, 2)?, f(rt, b, 2)?), (f(rt, a, 3)?, f(rt, b, 3)?)]);
            }
            MDATA => todo.push((f(rt, a, 1)?, f(rt, b, 1)?)),
            PROJ => {
                if !unsafe { name_eq(f(rt, a, 0)?, f(rt, b, 0)?) } || f(rt, a, 1)? != f(rt, b, 1)? {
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
fn lit_eq(x: O, y: O) -> bool {
    unsafe {
        if tag(x) != tag(y) {
            return false;
        }
        let (a, b) = (ctor_get(x, 0), ctor_get(y, 0));
        if tag(x) == 0 {
            lean_rt::prims::num::big(a) == lean_rt::prims::num::big(b)
        } else {
            str_bytes(a) == str_bytes(b)
        }
    }
}

/// `replaceImpl f? e` on Lean objects: `f?` (a Lean closure, borrowed) gives replacements, top-down (owned).
pub fn replace_with<C: Core>(rt: &mut Rt<H<C>>, e: O, f: O) -> R<O> {
    replace(rt, e, &mut |rt, m, _| {
        inc(f);
        inc(m);
        let r = rt.apply(f, &[m])?;
        if is_scalar(r) {
            return Ok(None);
        }
        let v = unsafe { ctor_get(r, 0) };
        inc(v);
        dec(r);
        Ok(Some(v))
    })
}
