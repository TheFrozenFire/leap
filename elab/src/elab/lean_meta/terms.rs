//! Lean's C++ term primitives on Lean objects (`kernel/instantiate.cpp`, `abstract.cpp`), for terms that
//! mention free variables or metavariables Lean code made and the engine does not know yet. Nodes are rebuilt
//! with Lean's constructors (`Lean.Expr.app._override`, ...), so their `data` is Lean's; subterms may be
//! handles, read through the same views as the interpreter's `case` and `proj`.
use super::MetaHost;
use super::handles::{expr, expr_data, sproj, try_expr};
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
mod classify;
mod mark;
mod apps;

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    levels::register(rt);
    constructors::register(rt);
    queries::register(rt);
    trees::register(rt);
    sharing::register(rt);
    normalize::register(rt);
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

pub fn tag_of<H: Host>(rt: &mut Rt<H>, o: O) -> R<usize> {
    if unsafe { tag(o) } == EXTERNAL { H::ext_tag(rt, o) } else { Ok(unsafe { tag(o) } as usize) }
}
/// Field `i` (borrowed).
pub fn field<H: Host>(rt: &mut Rt<H>, o: O, i: usize) -> R<O> {
    if unsafe { tag(o) } == EXTERNAL { H::ext_proj(rt, o, i) } else { Ok(unsafe { ctor_get(o, i) }) }
}
fn binder_byte<C: Core>(rt: &mut Rt<H<C>>, o: O, n: usize) -> R<u64> {
    if unsafe { tag(o) } == EXTERNAL { sproj(rt, o, n, 8) } else { Ok(unsafe { *ctor_scalar(o, n, 8) } as u64) }
}
fn range<C: Core>(rt: &mut Rt<H<C>>, o: O) -> R<u32> {
    super::handles::expr_range(rt, o)
}
fn has_fvar<C: Core>(rt: &mut Rt<H<C>>, o: O) -> R<bool> {
    Ok((super::handles::expr_flags(rt, o)? >> 40) & 1 == 1)
}
fn has_mvar<C: Core>(rt: &mut Rt<H<C>>, o: O) -> R<bool> {
    Ok((super::handles::expr_flags(rt, o)? >> 41) & 1 == 1)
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
    let shared = unsafe { is_shared(e) };
    if shared && let Some(&r) = cache.get(&(e as usize, off)) {
        inc(r);
        return Ok(r);
    }
    let unchanged = |children: &[O]| {
        for &o in children { dec(o); }
        inc(e);
        e
    };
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
                    let (x, y) = (field(rt, e, 0)?, field(rt, e, 1)?);
                    let a = go(rt, x, off, f, cache)?;
                    let b = go(rt, y, off, f, cache)?;
                    if a == x && b == y { unchanged(&[a, b]) }
                    else { build(rt, APP, &[a as u64, b as u64])? }
                }
                LAM | FORALL => {
                    let (x, y) = (field(rt, e, 1)?, field(rt, e, 2)?);
                    let ty = go(rt, x, off, f, cache)?;
                    let b = go(rt, y, off + 1, f, cache)?;
                    if ty == x && b == y { unchanged(&[ty, b]) }
                    else {
                        let n = own(rt, 0)?;
                        let bi = binder_byte(rt, e, 3)?;
                        build(rt, t, &[n, ty as u64, b as u64, bi])?
                    }
                }
                LET => {
                    let (x, y, z) = (field(rt, e, 1)?, field(rt, e, 2)?, field(rt, e, 3)?);
                    let ty = go(rt, x, off, f, cache)?;
                    let v = go(rt, y, off, f, cache)?;
                    let b = go(rt, z, off + 1, f, cache)?;
                    if ty == x && v == y && b == z { unchanged(&[ty, v, b]) }
                    else {
                        let n = own(rt, 0)?;
                        let nd = binder_byte(rt, e, 4)?;
                        build(rt, LET, &[n, ty as u64, v as u64, b as u64, nd])?
                    }
                }
                MDATA => {
                    let old = field(rt, e, 1)?;
                    let x = go(rt, old, off, f, cache)?;
                    if x == old { unchanged(&[x]) }
                    else { let d = own(rt, 0)?; build(rt, MDATA, &[d, x as u64])? }
                }
                PROJ => {
                    let old = field(rt, e, 2)?;
                    let x = go(rt, old, off, f, cache)?;
                    if x == old { unchanged(&[x]) }
                    else { let s = own(rt, 0)?; let i = own(rt, 1)?; build(rt, PROJ, &[s, i, x as u64])? }
                }
                _ => {
                    inc(e);
                    e
                }
            }
        }
    };
    if shared {
        inc(r);
        cache.insert((e as usize, off), r);
    }
    Ok(r)
}

fn keep(e: O) -> R<Option<O>> {
    inc(e);
    Ok(Some(e))
}

/// `instantiateMVars e`: each largest subterm with metavariables that the engine knows instantiated by the engine
/// (owned).
pub fn instantiate_mvars<C: Core>(rt: &mut Rt<H<C>>, e: O) -> R<O> {
    replace(rt, e, &mut |rt, m, _| {
        if (super::handles::expr_flags(rt, m)? >> 41) & 3 == 0 {
            return keep(m);
        }
        match try_expr(&mut rt.host, m)? {
            Some(x) => {
                let r = rt.host.elab().m.instantiate_mvars(x);
                Ok(Some(expr(&mut rt.host, r)))
            }
            None => Ok(None),
        }
    })
}

/// `instantiateMVars e` under Lean's metavariable context `mctx` (borrowed), which assigns metavariables the engine
/// leaves unassigned (values with locals it does not know): the engine's instantiation, then each application of a
/// metavariable `mctx` assigns replaced by its value applied to the arguments (beta-reduced), and of a delayed-assigned
/// one whose pending metavariable is assigned by that value with its locals the arguments, as Lean's
/// `instantiateMVars` does (owned).
pub fn instantiate_mvars_in<C: Core>(rt: &mut Rt<H<C>>, mctx: O, e: O) -> R<O> {
    let e = instantiate_mvars(rt, e)?;
    let r = instantiate_lean_assigned(rt, mctx, e);
    dec(e);
    r
}

fn instantiate_lean_assigned<C: Core>(rt: &mut Rt<H<C>>, mctx: O, e: O) -> R<O> {
    let assigned = rt.find(lean_rt::images::mk_name("Lean.MetavarContext.getExprAssignmentCore?")).expect("Lean's metavariable assignments");
    let delayed = rt.find(lean_rt::images::mk_name("Lean.MetavarContext.getDelayedMVarAssignmentCore?")).expect("Lean's delayed assignments");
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
        let v = rt.call_borrowing(assigned, &[mctx as u64, name as u64])? as O;
        if !is_scalar(v) {
            let value = instantiate_mvars_in(rt, mctx, unsafe { ctor_get(v, 0) });
            dec(v);
            let value = value?;
            let args = args.iter().map(|&a| instantiate_mvars_in(rt, mctx, a)).collect::<R<Vec<O>>>()?;
            let r = beta(rt, value, &args);
            dec(value);
            for a in args {
                dec(a);
            }
            return r.map(Some);
        }
        let d = rt.call_borrowing(delayed, &[mctx as u64, name as u64])? as O;
        if is_scalar(d) {
            return Ok(None);
        }
        // `DelayedMetavarAssignment { fvars, mvarIdPending }`.
        let (fvars, pending) = unsafe { let a = ctor_get(d, 0); (ctor_get(a, 0), ctor_get(a, 1)) };
        let n = unsafe { array_size(fvars) };
        if args.len() < n {
            dec(d);
            return Ok(None);
        }
        inc(pending);
        let pending = build(rt, MVAR, &[pending as u64])?;
        let value = instantiate_mvars_in(rt, mctx, pending);
        dec(pending);
        let value = value?;
        if has_mvar(rt, value)? {
            dec(value);
            dec(d);
            return Ok(None);
        }
        let xs: Vec<O> = (0..n).map(|i| unsafe { array_get(fvars, i) }).collect();
        let body = abstract_(rt, value, &xs);
        dec(value);
        dec(d);
        let body = body?;
        let args = args.iter().map(|&a| instantiate_mvars_in(rt, mctx, a)).collect::<R<Vec<O>>>()?;
        let mut r = instantiate(rt, body, 0, &args[..n], true);
        dec(body);
        if let Ok(x) = r {
            r = apply(rt, x, &args[n..]);
        }
        for a in args {
            dec(a);
        }
        r.map(Some)
    })
}

/// `f args` with the leading lambdas of `f` (borrowed) applied (Lean's `betaRev`; owned; `args` borrowed).
fn beta<C: Core>(rt: &mut Rt<H<C>>, f: O, args: &[O]) -> R<O> {
    let mut body = f;
    let mut k = 0;
    while k < args.len() && tag_of(rt, body)? == LAM {
        body = field(rt, body, 2)?;
        k += 1;
    }
    let r = instantiate(rt, body, 0, &args[..k], true)?;
    apply(rt, r, &args[k..])
}

/// `f a₁ … aₙ` (`f` consumed, `args` borrowed).
fn apply<C: Core>(rt: &mut Rt<H<C>>, mut f: O, args: &[O]) -> R<O> {
    for &a in args {
        inc(a);
        f = build(rt, APP, &[f as u64, a as u64])?;
    }
    Ok(f)
}

/// `e` with each free variable and metavariable the engine does not know replaced by a constant of its name
/// (`?` before a metavariable's), to show it (owned).
pub fn name_unknown<C: Core>(rt: &mut Rt<H<C>>, e: O) -> R<O> {
    replace(rt, e, &mut |rt, m, _| {
        if (super::handles::expr_flags(rt, m)? >> 40) & 3 == 0 {
            return keep(m);
        }
        let t = tag_of(rt, m)?;
        if (t == FVAR || t == MVAR) && try_expr(&mut rt.host, m)?.is_none() {
            let n = field(rt, m, 0)?;
            let n = if t == FVAR {
                inc(n);
                n
            } else {
                lean_rt::name::mk_name_str(bx(0), &format!("?{}", lean_rt::name::name_string(n)))
            };
            return Ok(Some(build(rt, CONST, &[n as u64, bx(0) as u64])?));
        }
        Ok(None)
    })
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

/// `findImpl?` and `findExtImpl?` on Lean objects, including variables outside the engine's context.
/// The extended predicate returns `FindStep` and skips partial applications, as Lean's `for_each_fn<false>`.
pub fn find<H: Host>(rt: &mut Rt<H>, e: O, p: O, extended: bool) -> R<O> {
    let mut seen = FxHashSet::default();
    let mut todo = vec![e];
    while let Some(x) = todo.pop() {
        let t = tag_of(rt, x)?;
        if !matches!(t, CONST | BVAR | SORT) && unsafe { is_shared(x) } && !seen.insert(x as usize) {
            continue;
        }
        inc(p);
        inc(x);
        let step = unbx(rt.apply(p, &[x])?);
        if if extended { step == 0 } else { step != 0 } {
            unsafe {
                let s = alloc_ctor(1, 1, 0);
                inc(x);
                ctor_set(s, 0, x);
                return Ok(s);
            }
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
    Ok(bx(0))
}

/// `Expr.lt` (`hash` false) and `Expr.quickLt` (`hash` true): `is_lt` of Lean's `library/expr_lt.cpp`, a total
/// order on terms by kind, then (with `hash`) hash, then structure; names by `name::cmp`.
pub fn lt<C: Core>(rt: &mut Rt<H<C>>, a: O, b: O, hash: bool) -> R<bool> {
    if a == b {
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
    let f = |rt: &mut Rt<H<C>>, o: O, i: usize| field(rt, o, i);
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
            Ok(unsafe {
                if tag(x) != tag(y) {
                    tag(x) < tag(y)
                } else if tag(x) == 0 {
                    nat_lt(ctor_get(x, 0), ctor_get(y, 0))
                } else {
                    str_bytes(ctor_get(x, 0)) < str_bytes(ctor_get(y, 0))
                }
            })
        }
    }
}
fn nat_lt(x: O, y: O) -> bool {
    if is_scalar(x) && is_scalar(y) { x < y } else { lean_rt::prims::num::big(x) < lean_rt::prims::num::big(y) }
}
/// `name::cmp`: component-wise from the root, a numeral before a string, a prefix first.
fn name_cmp(a: O, b: O) -> std::cmp::Ordering {
    use lean_rt::name::{Comp, components};
    use std::cmp::Ordering;
    let (x, y) = unsafe { (components(a), components(b)) };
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
fn level_data_of<C: Core>(rt: &mut Rt<H<C>>, l: O) -> R<u64> {
    if is_scalar(l) {
        Ok(rt.call(rt.host.hs.level_data_fn, &[bx(0) as u64])?)
    } else if unsafe { tag(l) } == EXTERNAL {
        super::handles::level_data(rt, l)
    } else {
        Ok(unsafe { *(ctor_scalar(l, ctor_num_objs(l), 0) as *const u64) })
    }
}
/// `is_lt` on levels (`kernel/level.cpp`): by depth, kind, (with `hash`) hash, then structure.
fn level_lt<C: Core>(rt: &mut Rt<H<C>>, a: O, b: O, hash: bool) -> R<bool> {
    if a == b {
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
fn levels_lt<C: Core>(rt: &mut Rt<H<C>>, mut a: O, mut b: O, hash: bool) -> R<bool> {
    loop {
        if is_scalar(a) {
            return Ok(!is_scalar(b));
        }
        if is_scalar(b) {
            return Ok(false);
        }
        let (x, y) = unsafe { (ctor_get(a, 0), ctor_get(b, 0)) };
        if !level_eq(rt, x, y)? {
            return level_lt(rt, x, y, hash);
        }
        a = unsafe { ctor_get(a, 1) };
        b = unsafe { ctor_get(b, 1) };
    }
}
/// `kvmap`'s `<`: entries in order, each by key, then value (`data_value`'s `<`: by kind, then string, `Bool`,
/// name or `Nat` value; `Int` and `Syntax` values compare equal).
fn kvmap_lt(mut a: O, mut b: O) -> bool {
    unsafe {
        while !is_scalar(a) && !is_scalar(b) {
            if a == b {
                return false;
            }
            let (p, q) = (ctor_get(a, 0), ctor_get(b, 0));
            let c = name_cmp(ctor_get(p, 0), ctor_get(q, 0));
            if c.is_ne() {
                return c.is_lt();
            }
            let (v, w) = (ctor_get(p, 1), ctor_get(q, 1));
            let (lt, gt) = if tag(v) != tag(w) {
                (tag(v) < tag(w), tag(v) > tag(w))
            } else {
                match tag(v) {
                    0 => (str_bytes(ctor_get(v, 0)) < str_bytes(ctor_get(w, 0)), str_bytes(ctor_get(v, 0)) > str_bytes(ctor_get(w, 0))),
                    1 => {
                        let (x, y) = (*ctor_scalar(v, 0, 0), *ctor_scalar(w, 0, 0));
                        (x < y, x > y)
                    }
                    2 => {
                        let c = name_cmp(ctor_get(v, 0), ctor_get(w, 0));
                        (c.is_lt(), c.is_gt())
                    }
                    3 => (nat_lt(ctor_get(v, 0), ctor_get(w, 0)), nat_lt(ctor_get(w, 0), ctor_get(v, 0))),
                    _ => (false, false),
                }
            };
            if lt || gt {
                return lt;
            }
            a = ctor_get(a, 1);
            b = ctor_get(b, 1);
        }
        is_scalar(a) && !is_scalar(b)
    }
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
            let var = build(rt, MVAR, &[name as u64]).unwrap();
            let ty = build(rt, SORT, &[bx(0) as u64]).unwrap();
            let mut nodes = vec![var, ty];
            for (kind, fields) in [
                (APP, vec![var as u64, var as u64]),
                (LAM, vec![bx(0) as u64, ty as u64, var as u64, 1]),
                (FORALL, vec![bx(0) as u64, ty as u64, var as u64, 2]),
                (LET, vec![bx(0) as u64, ty as u64, var as u64, var as u64, 0]),
                (MDATA, vec![bx(0) as u64, var as u64]),
                (PROJ, vec![bx(0) as u64, bx(1) as u64, var as u64]),
            ] {
                let objects = match kind { APP | MDATA => 2, LET => 4, _ => 3 };
                for &o in &fields[..objects] { inc(o as O); }
                nodes.push(build(rt, kind, &fields).unwrap());
            }
            for &node in &nodes {
                for shared in [false, true] {
                    if shared { inc(node); }
                    let replaced = replace(rt, node, &mut |_, _, _| Ok(None)).unwrap();
                    assert_eq!(replaced, node);
                    dec(replaced);
                    if shared { dec(node); }
                }
            }
            for node in nodes { dec(node); }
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
        let result = find(&mut rt, e, p, false).unwrap();
        dec(e);
        unsafe {
            assert_eq!(tag(result), 1);
            let found = ctor_get(result, 0);
            assert_eq!(tag(found) as usize, FVAR);
            assert_eq!(lean_rt::name::name_string(ctor_get(found, 0)), "unregistered");
        }
        dec(result);
        dec(p);
    }

    #[test]
    fn find_ext_skips_partial_applications_and_prunes() {
        let (f, a, b) = (var("f"), var("a"), var("b"));
        let partial = node(APP, &[f, a]);
        let e = node(APP, &[partial, b]);
        let (mut rt, p) = setup(partial);
        let result = find(&mut rt, e, p, false).unwrap();
        assert!(!is_scalar(result));
        dec(result);
        rt.host.extended = true;
        rt.host.visited.clear();
        assert_eq!(find(&mut rt, e, p, true).unwrap(), bx(0));
        assert_eq!(rt.host.visited, [e, f, a, b]);
        // The same application in argument position is visited and can prune its children.
        inc(partial);
        let g = var("g");
        let outer = node(APP, &[g, partial]);
        rt.host.target = a;
        rt.host.skip = partial;
        rt.host.visited.clear();
        assert_eq!(find(&mut rt, outer, p, true).unwrap(), bx(0));
        assert_eq!(rt.host.visited, [outer, g, partial]);
        rt.host.skip = std::ptr::null_mut();
        let result = find(&mut rt, outer, p, true).unwrap();
        assert_eq!(unsafe { ctor_get(result, 0) }, a);
        dec(result);
        dec(outer);
        dec(e);
        dec(p);
    }
}
