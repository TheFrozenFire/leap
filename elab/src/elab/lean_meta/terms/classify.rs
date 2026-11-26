//! Lean's approximate proposition and proof classifiers, on immutable expression spines.
use super::*;
use super::raw::*;
use lean_rt::interp::Own;
use lean_rt::typed::arg;

fn answer(value: usize) -> R<u64> {
    done(io_ok(Obj::scalar(value)))
}

/// Whether `n` is the name `parent.leaf` with an anonymous root, for one of the pairs `names`.
fn is_name2(n: Ref, names: &[(&[u8], &[u8])]) -> bool {
    if n.is_scalar() || n.tag() != 1 { return false; }
    let parent = n.field(0);
    !parent.is_scalar() && parent.tag() == 1 && parent.field(0).same(Ref::scalar(0))
        && names.contains(&(parent.field(1).bytes(), n.field(1).bytes()))
}

/// `litToCtor` instantiates metavariables, then recognizes raw naturals, `OfNat.ofNat` and `Neg.neg`.
fn lit_to_ctor<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let e = unsafe { arg(a, 0) };
    if super::super::handles::expr_flags(rt, e)? & (3 << 41) == 0 {
        let mut head = e;
        loop {
            match tag_of(rt, head)? {
                APP => head = field(rt, head, 0)?,
                MDATA => head = field(rt, head, 1)?,
                _ => break,
            }
        }
        let mut literal = tag_of(rt, head)? == 9;
        if tag_of(rt, head)? == CONST {
            let n = field(rt, head, 0)?;
            if !n.is_scalar() && n.tag() == 1 {
                let parent = n.field(0);
                if !parent.is_scalar() && parent.tag() == 1 && parent.field(0).same(Ref::scalar(0)) {
                    literal = is_name2(n, &[(b"OfNat", b"ofNat"), (b"Neg", b"neg")]);
                }
            }
        }
        if !literal { return done(io_ok(e.to_owned())); }
    }
    rt.fallback(a)
}

/// `Match.Extension.getMatcherInfo?` first erases macro scopes and requires a final `match_` string.
fn matcher_name(mut name: Ref) -> bool {
    let mut last = name;
    while !last.is_scalar() && last.tag() == 2 { last = last.field(0); }
    if !last.is_scalar() && last.tag() == 1 && last.field(1).bytes() == b"_hyg" {
        while !name.is_scalar() {
            let parent = name.field(0);
            if name.tag() == 1 && name.field(1).bytes() == b"_@" {
                name = parent;
                break;
            }
            name = parent;
        }
    }
    !name.is_scalar() && name.tag() == 1 && name.field(1).bytes().starts_with(b"match_")
}

/// Matcher queries inspect the application spine, then consult the caller's environment before testing arity.
fn matcher_app<C: Core, const BOOLEAN: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let none = if BOOLEAN { 0 } else { bx(0) as u64 };
    let (mut head, mut count) = (unsafe { arg(a, 1) }, 0usize);
    while tag_of(rt, head)? == APP { head = field(rt, head, 0)?; count += 1; }
    if tag_of(rt, head)? != CONST { return Ok(none); }
    let name = field(rt, head, 0)?;
    if !matcher_name(name) { return Ok(none); }
    let info = owned(rt.call_borrowing(rt.host.fns.matcher_info_core, &[a[0], name.raw() as u64]))?;
    if info.borrow().is_scalar() { return Ok(none); }
    let matcher = info.borrow().field(0);
    let (parameters, discriminants) = (matcher.field(0), matcher.field(1));
    let alternatives = matcher.field(2).array_size();
    // Non-scalar naturals exceed any application spine; subtraction avoids overflow of Lean's arity sum.
    let enough = parameters.is_scalar() && discriminants.is_scalar()
        && count.checked_sub(parameters.unbox()).and_then(|n| n.checked_sub(1))
            .and_then(|n| n.checked_sub(discriminants.unbox())).is_some_and(|n| n >= alternatives);
    if BOOLEAN { Ok(u64::from(enough)) }
    else if enough { done(info) }
    else { Ok(none) }
}

fn constructor_result<C: Core>(rt: &mut Rt<H<C>>, e: Ref, state: Ref, arguments: bool) -> R<u64> {
    let (mut head, mut n) = (e, 0usize);
    while tag_of(rt, head)? == APP { head = field(rt, head, 0)?; n += 1; }
    if tag_of(rt, head)? != CONST { return answer(0); }
    let env = state.cell(rt).field(0).to_owned();
    let name = field(rt, head, 0)?;
    let Some(constant) = super::super::env::lookup_constant(rt, env.borrow().raw(), name.raw())? else { return answer(0); };
    let info = unsafe { Ref::from_raw(constant.0) };
    if info.tag() != 6 { return answer(0); }
    let val = info.field(0);
    let (params, fields) = (val.field(3), val.field(4));
    if params.unbox() + fields.unbox() != n { return answer(0); }
    let result = if arguments {
        let mut args = Vec::with_capacity(n);
        let mut cursor = e;
        for _ in 0..n {
            args.push(field(rt, cursor, 1)?.to_owned());
            cursor = field(rt, cursor, 0)?;
        }
        args.reverse();
        Obj::ctor(0, [val.to_owned(), Obj::array(args.into_iter())], 0)
    } else { val.to_owned() };
    done(io_ok(Obj::ctor(1, [result], 0)))
}

fn is_constructor_app_core<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    constructor_result(rt, unsafe { arg(a, 0) }, unsafe { arg(a, a.len() - 2) }, false)
}

fn constructor_app<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let converted = owned(rt.call_borrowing(rt.host.fns.lit_to_ctor, a))?;
    if converted.borrow().tag() != 0 { return done(converted); }
    constructor_result(rt, converted.borrow().field(0), unsafe { arg(a, 4) }, true)
}

/// `isOffset?` matches only successor and addition applications. Annotation heads use Lean's
/// `match_expr` cleanup before matching, and recognized offsets retain its evaluation and instance checks.
fn offset<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (mut head, mut arity) = (unsafe { arg(a, 0) }, 0usize);
    loop {
        match tag_of(rt, head)? {
            APP => { head = field(rt, head, 0)?; arity += 1; }
            MDATA => head = field(rt, head, 1)?,
            _ => break,
        }
    }
    let candidate = if tag_of(rt, head)? == CONST {
        let name = field(rt, head, 0)?;
        if !name.is_scalar() && name.tag() == 1 {
            let parent = name.field(0);
            let leaf = name.field(1).bytes();
            if parent.is_scalar() {
                matches!(leaf, b"outParam" | b"semiOutParam" | b"optParam" | b"autoParam")
            } else if parent.tag() == 1 && parent.field(0).same(Ref::scalar(0)) {
                matches!((parent.field(1).bytes(), leaf, arity),
                    (b"Nat", b"succ", 1) | (b"Nat", b"add", 2) |
                    (b"Add", b"add", 4) | (b"HAdd", b"hAdd", 6))
            } else { false }
        } else { false }
    } else { false };
    if candidate { rt.fallback(a) } else { answer(0) }
}

/// `constructorApp'?` and `isConstructorApp'?` try offsets before literals and WHNF. Every reduction and
/// instance comparison uses the caller's MetaM callbacks, including the exception boundary around WHNF.
fn constructor_prime<C: Core, const ARGUMENTS: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let [offset_fn, whnf, mk_nat_lit, mk_nat_add] = rt.host.fns.constructor_prime;
    let offset = owned(rt.call_borrowing(offset_fn, a))?;
    if offset.borrow().tag() != 0 { return done(offset); }
    let option = offset.borrow().field(0);
    if !option.is_scalar() {
        let pair = option.field(0);
        let (base, k) = (pair.field(0), pair.field(1));
        if k.same(Ref::scalar(0)) { return answer(0); }
        let name = unsafe { Obj::from_raw(lean_rt::images::mk_name("Nat.succ")) };
        let mut query = [0; 6]; query.copy_from_slice(a); query[0] = name.borrow().raw() as u64;
        let get_const = rt.host.fns.grind_classify[0];
        let info = owned(rt.call_borrowing(get_const, &query))?;
        if info.borrow().tag() != 0 { return done(info); }
        let info = info.borrow().field(0);
        if info.tag() != 6 { return answer(0); }
        let value = info.field(0);
        let result = if ARGUMENTS {
            let argument = if k.same(Ref::scalar(1)) { base.to_owned() } else {
                let previous = if k.is_scalar() { Obj::scalar(k.unbox() - 1) }
                    else { unsafe { Obj::from_raw(lean_rt::prims::num::mk_nat(lean_rt::prims::num::big(k.raw()) - 1)) } };
                let literal = owned(rt.call_borrowing(mk_nat_lit, &[previous.borrow().raw() as u64]))?;
                owned(rt.call_borrowing(mk_nat_add, &[base.raw() as u64, literal.borrow().raw() as u64]))?
            };
            Obj::ctor(0, [value.to_owned(), Obj::array([argument].into_iter())], 0)
        } else { value.to_owned() };
        return done(io_ok(Obj::ctor(1, [result], 0)));
    }
    let converted = owned(rt.call_borrowing(rt.host.fns.lit_to_ctor, a))?;
    if converted.borrow().tag() != 0 { return done(converted); }
    let direct = owned(constructor_result(rt, converted.borrow().field(0), unsafe { arg(a, 4) }, ARGUMENTS))?;
    if direct.borrow().tag() != 0 || !direct.borrow().field(0).is_scalar() { return done(direct); }
    let normalized = owned(rt.call_borrowing(whnf, a))?;
    if normalized.borrow().tag() != 0 { return answer(0); }
    let mut query = [0; 6]; query.copy_from_slice(a);
    query[0] = normalized.borrow().field(0).raw() as u64;
    let converted = owned(rt.call_borrowing(rt.host.fns.lit_to_ctor, &query))?;
    if converted.borrow().tag() != 0 { return answer(0); }
    constructor_result(rt, converted.borrow().field(0), unsafe { arg(a, 4) }, ARGUMENTS)
}

fn atom<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, e: Ref, n: usize, ctx: &[u64]) -> R<u64> {
    let t = tag_of(rt, e)?;
    let mut a = [0; 7];
    a[0] = field(rt, e, 0)?.raw() as u64;
    let (f, len) = if t == CONST {
        a[1] = field(rt, e, 1)?.raw() as u64;
        a[2..].copy_from_slice(ctx);
        (rt.host.fns.classify[0], 7)
    } else {
        a[1..6].copy_from_slice(ctx);
        (rt.host.fns.classify[if t == FVAR { 1 } else { 2 }], 6)
    };
    let ty = owned(rt.call_borrowing(f, &a[..len]))?;
    if ty.borrow().tag() != 0 { return done(ty); }
    a[0] = ty.borrow().field(0).raw() as u64;
    a[1] = Ref::scalar(n).raw() as u64;
    a[2..].copy_from_slice(ctx);
    let f = rt.host.fns.classify[if PROOF { 3 } else { 4 }];
    rt.call_borrowing(f, &a)
}

fn quick<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let f = rt.current();
    let mut e = unsafe { arg(args, 0) };
    loop {
        match tag_of(rt, e)? {
            BVAR | PROJ => return answer(2),
            SORT | 9 => return answer(0),
            LAM if !PROOF => return answer(0),
            FORALL if PROOF => return answer(0),
            LAM | FORALL => e = field(rt, e, 2)?,
            LET => e = field(rt, e, 3)?,
            MDATA => e = field(rt, e, 1)?,
            CONST | FVAR | MVAR => return atom::<C, PROOF>(rt, e, 0, &args[1..]),
            _ => {
                let mut a = [0; 6];
                a.copy_from_slice(args);
                a[0] = e.raw() as u64;
                return original(rt, f, &a);
            }
        }
    }
}

fn quick_app<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let f = rt.current();
    let (mut e, n) = unsafe { (arg(args, 0), arg(args, 1)) };
    if !n.is_scalar() { return original(rt, f, args); }
    let mut n = n.unbox();
    loop {
        match tag_of(rt, e)? {
            APP if n < usize::MAX >> 1 => { e = field(rt, e, 0)?; n += 1; }
            MDATA => e = field(rt, e, 1)?,
            LET => e = field(rt, e, 3)?,
            LAM if n != 0 => { e = field(rt, e, 2)?; n -= 1; }
            LAM if !PROOF => return answer(0),
            CONST | FVAR | MVAR => return atom::<C, PROOF>(rt, e, n, &args[2..]),
            LAM | APP => {
                let mut a = [0; 7];
                a.copy_from_slice(args);
                a[0] = e.raw() as u64;
                a[1] = Ref::scalar(n).raw() as u64;
                return original(rt, f, &a);
            }
            _ => return answer(2),
        }
    }
}

fn always_zero<C: Core>(rt: &mut Rt<H<C>>, u: Ref) -> R<bool> {
    if u.is_scalar() { return Ok(true); }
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

/// `isProp` uses the approximate classifier first, then infers and reduces the type only for `undef`.
fn is_prop<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let quick = owned(rt.call_borrowing(rt.host.fns.grind_classify[3], a))?;
    if quick.borrow().tag() != 0 { return done(quick); }
    match quick.borrow().field(0).unbox() {
        0 => return answer(0),
        1 => return answer(1),
        _ => {}
    }
    let ty = owned(rt.call_borrowing(rt.host.fns.grind_proof[0], a))?;
    if ty.borrow().tag() != 0 { return done(ty); }
    let mut args = [0; 6]; args.copy_from_slice(a);
    args[0] = ty.borrow().field(0).raw() as u64;
    let normalized = owned(rt.call_borrowing(rt.host.fns.proposition_whnf, &args))?;
    if normalized.borrow().tag() != 0 { return done(normalized); }
    let ty = normalized.borrow().field(0);
    if tag_of(rt, ty)? != SORT { return answer(0); }
    // On a sort, `isArrowProp type 0` performs the same universe instantiation and zero test.
    let mut sort_args = [0; 7];
    sort_args[0] = ty.raw() as u64; sort_args[1] = bx(0) as u64;
    sort_args[2..].copy_from_slice(&a[1..]);
    rt.call_borrowing(rt.host.fns.classify[4], &sort_args)
}

/// `isProof` asks its approximate classifier before inferring the type and testing whether it is a proposition.
fn is_proof<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let quick = owned(rt.call_borrowing(rt.host.fns.grind_classify[4], a))?;
    if quick.borrow().tag() != 0 { return done(quick); }
    match quick.borrow().field(0).unbox() {
        0 => return answer(0),
        1 => return answer(1),
        _ => {}
    }
    let ty = owned(rt.call_borrowing(rt.host.fns.grind_proof[0], a))?;
    if ty.borrow().tag() != 0 { return done(ty); }
    let mut args = [0; 6]; args.copy_from_slice(a);
    args[0] = ty.borrow().field(0).raw() as u64;
    rt.call_borrowing(rt.host.fns.grind_proof[1], &args)
}

fn arrow_prop<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let f = rt.current();
    let (mut e, n) = unsafe { (arg(args, 0), arg(args, 1)) };
    if !n.is_scalar() { return original(rt, f, args); }
    let mut n = n.unbox();
    loop {
        match tag_of(rt, e)? {
            SORT if n == 0 => {
                let u = field(rt, e, 0)?;
                let data = if u.is_scalar() { 0 }
                    else if u.is_external() { super::super::handles::level_data(rt, u)? }
                    else { u.scalar_field::<u64>(u.num_objs(), 0) };
                if data & (1 << 32) == 0 { return answer(usize::from(always_zero(rt, u)?)); }
                let mut a = [0; 7];
                a.copy_from_slice(args);
                a[0] = e.raw() as u64; a[1] = bx(0) as u64;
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

fn never_zero<C: Core>(rt: &mut Rt<H<C>>, u: Ref) -> R<bool> {
    if u.is_scalar() { return Ok(false); }
    Ok(match tag_of(rt, u)? {
        1 => true,
        2 => {
            let a = field(rt, u, 0)?;
            let b = field(rt, u, 1)?;
            never_zero(rt, a)? || never_zero(rt, b)?
        }
        3 => { let b = field(rt, u, 1)?; never_zero(rt, b)? }
        _ => false,
    })
}

fn root_name(n: Ref, text: &[u8]) -> bool {
    !n.is_scalar() && n.tag() == 1 && n.field(0).same(Ref::scalar(0)) && n.field(1).bytes() == text
}

fn check_prop<C: Core>(rt: &mut Rt<H<C>>, mut e: Ref) -> R<usize> {
    loop {
        match tag_of(rt, e)? {
            SORT => {
                let u = field(rt, e, 0)?;
                return Ok(if never_zero(rt, u)? { 0 } else if u.is_scalar() || tag_of(rt, u)? == 0 { 1 } else { 2 });
            }
            APP => {
                let f = field(rt, e, 0)?;
                if tag_of(rt, f)? != CONST || !root_name(field(rt, f, 0)?, b"outParam") { return Ok(2); }
                e = field(rt, e, 1)?;
            }
            _ => return Ok(2),
        }
    }
}

/// `isArrowProposition'` resolves a result bound variable through the peeled binders' types.
fn arrow_proposition<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let (mut e, n) = unsafe { (arg(args, 0), arg(args, 1)) };
    if !n.is_scalar() { let f = rt.current(); return original(rt, f, args); }
    let mut n = n.unbox();
    let mut binders = Vec::new();
    loop {
        match tag_of(rt, e)? {
            FORALL if n != 0 => { binders.push(field(rt, e, 1)?); e = field(rt, e, 2)?; n -= 1; }
            LET => { binders.push(field(rt, e, 1)?); e = field(rt, e, 3)?; }
            MDATA => e = field(rt, e, 1)?,
            BVAR if n == 0 => {
                let idx = field(rt, e, 0)?;
                if !idx.is_scalar() { return answer(2); }
                let idx = idx.unbox();
                return match binders.len().checked_sub(idx + 1) {
                    Some(i) => answer(check_prop(rt, binders[i])?),
                    None => answer(2),
                };
            }
            _ if n == 0 => {
                let mut a = [0; 6];
                a[0] = e.raw() as u64; a[1..].copy_from_slice(&args[2..]);
                return rt.call_borrowing(rt.host.fns.grind_classify[3], &a);
            }
            _ => return answer(2),
        }
    }
}

fn result_type<C: Core>(rt: &mut Rt<H<C>>, ty: Ref, ctx: &[u64]) -> R<u64> {
    let mut head = ty;
    while tag_of(rt, head)? == APP { head = field(rt, head, 0)?; }
    if tag_of(rt, head)? == CONST && root_name(field(rt, head, 0)?, b"Decidable") { return answer(2); }
    let mut a = [0; 6]; a[0] = ty.raw() as u64; a[1..].copy_from_slice(ctx);
    let out = owned(rt.call_borrowing(rt.host.fns.grind_classify[3], &a))?;
    if out.borrow().tag() != 0 { return done(out); }
    let prop = out.borrow().field(0).unbox();
    drop(out);
    if prop != 0 { return answer(if prop == 1 { 1 } else { 3 }); }
    if matches!(tag_of(rt, ty)?, SORT | FORALL) { return answer(0); }
    if tag_of(rt, head)? != CONST { return answer(3); }
    let name = field(rt, head, 0)?;
    a[0] = name.raw() as u64;
    let out = owned(rt.call_borrowing(rt.host.fns.grind_classify[0], &a))?;
    if out.borrow().tag() != 0 { return done(out); }
    let inductive = out.borrow().field(0).tag() == 5;
    drop(out);
    answer(if inductive { 0 } else { 3 })
}

fn grind_quick<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let mut e = unsafe { arg(args, 0) };
    let mut lambda = false;
    let result = loop {
        match tag_of(rt, e)? {
            SORT | FORALL | 9 => break answer(0),
            BVAR | MVAR | PROJ => break answer(3),
            MDATA => e = field(rt, e, 1)?,
            LET => e = field(rt, e, 3)?,
            LAM => { lambda = true; e = field(rt, e, 2)?; }
            CONST | FVAR | APP => {
                let mut head = e;
                let mut rev = Vec::new();
                while tag_of(rt, head)? == APP { rev.push(field(rt, head, 1)?); head = field(rt, head, 0)?; }
                let t = tag_of(rt, head)?;
                let typed = if t == CONST {
                    let name = field(rt, head, 0)?;
                    let mut a = [0; 6]; a[0] = name.raw() as u64; a[1..].copy_from_slice(&args[1..]);
                    let info = owned(rt.call_borrowing(rt.host.fns.grind_classify[0], &a))?;
                    if info.borrow().tag() != 0 { return done(info); }
                    let value = info.borrow().field(0);
                    let levels = field(rt, head, 1)?;
                    let ty = owned(rt.call_borrowing(rt.host.fns.grind_classify[1], &[value.raw() as u64, levels.raw() as u64]))?;
                    drop(info);
                    io_ok(ty).erase()
                } else if t == FVAR {
                    let mut a = [0; 6]; a[0] = field(rt, head, 0)?.raw() as u64; a[1..].copy_from_slice(&args[1..]);
                    owned(rt.call_borrowing(rt.host.fns.grind_classify[2], &a))?
                } else { break answer(3); };
                if typed.borrow().tag() != 0 { return done(typed); }
                let mut ty = typed.borrow().field(0);
                let mut i = 0;
                while i < rev.len() {
                    match tag_of(rt, ty)? {
                        FORALL => { ty = field(rt, ty, 2)?; i += 1; }
                        MDATA => ty = field(rt, ty, 1)?,
                        _ => break,
                    }
                }
                let out = if i != rev.len() { answer(3) }
                    else if !rev.is_empty() && tag_of(rt, ty)? == BVAR {
                        let idx = field(rt, ty, 0)?;
                        if idx.is_scalar() && idx.unbox() < i { result_type(rt, rev[idx.unbox()], &args[1..]) } else { answer(3) }
                    } else { result_type(rt, ty, &args[1..]) };
                break out;
            }
            _ => unreachable!("expression constructor"),
        }
    };
    let result = owned(result)?;
    if !lambda || result.borrow().tag() != 0 { return done(result); }
    let value = result.borrow().field(0).unbox();
    drop(result);
    answer(if matches!(value, 1 | 3) { value } else { 0 })
}

/// Lean's proof/decidable dispatch, retaining its type inference, proposition test and WHNF query.
fn grind_proof<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let quick = owned(grind_quick(rt, args))?;
    if quick.borrow().tag() != 0 { return done(quick); }
    let kind = quick.borrow().field(0).unbox();
    drop(quick);
    if kind == 0 { return answer(0); }
    let helpers = rt.host.fns.grind_proof;
    let typed = owned(rt.call_borrowing(helpers[0], args))?;
    if typed.borrow().tag() != 0 { return done(typed); }
    let ty = typed.borrow().field(0);
    let proof = |ty: Ref| done(io_ok(Obj::ctor(1, [ty.to_owned()], 0)));
    if kind == 1 { return proof(ty); }
    let mut call_args = [0; 6];
    call_args.copy_from_slice(args);
    call_args[0] = ty.raw() as u64;
    let prop = owned(rt.call_borrowing(helpers[1], &call_args))?;
    if prop.borrow().tag() != 0 { return done(prop); }
    let is_prop = prop.borrow().field(0).unbox() != 0;
    drop(prop);
    if is_prop { return proof(ty); }
    let decidable = owned(rt.call_borrowing(helpers[2], &call_args))?;
    if decidable.borrow().tag() != 0 { return done(decidable); }
    let option = decidable.borrow().field(0);
    if option.is_scalar() { answer(0) }
    else { done(io_ok(Obj::ctor(2, [option.field(0).to_owned()], 0))) }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Lean.Meta.isMatcherAppCore?", matcher_app::<C, false>, Own::Borrow);
    rt.over("Lean.Meta.isMatcherAppCore", matcher_app::<C, true>, Own::Borrow);
    rt.over("Lean.Meta.litToCtor", lit_to_ctor, Own::Borrow);
    rt.over("Lean.Meta.constructorApp?", constructor_app, Own::Borrow);
    rt.over("Lean.Meta.isOffset?", offset, Own::Borrow);
    rt.over("Lean.Meta.constructorApp'?", constructor_prime::<C, true>, Own::Borrow);
    rt.over("Lean.Meta.isConstructorApp'?", constructor_prime::<C, false>, Own::Borrow);
    rt.over("Lean.Meta.isConstructorAppCore?", is_constructor_app_core, Own::Borrow);
    rt.over("Lean.Meta.isConstructorAppCore?._redArg", is_constructor_app_core, Own::Borrow);
    rt.over("Lean.Meta.isProp", is_prop, Own::Borrow);
    rt.over("Lean.Meta.isProof", is_proof, Own::Borrow);
    rt.over("Lean.Meta.isPropQuick", quick::<C, false>, Own::Borrow);
    rt.over("Lean.Meta.isProofQuick", quick::<C, true>, Own::Borrow);
    rt.over("_private.Lean.Meta.InferType.0.Lean.Meta.isPropQuickApp", quick_app::<C, false>, Own::Borrow);
    rt.over("_private.Lean.Meta.InferType.0.Lean.Meta.isProofQuickApp", quick_app::<C, true>, Own::Borrow);
    rt.over("_private.Lean.Meta.InferType.0.Lean.Meta.isArrowProp", arrow_prop, Own::Borrow);
    rt.over("_private.Lean.Meta.InferType.0.Lean.Meta.isArrowProposition", arrow_proposition, Own::Borrow);
    rt.over("_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.isProofOrDecidableQuick", grind_quick, Own::Borrow);
    rt.over("_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.isProofOrDecidable", grind_proof, Own::Borrow);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Lean's constructor of tag `t` on the owned raw `fields`.
    fn raw_build<C: Core>(rt: &mut Rt<H<C>>, t: usize, fields: &[O]) -> O {
        build(rt, t, fields.iter().map(|&o| unsafe { Obj::from_raw(o) }).collect::<Vec<_>>(), &[]).unwrap().into_raw()
    }

    fn eq_raw<C: Core>(rt: &mut Rt<H<C>>, a: O, b: O, binders: bool) -> R<bool> {
        eq(rt, term(unsafe { Ref::from_raw(a) }), term(unsafe { Ref::from_raw(b) }), binders)
    }
    use lean_rt::interp::{Kind, Prim};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn matcher_queries_follow_environment_versions_and_exact_arity() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let environment_root = super::super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
            let environment = environment_root.0;
            let add = super::super::super::fun(rt, "Lean.Meta.Match.Extension.addMatcherInfo");
            let default = super::super::super::fun(rt, "Lean.Meta.Match.instInhabitedMatcherInfo");
            let info = rt.call(default, &[]).unwrap() as O;
            let mut pool = Vec::new();
            for n in ["MatcherTest.match_1", "MatcherTest.regular", "MatcherTest.match_1._@.Scopes._hyg.1", "MatcherTest.match_1.1", "MatcherTest.match_1._@.Scopes._hyg.1.2", "MatcherTest.match_1._hyg.1", "MatcherTest.match_"] {
                let name = lean_rt::images::mk_name(n);
                let updated = rt.call_borrowing(add, &[environment as u64, name as u64, info as u64]).unwrap() as O;
                let head = rt.call(rt.host.hs.expr_ctor[CONST], &[name as u64, bx(0) as u64]).unwrap() as O;
                let mut e = head;
                for _ in 0..4 {
                    for env in [environment, updated] {
                        for (query, boolean) in [("Lean.Meta.isMatcherAppCore?", false), ("Lean.Meta.isMatcherAppCore", true)] {
                            let f = super::super::super::fun(rt, query);
                            let args = [env as u64, e as u64];
                            let actual = rt.call_borrowing(f, &args).unwrap();
                            for (p, &a) in rt.fns[f as usize].head.as_ref().unwrap().params.iter().zip(&args) {
                                if !p.borrow { inc(a as O); }
                            }
                            let expected = rt.call_ir(f, &args).unwrap();
                            if boolean { assert_eq!(actual, expected); }
                            else {
                                assert_eq!(is_scalar(actual as O), is_scalar(expected as O));
                                if !is_scalar(actual as O) {
                                    assert_eq!(unsafe { ctor_get(actual as O, 0) }, unsafe { ctor_get(expected as O, 0) });
                                }
                                dec(actual as O); dec(expected as O);
                            }
                        }
                    }
                    pool.push(e);
                    inc(e);
                    let argument = mk_bvar(rt, 0).unwrap().into_raw();
                    e = raw_build(rt, APP, &[e, argument]);
                }
                dec(e); dec(updated);
            }
            for e in pool { dec(e); }
            dec(info);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn classifiers_match_lean_on_binder_spines_and_universe_shapes() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st.prop();
            let one = elab.m.st.lv.mk(crate::level::LNode::Succ(crate::level::LevelStore::ZERO));
            let type_ = elab.m.st.sort(one);
            let arrow = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, prop, prop);
            let bvar = elab.m.st.bvar(0);
            let identity = elab.m.st.lam(crate::name::Name::ANON, crate::expr::BI::Default, prop, bvar);
            let atom_names: Vec<_> = [prop, type_, arrow, prop, prop, prop, prop].into_iter().enumerate().map(|(i, ty)| {
                let text = format!("ClassifierTest.c{i}");
                let name = elab.m.st.names.of(&text);
                let kind = match i {
                    0 | 1 => crate::env::Kind::Axiom,
                    2 => crate::env::Kind::Def { value: identity, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false },
                    _ => crate::env::Kind::Ctor { induct: crate::name::Name::ANON, cidx: 0, nparams: (i as u32 - 3) / 2, nfields: (i as u32 - 3) % 2 },
                };
                elab.m.add_const(crate::env::Const { name, lparams: vec![], ty, kind, unsafe_: false }, crate::modules::Exported::AsIs);
                text
            }).collect();
            let proposition_name = elab.m.st.names.of("ClassifierTest.c0");
            let proposition = elab.m.st.cnst(proposition_name, &[]);
            let decidable_name = elab.m.st.names.of("Decidable");
            let decidable_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, prop, type_);
            let decidable = elab.m.st.cnst(decidable_name, &[]);
            let decision_type = elab.m.st.app(decidable, proposition);
            let mut proof_terms = vec![prop, identity];
            for (text, ty) in [("Decidable", decidable_type), ("ClassifierTest.proof", proposition), ("ClassifierTest.decision", decision_type)] {
                let name = elab.m.st.names.of(text);
                elab.m.add_const(crate::env::Const { name, lparams: vec![], ty, kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
                proof_terms.push(elab.m.st.cnst(name, &[]));
            }
            for (suffix, value) in [("Prop", prop), ("Type", type_)] {
                let alias = elab.m.st.names.of(&format!("ClassifierTest.alias{suffix}"));
                let two = elab.m.st.lv.mk(crate::level::LNode::Succ(one));
                let sort_two = elab.m.st.sort(two);
                let alias_type = if suffix == "Prop" { type_ } else { sort_two };
                elab.m.add_const(crate::env::Const { name: alias, lparams: vec![], ty: alias_type,
                    kind: crate::env::Kind::Def { value, hints: crate::env::Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, unsafe_: false }, crate::modules::Exported::AsIs);
                let ty = elab.m.st.cnst(alias, &[]);
                let name = elab.m.st.names.of(&format!("ClassifierTest.typedBy{suffix}"));
                elab.m.add_const(crate::env::Const { name, lparams: vec![], ty,
                    kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
                proof_terms.push(elab.m.st.cnst(name, &[]));
            }
            let consume_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, proposition, type_);
            let consume_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, proposition, consume_type);
            let consume = elab.m.st.names.of("ClassifierTest.consume");
            elab.m.add_const(crate::env::Const { name: consume, lparams: vec![], ty: consume_type, kind: crate::env::Kind::Axiom, unsafe_: false }, crate::modules::Exported::AsIs);
            let consume = elab.m.st.cnst(consume, &[]);
            let repeated_proof = *proof_terms.iter().nth(3).unwrap();
            let repeated_proof = elab.m.st.apps(consume, &[repeated_proof, repeated_proof]);
            let nat = elab.m.st.names.of("Nat");
            let zero = elab.m.st.names.of("Nat.zero");
            let succ = elab.m.st.names.of("Nat.succ");
            elab.m.add_const(crate::env::Const { name: nat, lparams: vec![], ty: type_, unsafe_: false,
                kind: crate::env::Kind::Induct { nparams: 0, nindices: 0, all: vec![nat], ctors: vec![zero, succ],
                    is_rec: true, reflexive: false, nnested: 0 } }, crate::modules::Exported::AsIs);
            let nat_type = elab.m.st.cnst(nat, &[]);
            elab.m.add_const(crate::env::Const { name: zero, lparams: vec![], ty: nat_type, unsafe_: false,
                kind: crate::env::Kind::Ctor { induct: nat, cidx: 0, nparams: 0, nfields: 0 } }, crate::modules::Exported::AsIs);
            let succ_type = elab.m.st.pi(crate::name::Name::ANON, crate::expr::BI::Default, nat_type, nat_type);
            elab.m.add_const(crate::env::Const { name: succ, lparams: vec![], ty: succ_type, unsafe_: false,
                kind: crate::env::Kind::Ctor { induct: nat, cidx: 1, nparams: 0, nfields: 1 } }, crate::modules::Exported::AsIs);
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let natives: &[(&str, Prim<H<Native>>, usize)] = &[
                ("Lean.Meta.isPropQuick", quick::<Native, false>, 6),
                ("Lean.Meta.isProofQuick", quick::<Native, true>, 6),
                ("_private.Lean.Meta.InferType.0.Lean.Meta.isPropQuickApp", quick_app::<Native, false>, 7),
                ("_private.Lean.Meta.InferType.0.Lean.Meta.isProofQuickApp", quick_app::<Native, true>, 7),
                ("_private.Lean.Meta.InferType.0.Lean.Meta.isArrowProp", arrow_prop, 7),
                ("_private.Lean.Meta.InferType.0.Lean.Meta.isArrowProposition", arrow_proposition, 7),
                ("_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.isProofOrDecidableQuick", grind_quick, 6),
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
            let mut pool = vec![mk_bvar(rt, 0).unwrap().into_raw(), mk_bvar(rt, 1).unwrap().into_raw()];
            for &u in &levels {
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[SORT], &[u as u64]).unwrap() as O);
            }
            for u in [crate::level::LevelStore::ZERO] {
                let handle = super::super::super::handles::level(&mut rt.host, u).into_raw();
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[SORT], &[handle as u64]).unwrap() as O);
            }
            for name in atom_names {
                let name = lean_rt::images::mk_name(&name);
                pool.push(rt.call(rt.host.hs.expr_ctor[CONST], &[name as u64, bx(0) as u64]).unwrap() as O);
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
            let mctx = super::super::super::state::initial(rt, &[]).unwrap();
            // Lean's default `Meta.State`, of every field Lean's code reads, with the initial metavariable context.
            let meta_state = {
                let f = super::super::super::fun(rt, "Lean.Meta.instInhabitedState");
                let f: lean_rt::typed::Fun<(), Obj<lean::MetaState>> = rt.typed_fn(f);
                let mut state = rt.call_fn(f, ()).unwrap().into_mut();
                state.set_mctx(unsafe { Obj::from_raw(mctx).cast() });
                rt.new_ref(state.into_obj()).into_raw()
            };
            let meta_ctx_fn = rt.find(lean_rt::images::mk_name("Lean.Meta.instInhabitedContext")).unwrap();
            let meta_ctx = rt.call(meta_ctx_fn, &[]).unwrap() as O;
            let env_root = super::super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
            let env = env_root.0;
            let empty = rt.call(rt.host.fns.phm_empty, &[bx(0) as u64; 4]).unwrap() as O;
            let core_state = unsafe {
                let cache = alloc_ctor(0, 2, 0);
                inc(empty); ctor_set(cache, 0, empty); ctor_set(cache, 1, empty);
                let state = alloc_ctor(0, 9, 0);
                for i in 0..9 { ctor_set(state, i, bx(0)); }
                let generator = alloc_ctor(0, 2, 0);
                ctor_set(generator, 0, lean_rt::images::mk_name("_uniq"));
                ctor_set(generator, 1, bx(1));
                ctor_set(state, 2, generator);
                inc(env); ctor_set(state, 0, env); ctor_set(state, 5, cache);
                alloc_cell(REF, state, bx(0))
            };
            let options = rt.call(rt.host.fns.options_empty, &[]).unwrap() as O;
            let core_ctx = unsafe {
                let cold = alloc_ctor(0, 12, 0);
                for i in 0..12 { ctor_set(cold, i, bx(0)); }
                ctor_set(cold, 2, options); ctor_set(cold, 3, bx(1000));
                let ctx = alloc_ctor(0, 3, 2);
                ctor_set(ctx, 0, cold); ctor_set(ctx, 1, bx(0)); ctor_set(ctx, 2, bx(0));
                *ctor_scalar(ctx, 3, 0) = 0; *ctor_scalar(ctx, 3, 1) = 0;
                ctx
            };
            for (name, native) in [("Lean.Meta.isProp", is_prop::<Native> as lean_rt::interp::Prim<H<Native>>),
                ("Lean.Meta.isProof", is_proof::<Native>)] {
                let prop_fn = super::super::super::fun(rt, name);
                for &e in &proof_terms {
                    let e = super::super::super::handles::expr(&mut rt.host, e).into_raw();
                    let args = [e as u64, meta_ctx as u64, meta_state as u64, core_ctx as u64, core_state as u64, 0];
                    let expected = original(rt, prop_fn, &args).unwrap() as O;
                    let actual = native(rt, &args).unwrap() as O;
                    unsafe {
                        assert_eq!(tag(expected), 0);
                        assert_eq!(tag(actual), 0);
                        assert_eq!(ctor_get(expected, 0), ctor_get(actual, 0));
                    }
                    dec(expected); dec(actual); dec(e);
                }
            }
            let proof_fn = super::super::super::fun(rt, "_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.isProofOrDecidable");
            for &e in &proof_terms {
                let e = super::super::super::handles::expr(&mut rt.host, e).into_raw();
                let args = [e as u64, meta_ctx as u64, meta_state as u64, core_ctx as u64, core_state as u64, 0];
                rt.fns[proof_fn as usize].kind = Kind::Ir;
                rt.fns[proof_fn as usize].host = false;
                let expected = rt.call_borrowing(proof_fn, &args).unwrap() as O;
                rt.fns[proof_fn as usize].kind = Kind::Prim(grind_proof, Own::Borrow);
                rt.fns[proof_fn as usize].host = true;
                let actual = rt.call_borrowing(proof_fn, &args).unwrap() as O;
                unsafe {
                    assert_eq!(tag(expected), 0);
                    assert_eq!(tag(actual), 0);
                    let (x, y) = (ctor_get(actual, 0), ctor_get(expected, 0));
                    assert_eq!(obj_tag(x), obj_tag(y));
                    if !is_scalar(x) { assert!(eq_raw(rt, ctor_get(x, 0), ctor_get(y, 0), true).unwrap()); }
                }
                dec(actual); dec(expected);
            }
            let mark_fn = super::super::super::fun(rt, "_private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.markNestedSubsingletons.visit");
            let mut mark_terms = Vec::new();
            for &e in &proof_terms {
                mark_terms.push(super::super::super::handles::expr(&mut rt.host, e).into_raw());
            }
            mark_terms.push(super::super::super::handles::expr(&mut rt.host, repeated_proof).into_raw());
            for &e in &mark_terms.clone() {
                let mdata = rt.call_borrowing(rt.host.hs.expr_ctor[MDATA], &[bx(0) as u64, e as u64]).unwrap() as O;
                mark_terms.push(mdata);
            }
            let make_ref = || unsafe {
                let map = alloc_ctor(0, 2, 0);
                ctor_set(map, 0, bx(0));
                ctor_set(map, 1, lean_rt::prims::array::mk_array(&[bx(0); 16]));
                alloc_cell(REF, map, bx(0))
            };
            for &e in &mark_terms {
                let (expected_cache, actual_cache) = (make_ref(), make_ref());
                let mut args = [e as u64, expected_cache as u64, bx(0) as u64, bx(0) as u64, bx(0) as u64, bx(0) as u64, bx(0) as u64, meta_ctx as u64, meta_state as u64, core_ctx as u64, core_state as u64, 0];
                rt.fns[mark_fn as usize].kind = Kind::Ir;
                rt.fns[mark_fn as usize].host = false;
                let expected = rt.call_borrowing(mark_fn, &args).unwrap() as O;
                rt.fns[mark_fn as usize].kind = Kind::Prim(super::super::mark::visit, Own::Borrow);
                rt.fns[mark_fn as usize].host = true;
                args[1] = actual_cache as u64;
                let actual = rt.call_borrowing(mark_fn, &args).unwrap() as O;
                unsafe {
                    assert_eq!(tag(expected), 0);
                    assert_eq!(tag(actual), 0);
                    assert!(eq_raw(rt, ctor_get(actual, 0), ctor_get(expected, 0), true).unwrap());
                    let x = super::super::sharing::pointer_find(Ref::from_raw(expected_cache).cell(rt), Ref::from_raw(e)).map(Ref::raw);
                    let y = super::super::sharing::pointer_find(Ref::from_raw(actual_cache).cell(rt), Ref::from_raw(e)).map(Ref::raw);
                    assert_eq!(ctor_get(*cell_val(expected_cache), 0), ctor_get(*cell_val(actual_cache), 0));
                    assert_eq!(x.is_some(), y.is_some());
                    if let (Some(x), Some(y)) = (x, y) { assert!(eq_raw(rt, x, y, true).unwrap()); }
                }
                // A second visit must return the cached object itself.
                let again = rt.call_borrowing(mark_fn, &args).unwrap() as O;
                unsafe { assert_eq!(ctor_get(actual, 0), ctor_get(again, 0)); }
                dec(again); dec(actual); dec(expected); dec(actual_cache); dec(expected_cache);
            }
            for e in mark_terms { dec(e); }
            for &(f, _, n) in &functions {
                for &e in &pool {
                    for arity in [bx(0), bx(1), bx(2), bx(3), bx(usize::MAX >> 1), big] {
                        let mut args = vec![e as u64];
                        if n == 7 { args.push(arity as u64); }
                        args.extend([meta_ctx as u64, meta_state as u64, core_ctx as u64, core_state as u64, 0]);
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
            let whnf = super::super::super::fun(rt, "Lean.Meta.whnfEasyCases._at_._private.Lean.Meta.WHNF.0.Lean.Meta.whnfCore.go.spec_3");
            let Kind::Prim(native, ownership) = rt.fns[whnf as usize].kind else { panic!("native WHNF handler"); };
            let native_host = rt.fns[whnf as usize].host;
            for &e in &pool {
                if tag_of(rt, unsafe { Ref::from_raw(e) }).unwrap() != CONST { continue; }
                inc(e); inc(ty);
                let app = raw_build(rt, APP, &[e, ty]);
                let args = [app as u64, meta_ctx as u64, meta_state as u64, core_ctx as u64, core_state as u64, 0];
                rt.fns[whnf as usize].kind = Kind::Ir;
                rt.fns[whnf as usize].host = false;
                let expected = rt.call_borrowing(whnf, &args).unwrap() as O;
                rt.fns[whnf as usize].kind = Kind::Prim(native, ownership);
                rt.fns[whnf as usize].host = native_host;
                let actual = rt.call_borrowing(whnf, &args).unwrap() as O;
                unsafe {
                    assert_eq!(tag(actual), 0);
                    assert!(eq_raw(rt, ctor_get(actual, 0), ctor_get(expected, 0), false).unwrap());
                }
                dec(expected); dec(actual); dec(app);
            }
            let lit_fn = super::super::super::fun(rt, "Lean.Meta.litToCtor");
            let Kind::Prim(native, ownership) = rt.fns[lit_fn as usize].kind else { panic!("native literal recognition"); };
            let mut literals = Vec::new();
            for value in [bx(0), bx(1), bx(19), big] {
                let literal = unsafe { alloc_ctor(0, 1, 0) };
                inc(value);
                unsafe { ctor_set(literal, 0, value); }
                literals.push(raw_build(rt, 9, &[literal]));
            }
            for text in ["Nat", "Nat.zero", "Nat.succ", "Nat.add", "outParam", "optParam", "semiOutParam", "autoParam", "OfNat.ofNat", "Neg.neg", "Other.OfNat.ofNat", "OfNat.other", "Int.ofNat", "ClassifierTest.c3", "ClassifierTest.c4", "ClassifierTest.c5", "ClassifierTest.c6"] {
                let n = lean_rt::images::mk_name(text);
                let mut e = raw_build(rt, CONST, &[n, bx(0)]);
                literals.push(e);
                for &arg in [ty, literals[0], ty].iter() {
                    inc(e); inc(arg);
                    e = raw_build(rt, APP, &[e, arg]);
                    literals.push(e);
                }
            }
            for kind in [FVAR, MVAR] {
                inc(name);
                literals.push(raw_build(rt, kind, &[name]));
            }
            for e in literals.clone() {
                inc(e);
                literals.push(raw_build(rt, MDATA, &[bx(0), e]));
            }
            for &e in pool.iter().chain(&literals) {
                let args = [e as u64, meta_ctx as u64, meta_state as u64, core_ctx as u64, core_state as u64, 0];
                rt.fns[lit_fn as usize].kind = Kind::Ir;
                rt.fns[lit_fn as usize].host = false;
                let expected = rt.call_borrowing(lit_fn, &args).unwrap() as O;
                rt.fns[lit_fn as usize].kind = Kind::Prim(native, ownership);
                rt.fns[lit_fn as usize].host = true;
                let actual = rt.call_borrowing(lit_fn, &args).unwrap() as O;
                unsafe {
                    assert_eq!(tag(actual), tag(expected));
                    assert_eq!(tag(actual), 0);
                    assert!(eq_raw(rt, ctor_get(actual, 0), ctor_get(expected, 0), false).unwrap());
                }
                dec(expected); dec(actual);
            }
            let offset_fn = super::super::super::fun(rt, "Lean.Meta.isOffset?");
            for &e in pool.iter().chain(&literals) {
                let args = [e as u64, meta_ctx as u64, meta_state as u64, core_ctx as u64, core_state as u64, 0];
                let expected = original(rt, offset_fn, &args).unwrap() as O;
                let actual = rt.call_borrowing(offset_fn, &args).unwrap() as O;
                unsafe {
                    assert_eq!(tag(actual), tag(expected));
                    if tag(actual) == 0 {
                        let (a, b) = (ctor_get(actual, 0), ctor_get(expected, 0));
                        assert_eq!(is_scalar(a), is_scalar(b));
                        if !is_scalar(a) {
                            let (a, b) = (ctor_get(a, 0), ctor_get(b, 0));
                            assert!(eq_raw(rt, ctor_get(a, 0), ctor_get(b, 0), false).unwrap());
                            assert_eq!(lean_rt::prims::num::big(ctor_get(a, 1)), lean_rt::prims::num::big(ctor_get(b, 1)));
                        }
                    }
                }
                dec(expected); dec(actual);
            }
            for (name, with_args) in [("Lean.Meta.isConstructorAppCore?", false), ("Lean.Meta.isConstructorAppCore?._redArg", false), ("Lean.Meta.constructorApp?", true),
                ("Lean.Meta.constructorApp'?", true), ("Lean.Meta.isConstructorApp'?", false)] {
                let f = super::super::super::fun(rt, name);
                let Kind::Prim(native, ownership) = rt.fns[f as usize].kind else { panic!("native constructor recognition"); };
                for &e in pool.iter().chain(&literals) {
                    let args = if name.ends_with("._redArg") { vec![e as u64, core_state as u64, 0] }
                        else { vec![e as u64, meta_ctx as u64, meta_state as u64, core_ctx as u64, core_state as u64, 0] };
                    rt.fns[f as usize].kind = Kind::Ir;
                    rt.fns[f as usize].host = false;
                    let expected = rt.call_borrowing(f, &args);
                    rt.fns[f as usize].kind = Kind::Prim(native, ownership);
                    rt.fns[f as usize].host = true;
                    let actual = rt.call_borrowing(f, &args);
                    let (expected, actual) = match (expected, actual) {
                        (Ok(expected), Ok(actual)) => (expected as O, actual as O),
                        (Err(expected), Err(actual)) => { assert_eq!(expected.0, actual.0, "{name}"); continue; }
                        (expected, actual) => panic!("{name}: expected {expected:?}, actual {actual:?}"),
                    };
                    unsafe {
                        assert_eq!(tag(actual), tag(expected), "{name}");
                        if tag(actual) != 0 { dec(actual); dec(expected); continue; }
                        let (a, b) = (ctor_get(actual, 0), ctor_get(expected, 0));
                        assert_eq!(is_scalar(a), is_scalar(b));
                        if !is_scalar(a) {
                            let (a, b) = (ctor_get(a, 0), ctor_get(b, 0));
                            if with_args {
                                assert_eq!(ctor_get(a, 0), ctor_get(b, 0));
                                let (a, b) = (ctor_get(a, 1), ctor_get(b, 1));
                                assert_eq!(array_size(a), array_size(b));
                                for i in 0..array_size(a) { assert!(eq_raw(rt, array_get(a, i), array_get(b, i), false).unwrap()); }
                            } else { assert_eq!(a, b); }
                        }
                    }
                    dec(expected); dec(actual);
                }
            }
            for e in literals { dec(e); }
            for e in pool { dec(e); }
            for u in levels { dec(u); }
            dec(name); dec(big); dec(meta_state); dec(meta_ctx); dec(core_ctx); dec(core_state);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
