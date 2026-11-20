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

/// `litToCtor` instantiates metavariables, then recognizes raw naturals, `OfNat.ofNat` and `Neg.neg`.
fn lit_to_ctor<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let e = a[0] as O;
    if super::super::handles::expr_flags(rt, unsafe { Ref::from_raw(e) })? & (3 << 41) == 0 {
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
            unsafe {
                if !is_scalar(n) && tag(n) == 1 {
                    let parent = ctor_get(n, 0);
                    if !is_scalar(parent) && tag(parent) == 1 && ctor_get(parent, 0) == bx(0) {
                        let root = str_bytes(ctor_get(parent, 1));
                        let leaf = str_bytes(ctor_get(n, 1));
                        literal = (root == b"OfNat" && leaf == b"ofNat") || (root == b"Neg" && leaf == b"neg");
                    }
                }
            }
        }
        if !literal { inc(e); return Ok(lean_rt::prims::sys::io_ok(e) as u64); }
    }
    rt.fallback(a)
}

/// `Match.Extension.getMatcherInfo?` first erases macro scopes and requires a final `match_` string.
fn matcher_name(mut name: O) -> bool {
    unsafe {
        let mut last = name;
        while !is_scalar(last) && tag(last) == 2 { last = ctor_get(last, 0); }
        if !is_scalar(last) && tag(last) == 1 && str_bytes(ctor_get(last, 1)) == b"_hyg" {
            while !is_scalar(name) {
                let parent = ctor_get(name, 0);
                if tag(name) == 1 && str_bytes(ctor_get(name, 1)) == b"_@" {
                    name = parent;
                    break;
                }
                name = parent;
            }
        }
        !is_scalar(name) && tag(name) == 1 && str_bytes(ctor_get(name, 1)).starts_with(b"match_")
    }
}

/// Matcher queries inspect the application spine, then consult the caller's environment before testing arity.
fn matcher_app<C: Core, const BOOLEAN: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    use super::super::env::State;
    let (mut head, mut count) = (a[1] as O, 0usize);
    while tag_of(rt, head)? == APP { head = field(rt, head, 0)?; count += 1; }
    if tag_of(rt, head)? != CONST { return Ok(if BOOLEAN { 0 } else { bx(0) as u64 }); }
    let name = field(rt, head, 0)?;
    if !matcher_name(name) { return Ok(if BOOLEAN { 0 } else { bx(0) as u64 }); }
    let info = State(rt.call_borrowing(rt.host.fns.matcher_info_core, &[a[0], name as u64])? as O);
    if is_scalar(info.0) { return Ok(if BOOLEAN { 0 } else { bx(0) as u64 }); }
    let matcher = unsafe { ctor_get(info.0, 0) };
    let parameters = unsafe { ctor_get(matcher, 0) };
    let discriminants = unsafe { ctor_get(matcher, 1) };
    let alternatives = unsafe { array_size(ctor_get(matcher, 2)) };
    // Non-scalar naturals exceed any application spine; subtraction avoids overflow of Lean's arity sum.
    let enough = is_scalar(parameters) && is_scalar(discriminants)
        && count.checked_sub(unbx(parameters)).and_then(|n| n.checked_sub(1))
            .and_then(|n| n.checked_sub(unbx(discriminants))).is_some_and(|n| n >= alternatives);
    if BOOLEAN { Ok(u64::from(enough)) }
    else if enough { inc(info.0); Ok(info.0 as u64) }
    else { Ok(bx(0) as u64) }
}

fn constructor_result<C: Core>(rt: &mut Rt<H<C>>, e: O, state: O, arguments: bool) -> R<u64> {
    let (mut head, mut n) = (e, 0usize);
    while tag_of(rt, head)? == APP { head = field(rt, head, 0)?; n += 1; }
    if tag_of(rt, head)? != CONST { return answer(0); }
    let env = unsafe { ctor_get(*cell_val(state), 0) };
    let name = field(rt, head, 0)?;
    let Some(constant) = super::super::env::lookup_constant(rt, env, name)? else { return answer(0); };
    let info = constant.0;
    unsafe {
        if tag(info) != 6 { return answer(0); }
        let val = ctor_get(info, 0);
        let params = ctor_get(val, 3);
        let fields = ctor_get(val, 4);
        if unbx(params) + unbx(fields) != n { return answer(0); }
        let result = if arguments {
            let args = alloc_array(n, n);
            let mut cursor = e;
            for i in (0..n).rev() {
                let arg = field(rt, cursor, 1)?;
                inc(arg); *array_data(args).add(i) = arg;
                cursor = field(rt, cursor, 0)?;
            }
            let pair = alloc_ctor(0, 2, 0);
            inc(val); ctor_set(pair, 0, val); ctor_set(pair, 1, args);
            pair
        } else { inc(val); val };
        let some = alloc_ctor(1, 1, 0);
        ctor_set(some, 0, result);
        Ok(lean_rt::prims::sys::io_ok(some) as u64)
    }
}

fn is_constructor_app_core<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    constructor_result(rt, a[0] as O, a[a.len() - 2] as O, false)
}

fn constructor_app<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let converted = rt.call_borrowing(rt.host.fns.lit_to_ctor, a)? as O;
    if unsafe { tag(converted) } != 0 { return Ok(converted as u64); }
    let out = constructor_result(rt, unsafe { ctor_get(converted, 0) }, a[4] as O, true);
    dec(converted);
    out
}

/// `isOffset?` matches only successor and addition applications. Annotation heads use Lean's
/// `match_expr` cleanup before matching, and recognized offsets retain its evaluation and instance checks.
fn offset<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (mut head, mut arity) = (a[0] as O, 0usize);
    loop {
        match tag_of(rt, head)? {
            APP => { head = field(rt, head, 0)?; arity += 1; }
            MDATA => head = field(rt, head, 1)?,
            _ => break,
        }
    }
    let candidate = if tag_of(rt, head)? == CONST {
        let name = field(rt, head, 0)?;
        unsafe {
            if !is_scalar(name) && tag(name) == 1 {
                let parent = ctor_get(name, 0);
                let leaf = str_bytes(ctor_get(name, 1));
                if is_scalar(parent) {
                    matches!(leaf, b"outParam" | b"semiOutParam" | b"optParam" | b"autoParam")
                } else if tag(parent) == 1 && ctor_get(parent, 0) == bx(0) {
                    matches!((str_bytes(ctor_get(parent, 1)), leaf, arity),
                        (b"Nat", b"succ", 1) | (b"Nat", b"add", 2) |
                        (b"Add", b"add", 4) | (b"HAdd", b"hAdd", 6))
                } else { false }
            } else { false }
        }
    } else { false };
    if candidate { rt.fallback(a) } else { answer(0) }
}

/// `constructorApp'?` and `isConstructorApp'?` try offsets before literals and WHNF. Every reduction and
/// instance comparison uses the caller's MetaM callbacks, including the exception boundary around WHNF.
fn constructor_prime<C: Core, const ARGUMENTS: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    use super::super::env::State;
    let [offset_fn, whnf, mk_nat_lit, mk_nat_add] = rt.host.fns.constructor_prime;
    let keep = |o: O| { inc(o); Ok(o as u64) };
    let offset = State(rt.call_borrowing(offset_fn, a)? as O);
    unsafe {
        if tag(offset.0) != 0 { return keep(offset.0); }
        let option = ctor_get(offset.0, 0);
        if !is_scalar(option) {
            let pair = ctor_get(option, 0);
            let (base, k) = (ctor_get(pair, 0), ctor_get(pair, 1));
            if k == bx(0) { return answer(0); }
            let name = State(lean_rt::images::mk_name("Nat.succ"));
            let mut query = [0; 6]; query.copy_from_slice(a); query[0] = name.0 as u64;
            let get_const = rt.host.fns.grind_classify[0];
            let info = State(rt.call_borrowing(get_const, &query)? as O);
            if tag(info.0) != 0 { return keep(info.0); }
            let info = ctor_get(info.0, 0);
            if tag(info) != 6 { return answer(0); }
            let value = ctor_get(info, 0);
            let result = if ARGUMENTS {
                let argument = if k == bx(1) { inc(base); base } else {
                    let previous = State(if is_scalar(k) { bx(unbx(k) - 1) }
                        else { lean_rt::prims::num::mk_nat(lean_rt::prims::num::big(k) - 1) });
                    let literal = State(rt.call_borrowing(mk_nat_lit, &[previous.0 as u64])? as O);
                    rt.call_borrowing(mk_nat_add, &[base as u64, literal.0 as u64])? as O
                };
                let pair = alloc_ctor(0, 2, 0);
                inc(value); ctor_set(pair, 0, value);
                ctor_set(pair, 1, lean_rt::prims::array::mk_array(&[argument]));
                pair
            } else { inc(value); value };
            let some = alloc_ctor(1, 1, 0);
            ctor_set(some, 0, result);
            return Ok(lean_rt::prims::sys::io_ok(some) as u64);
        }
    }
    let converted = State(rt.call_borrowing(rt.host.fns.lit_to_ctor, a)? as O);
    if unsafe { tag(converted.0) } != 0 { return keep(converted.0); }
    let direct = State(constructor_result(rt, unsafe { ctor_get(converted.0, 0) }, a[4] as O, ARGUMENTS)? as O);
    unsafe {
        if tag(direct.0) != 0 || !is_scalar(ctor_get(direct.0, 0)) { return keep(direct.0); }
    }
    let normalized = State(rt.call_borrowing(whnf, a)? as O);
    if unsafe { tag(normalized.0) } != 0 { return answer(0); }
    let mut query = [0; 6]; query.copy_from_slice(a);
    query[0] = unsafe { ctor_get(normalized.0, 0) } as u64;
    let converted = State(rt.call_borrowing(rt.host.fns.lit_to_ctor, &query)? as O);
    if unsafe { tag(converted.0) } != 0 { return answer(0); }
    constructor_result(rt, unsafe { ctor_get(converted.0, 0) }, a[4] as O, ARGUMENTS)
}

fn atom<C: Core, const PROOF: bool>(rt: &mut Rt<H<C>>, e: O, n: O, ctx: &[u64]) -> R<u64> {
    let t = tag_of(rt, e)?;
    let mut a = [0; 7];
    a[0] = field(rt, e, 0)? as u64;
    let (f, len) = if t == CONST {
        a[1] = field(rt, e, 1)? as u64;
        a[2..].copy_from_slice(ctx);
        (rt.host.fns.classify[0], 7)
    } else {
        a[1..6].copy_from_slice(ctx);
        (rt.host.fns.classify[if t == FVAR { 1 } else { 2 }], 6)
    };
    let ty = rt.call_borrowing(f, &a[..len])? as O;
    if unsafe { tag(ty) } != 0 { return Ok(ty as u64); }
    a[0] = unsafe { ctor_get(ty, 0) } as u64;
    a[1] = n as u64;
    a[2..].copy_from_slice(ctx);
    let f = rt.host.fns.classify[if PROOF { 3 } else { 4 }];
    let out = rt.call_borrowing(f, &a);
    dec(ty);
    out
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
            CONST | FVAR | MVAR => return atom::<C, PROOF>(rt, e, bx(0), &args[1..]),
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
            CONST | FVAR | MVAR => return atom::<C, PROOF>(rt, e, bx(n), &args[2..]),
            LAM | APP => {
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

/// `isProp` uses the approximate classifier first, then infers and reduces the type only for `undef`.
fn is_prop<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    use super::super::env::State;
    let quick = State(rt.call_borrowing(rt.host.fns.grind_classify[3], a)? as O);
    unsafe {
        if tag(quick.0) != 0 { inc(quick.0); return Ok(quick.0 as u64); }
        match unbx(ctor_get(quick.0, 0)) {
            0 => return answer(0),
            1 => return answer(1),
            _ => {}
        }
    }
    let ty = State(rt.call_borrowing(rt.host.fns.grind_proof[0], a)? as O);
    unsafe {
        if tag(ty.0) != 0 { inc(ty.0); return Ok(ty.0 as u64); }
        let mut args = [0; 6]; args.copy_from_slice(a);
        args[0] = ctor_get(ty.0, 0) as u64;
        let normalized = State(rt.call_borrowing(rt.host.fns.proposition_whnf, &args)? as O);
        if tag(normalized.0) != 0 { inc(normalized.0); return Ok(normalized.0 as u64); }
        let ty = ctor_get(normalized.0, 0);
        if tag_of(rt, ty)? != SORT { return answer(0); }
        // On a sort, `isArrowProp type 0` performs the same universe instantiation and zero test.
        let mut sort_args = [0; 7];
        sort_args[0] = ty as u64; sort_args[1] = bx(0) as u64;
        sort_args[2..].copy_from_slice(&a[1..]);
        rt.call_borrowing(rt.host.fns.classify[4], &sort_args)
    }
}

/// `isProof` asks its approximate classifier before inferring the type and testing whether it is a proposition.
fn is_proof<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    use super::super::env::State;
    let quick = State(rt.call_borrowing(rt.host.fns.grind_classify[4], a)? as O);
    unsafe {
        if tag(quick.0) != 0 { inc(quick.0); return Ok(quick.0 as u64); }
        match unbx(ctor_get(quick.0, 0)) {
            0 => return answer(0),
            1 => return answer(1),
            _ => {}
        }
    }
    let ty = State(rt.call_borrowing(rt.host.fns.grind_proof[0], a)? as O);
    unsafe {
        if tag(ty.0) != 0 { inc(ty.0); return Ok(ty.0 as u64); }
        let mut args = [0; 6]; args.copy_from_slice(a);
        args[0] = ctor_get(ty.0, 0) as u64;
        rt.call_borrowing(rt.host.fns.grind_proof[1], &args)
    }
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
                    else if unsafe { tag(u) } == EXTERNAL { super::super::handles::level_data(rt, unsafe { Ref::from_raw(u) })? }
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

fn never_zero<C: Core>(rt: &mut Rt<H<C>>, u: O) -> R<bool> {
    if is_scalar(u) { return Ok(false); }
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

fn root_name(n: O, text: &[u8]) -> bool {
    unsafe { !is_scalar(n) && tag(n) == 1 && ctor_get(n, 0) == bx(0) && str_bytes(ctor_get(n, 1)) == text }
}

fn check_prop<C: Core>(rt: &mut Rt<H<C>>, mut e: O) -> R<usize> {
    loop {
        match tag_of(rt, e)? {
            SORT => {
                let u = field(rt, e, 0)?;
                return Ok(if never_zero(rt, u)? { 0 } else if is_scalar(u) || tag_of(rt, u)? == 0 { 1 } else { 2 });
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
    if !is_scalar(args[1] as O) { return original(rt, rt.current(), args); }
    let (mut e, mut n) = (args[0] as O, unbx(args[1] as O));
    let mut binders = Vec::new();
    loop {
        match tag_of(rt, e)? {
            FORALL if n != 0 => { binders.push(field(rt, e, 1)?); e = field(rt, e, 2)?; n -= 1; }
            LET => { binders.push(field(rt, e, 1)?); e = field(rt, e, 3)?; }
            MDATA => e = field(rt, e, 1)?,
            BVAR if n == 0 => {
                let idx = field(rt, e, 0)?;
                if !is_scalar(idx) { return answer(2); }
                let idx = unbx(idx);
                return match binders.len().checked_sub(idx + 1) {
                    Some(i) => answer(check_prop(rt, binders[i])?),
                    None => answer(2),
                };
            }
            _ if n == 0 => {
                let mut a = [0; 6];
                a[0] = e as u64; a[1..].copy_from_slice(&args[2..]);
                return rt.call_borrowing(rt.host.fns.grind_classify[3], &a);
            }
            _ => return answer(2),
        }
    }
}

fn result_type<C: Core>(rt: &mut Rt<H<C>>, ty: O, ctx: &[u64]) -> R<u64> {
    let mut head = ty;
    while tag_of(rt, head)? == APP { head = field(rt, head, 0)?; }
    if tag_of(rt, head)? == CONST && root_name(field(rt, head, 0)?, b"Decidable") { return answer(2); }
    let mut a = [0; 6]; a[0] = ty as u64; a[1..].copy_from_slice(ctx);
    let out = rt.call_borrowing(rt.host.fns.grind_classify[3], &a)? as O;
    if unsafe { tag(out) } != 0 { return Ok(out as u64); }
    let prop = unsafe { unbx(ctor_get(out, 0)) }; dec(out);
    if prop != 0 { return answer(if prop == 1 { 1 } else { 3 }); }
    if matches!(tag_of(rt, ty)?, SORT | FORALL) { return answer(0); }
    if tag_of(rt, head)? != CONST { return answer(3); }
    let name = field(rt, head, 0)?;
    a[0] = name as u64;
    let out = rt.call_borrowing(rt.host.fns.grind_classify[0], &a)? as O;
    if unsafe { tag(out) } != 0 { return Ok(out as u64); }
    let inductive = unsafe { tag(ctor_get(out, 0)) } == 5;
    dec(out);
    answer(if inductive { 0 } else { 3 })
}

fn grind_quick<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let mut e = args[0] as O;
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
                    let mut a = [0; 6]; a[0] = name as u64; a[1..].copy_from_slice(&args[1..]);
                    let info = rt.call_borrowing(rt.host.fns.grind_classify[0], &a)? as O;
                    if unsafe { tag(info) } != 0 { return Ok(info as u64); }
                    let value = unsafe { ctor_get(info, 0) };
                    let levels = field(rt, head, 1)?;
                    let ty = rt.call_borrowing(rt.host.fns.grind_classify[1], &[value as u64, levels as u64])? as O;
                    dec(info);
                    lean_rt::prims::sys::io_ok(ty)
                } else if t == FVAR {
                    let mut a = [0; 6]; a[0] = field(rt, head, 0)? as u64; a[1..].copy_from_slice(&args[1..]);
                    rt.call_borrowing(rt.host.fns.grind_classify[2], &a)? as O
                } else { break answer(3); };
                if unsafe { tag(typed) } != 0 { return Ok(typed as u64); }
                let mut ty = unsafe { ctor_get(typed, 0) };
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
                        if is_scalar(idx) && unbx(idx) < i { result_type(rt, rev[unbx(idx)], &args[1..]) } else { answer(3) }
                    } else { result_type(rt, ty, &args[1..]) };
                dec(typed);
                break out;
            }
            _ => unreachable!("expression constructor"),
        }
    }? as O;
    if !lambda || unsafe { tag(result) } != 0 { return Ok(result as u64); }
    let value = unsafe { unbx(ctor_get(result, 0)) };
    dec(result);
    answer(if matches!(value, 1 | 3) { value } else { 0 })
}

/// Lean's proof/decidable dispatch, retaining its type inference, proposition test and WHNF query.
fn grind_proof<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let quick = grind_quick(rt, args)? as O;
    if unsafe { tag(quick) } != 0 { return Ok(quick as u64); }
    let kind = unsafe { unbx(ctor_get(quick, 0)) };
    dec(quick);
    if kind == 0 { return answer(0); }
    let helpers = rt.host.fns.grind_proof;
    let typed = rt.call_borrowing(helpers[0], args)? as O;
    if unsafe { tag(typed) } != 0 { return Ok(typed as u64); }
    let result = (|| {
        let ty = unsafe { ctor_get(typed, 0) };
        let proof = |ty: O| unsafe {
            let result = alloc_ctor(1, 1, 0);
            inc(ty); ctor_set(result, 0, ty);
            lean_rt::prims::sys::io_ok(result) as u64
        };
        if kind == 1 { return Ok(proof(ty)); }
        let mut call_args = [0; 6];
        call_args.copy_from_slice(args);
        call_args[0] = ty as u64;
        let prop = rt.call_borrowing(helpers[1], &call_args)? as O;
        if unsafe { tag(prop) } != 0 { return Ok(prop as u64); }
        let is_prop = unsafe { unbx(ctor_get(prop, 0)) } != 0;
        dec(prop);
        if is_prop { return Ok(proof(ty)); }
        let decidable = rt.call_borrowing(helpers[2], &call_args)? as O;
        if unsafe { tag(decidable) } != 0 { return Ok(decidable as u64); }
        let option = unsafe { ctor_get(decidable, 0) };
        let result = if is_scalar(option) { answer(0) } else { unsafe {
            let p = ctor_get(option, 0);
            let result = alloc_ctor(2, 1, 0);
            inc(p); ctor_set(result, 0, p);
            Ok(lean_rt::prims::sys::io_ok(result) as u64)
        } };
        dec(decidable);
        result
    })();
    dec(typed);
    result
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
    use lean_rt::interp::{Kind, Prim};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn matcher_queries_follow_environment_versions_and_exact_arity() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.elab = &mut elab;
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
                    let argument = mk_bvar(rt, 0).unwrap();
                    e = build(rt, APP, &[e as u64, argument as u64]).unwrap();
                }
                dec(e); dec(updated);
            }
            for e in pool { dec(e); }
            dec(info);
            rt.host.elab = std::ptr::null_mut();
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
                    2 => crate::env::Kind::Def { value: identity, hints: crate::env::Hints::Abbrev },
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
                    kind: crate::env::Kind::Def { value, hints: crate::env::Hints::Abbrev }, unsafe_: false }, crate::modules::Exported::AsIs);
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
            layer.rt.host.elab = &mut elab;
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
            let mut pool = vec![mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 1).unwrap()];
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
            let meta_state = unsafe {
                let state = alloc_ctor(0, 5, 0);
                for i in 0..5 { ctor_set(state, i, bx(0)); }
                ctor_set(state, 0, mctx);
                alloc_cell(REF, state, bx(0))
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
                    if !is_scalar(x) { assert!(eq(rt, ctor_get(x, 0), ctor_get(y, 0), true).unwrap()); }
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
                    assert!(eq(rt, ctor_get(actual, 0), ctor_get(expected, 0), true).unwrap());
                    let x = super::super::sharing::pointer_find(*cell_val(expected_cache), e);
                    let y = super::super::sharing::pointer_find(*cell_val(actual_cache), e);
                    assert_eq!(ctor_get(*cell_val(expected_cache), 0), ctor_get(*cell_val(actual_cache), 0));
                    assert_eq!(x.is_some(), y.is_some());
                    if let (Some(x), Some(y)) = (x, y) { assert!(eq(rt, x, y, true).unwrap()); }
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
                if tag_of(rt, e).unwrap() != CONST { continue; }
                inc(e); inc(ty);
                let app = build(rt, APP, &[e as u64, ty as u64]).unwrap();
                let args = [app as u64, meta_ctx as u64, meta_state as u64, core_ctx as u64, core_state as u64, 0];
                rt.fns[whnf as usize].kind = Kind::Ir;
                rt.fns[whnf as usize].host = false;
                let expected = rt.call_borrowing(whnf, &args).unwrap() as O;
                rt.fns[whnf as usize].kind = Kind::Prim(native, ownership);
                rt.fns[whnf as usize].host = native_host;
                let actual = rt.call_borrowing(whnf, &args).unwrap() as O;
                unsafe {
                    assert_eq!(tag(actual), 0);
                    assert!(eq(rt, ctor_get(actual, 0), ctor_get(expected, 0), false).unwrap());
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
                literals.push(build(rt, 9, &[literal as u64]).unwrap());
            }
            for text in ["Nat", "Nat.zero", "Nat.succ", "Nat.add", "outParam", "optParam", "semiOutParam", "autoParam", "OfNat.ofNat", "Neg.neg", "Other.OfNat.ofNat", "OfNat.other", "Int.ofNat", "ClassifierTest.c3", "ClassifierTest.c4", "ClassifierTest.c5", "ClassifierTest.c6"] {
                let n = lean_rt::images::mk_name(text);
                let mut e = build(rt, CONST, &[n as u64, bx(0) as u64]).unwrap();
                literals.push(e);
                for &arg in [ty, literals[0], ty].iter() {
                    inc(e); inc(arg);
                    e = build(rt, APP, &[e as u64, arg as u64]).unwrap();
                    literals.push(e);
                }
            }
            for kind in [FVAR, MVAR] {
                inc(name);
                literals.push(build(rt, kind, &[name as u64]).unwrap());
            }
            for e in literals.clone() {
                inc(e);
                literals.push(build(rt, MDATA, &[bx(0) as u64, e as u64]).unwrap());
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
                    assert!(eq(rt, ctor_get(actual, 0), ctor_get(expected, 0), false).unwrap());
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
                            assert!(eq(rt, ctor_get(a, 0), ctor_get(b, 0), false).unwrap());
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
                                for i in 0..array_size(a) { assert!(eq(rt, array_get(a, i), array_get(b, i), false).unwrap()); }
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
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
