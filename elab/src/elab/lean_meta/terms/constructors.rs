//! Lean's binding constructors, including their computed `Expr.data` fields.
use super::*;
use lean_rt::interp::Own;
use lean_rt::name::{mix_hash, name_hash};
use lean_rt::typed::{arg, take};

fn level_bits<C: Core>(rt: &mut Rt<H<C>>, u: Ref) -> R<u64> {
    if u.is_scalar() { return Ok(2221); }
    if u.is_external() { super::super::handles::level_data(rt, u) }
    else { Ok(u.scalar_field::<u64>(u.num_objs(), 0)) }
}

/// A term constructor of tag `kind` with the owned `fields` and the computed `data`, then the `scalars` bytes.
fn object(kind: usize, fields: Vec<Obj>, data: u64, scalars: &[u8]) -> Obj {
    let n = fields.len();
    let mut out = Obj::ctor_of(kind as u8, fields.into_iter(), 8 + scalars.len());
    out.set_scalar_field(n, 0, data);
    for (i, &b) in scalars.iter().enumerate() { out.set_scalar_field(n, 8 + i, b); }
    out
}

/// The object arguments `a[..n]` of a constructor, owned.
unsafe fn fields(a: &[u64], n: usize) -> Vec<Obj> {
    (0..n).map(|i| unsafe { take(a, i) }).collect()
}

fn variable_data(name: Ref, kind: usize) -> u64 {
    let h = mix_hash(if kind == FVAR { 13 } else { 17 }, mix_hash(0, name_hash(name)));
    (h as u32 as u64) | (1 << if kind == FVAR { 40 } else { 41 })
}

/// Computed fields shared by expression constructors and the native term views.
pub(crate) fn expression_data<C: Core>(rt: &mut Rt<H<C>>, kind: usize, a: &[Ref]) -> R<u64> {
    match kind {
        SORT => {
            let u = level_bits(rt, a[0])?;
            Ok((mix_hash(11, u as u32 as u64) as u32 as u64) | ((u & (3 << 32)) << 10))
        }
        FVAR | MVAR => Ok(variable_data(a[0], kind)),
        CONST => {
            let mut us = a[1];
            let mut hash = 7;
            let mut flags = 0;
            while !us.is_scalar() {
                let data = level_bits(rt, us.field(0))?;
                hash = mix_hash(hash, data as u32 as u64);
                flags |= data;
                us = us.field(1);
            }
            let hash = mix_hash(5, mix_hash(name_hash(a[0]), hash));
            Ok((hash as u32 as u64) | ((flags & (3 << 32)) << 10))
        }
        APP => Ok(lean_rt::prog::expr_app_data(expr_data(rt, a[0])?, expr_data(rt, a[1])?)),
        LAM | FORALL | LET => {
            let n = if kind == LET { 4 } else { 3 };
            let ty = expr_data(rt, a[1])?;
            let body = expr_data(rt, a[n - 1])?;
            let mut depth = ((ty >> 32) & 255).max((body >> 32) & 255);
            let mut range = (ty >> 44).max((body >> 44).saturating_sub(1));
            let mut flags = ty | body;
            let mut hash = body as u32 as u64;
            if kind == LET {
                let value = expr_data(rt, a[2])?;
                depth = depth.max((value >> 32) & 255);
                range = range.max(value >> 44);
                flags |= value;
                hash = mix_hash(value as u32 as u64, hash);
            }
            depth += 1;
            // The hash uses the depth before `mkData` clamps its stored approximation to 255.
            hash = mix_hash(depth, mix_hash(ty as u32 as u64, hash));
            Ok((hash as u32 as u64) | (depth.min(255) << 32) | (flags & (15 << 40)) | (range << 44))
        }
        _ => unreachable!("expression computed field"),
    }
}

/// A constructor of `n` owned object arguments `a`, with its computed `data` from `compute` (which may fail, releasing
/// them).
fn constructed<C: Core>(rt: &mut Rt<H<C>>, kind: usize, a: &[u64], n: usize, scalars: &[u8],
    compute: impl FnOnce(&mut Rt<H<C>>, &[Ref]) -> R<u64>) -> R<u64> {
    let fields = unsafe { fields(a, n) };
    let data = compute(rt, &fields.iter().map(Obj::borrow).collect::<Vec<_>>())?;
    Ok(object(kind, fields, data, scalars).into_raw() as u64)
}

fn sort<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    constructed(rt, SORT, a, 1, &[], |rt, f| expression_data(rt, SORT, f))
}

fn variable<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], kind: usize) -> R<u64> {
    constructed(rt, kind, a, 1, &[], |_, f| Ok(variable_data(f[0], kind)))
}
fn fvar<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { variable(rt, a, FVAR) }
fn mvar<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { variable(rt, a, MVAR) }

fn constant<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    constructed(rt, CONST, a, 2, &[], |rt, f| expression_data(rt, CONST, f))
}

pub(crate) fn level_node_data<C: Core>(rt: &mut Rt<H<C>>, a: &[Ref], kind: usize) -> R<u64> {
    let (hash, depth, flags) = match kind {
        4 => (mix_hash(2239, name_hash(a[0])), 0, 1 << 33),
        5 => (mix_hash(2237, mix_hash(0, name_hash(a[0]))), 0, 1 << 32),
        1 => {
            let u = level_bits(rt, a[0])?;
            (mix_hash(2243, u as u32 as u64), (u >> 40) + 1, u & (3 << 32))
        }
        2 | 3 => {
            let u = level_bits(rt, a[0])?;
            let v = level_bits(rt, a[1])?;
            (mix_hash(if kind == 2 { 2251 } else { 2267 }, mix_hash(u as u32 as u64, v as u32 as u64)),
                (u >> 40).max(v >> 40) + 1, (u | v) & (3 << 32))
        }
        _ => unreachable!("nonzero level constructor"),
    };
    if depth >= 1 << 24 { return lean_rt::interp::trap("universe level depth is too big"); }
    Ok((hash as u32 as u64) | (depth << 40) | flags)
}
fn level_node<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], kind: usize) -> R<u64> {
    constructed(rt, kind, a, a.len(), &[], |rt, f| level_node_data(rt, f, kind))
}
fn level_succ<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { level_node(rt, a, 1) }
fn level_max<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { level_node(rt, a, 2) }
fn level_imax<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { level_node(rt, a, 3) }
fn level_param<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { level_node(rt, a, 4) }
fn level_mvar<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { level_node(rt, a, 5) }

fn binding<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], kind: usize) -> R<u64> {
    let n = if kind == LET { 4 } else { 3 };
    constructed(rt, kind, a, n, &[a[n] as u8], |rt, f| expression_data(rt, kind, f))
}

fn lam<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { binding(rt, a, LAM) }
fn forall<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { binding(rt, a, FORALL) }
fn let_expr<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { binding(rt, a, LET) }

fn app<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    rt.expr_app(a[0] as O, a[1] as O).map(|out| out as u64)
}

/// A `Name.str` (`kind` 1) or `Name.num` (2) node of the owned `parent` and `component`.
fn name_node(parent: Obj, component: Obj, kind: u8) -> Obj {
    unsafe { Obj::from_raw(lean_rt::name::name_node(parent.into_raw(), component.into_raw(), kind)) }
}

fn name_str<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { Ok(unsafe { name_node(take(a, 0), take(a, 1), 1) }.into_raw() as u64) }
fn name_num<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { Ok(unsafe { name_node(take(a, 0), take(a, 1), 2) }.into_raw() as u64) }

fn name_append<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (prefix, suffix) = unsafe { (arg(a, 0), arg(a, 1)) };
    Ok(lean_rt::name::name_append(prefix.raw(), suffix.raw()) as u64)
}

fn name_append_hygienic<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    // `Name.hasMacroScopes`: numeric suffixes ending at the string `_hyg`.
    for i in 0..a.len() {
        let mut name = unsafe { arg(a, i) };
        while !name.is_scalar() && name.tag() == 2 { name = name.field(0); }
        if !name.is_scalar() && name.field(1).bytes() == b"_hyg" {
            return rt.fallback(a);
        }
    }
    name_append(rt, a)
}

fn name_strings<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let mut name = Obj::scalar(0);
    for i in 0..a.len() { name = name_node(name, unsafe { take(a, i) }, 1); }
    Ok(name.into_raw() as u64)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Lean.Name.str._override", name_str, Own::Decl);
    rt.over("Lean.Name.num._override", name_num, Own::Decl);
    rt.over("Lean.Name.appendCore", name_append, Own::Borrow);
    rt.over("Lean.Name.append", name_append_hygienic, Own::Borrow);
    for n in 1..=8 { rt.over(&format!("Lean.Name.mkStr{n}"), name_strings, Own::Decl); }
    rt.over("Lean.mkSort", sort, Own::Decl);
    rt.over("Lean.mkFVar", fvar, Own::Decl);
    rt.over("Lean.mkMVar", mvar, Own::Decl);
    rt.over("Lean.mkConst", constant, Own::Decl);
    rt.over("Lean.Expr.sort._override", sort, Own::Decl);
    rt.over("Lean.Expr.fvar._override", fvar, Own::Decl);
    rt.over("Lean.Expr.mvar._override", mvar, Own::Decl);
    rt.over("Lean.Expr.const._override", constant, Own::Decl);
    rt.over("Lean.Level.succ._override", level_succ, Own::Decl);
    rt.over("Lean.Level.max._override", level_max, Own::Decl);
    rt.over("Lean.Level.imax._override", level_imax, Own::Decl);
    rt.over("Lean.Level.param._override", level_param, Own::Decl);
    rt.over("Lean.Level.mvar._override", level_mvar, Own::Decl);
    rt.over("Lean.Expr.app._override", app, Own::Decl);
    rt.over("Lean.Expr.lam._override", lam, Own::Decl);
    rt.over("Lean.Expr.forallE._override", forall, Own::Decl);
    rt.over("Lean.Expr.letE._override", let_expr, Own::Decl);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn eq_raw<C: Core>(rt: &mut Rt<H<C>>, a: O, b: O, binders: bool) -> R<bool> {
        eq(rt, unsafe { Ref::from_raw(a) }, unsafe { Ref::from_raw(b) }, binders)
    }
    use super::super::super::handles::expr;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_application_construction_matches_lean_on_views_and_objects() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let prop = elab.m.st().prop();
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = rt.host.hs.expr_ctor[APP];
            let handle = expr(&mut rt.host, prop).into_raw();
            let object = rt.call_ir(rt.host.hs.expr_ctor[SORT], &[bx(0) as u64]).unwrap() as O;
            for function in [handle, object] {
                for arg in [handle, object] {
                    inc(function); inc(arg);
                    let expected = rt.call_ir(f, &[function as u64, arg as u64]).unwrap() as O;
                    inc(function); inc(arg);
                    let actual = rt.expr_app(function, arg).unwrap();
                    assert!(eq_raw(rt, actual, expected, false).unwrap());
                    assert_eq!(expr_data(rt, unsafe { Ref::from_raw(actual) }).unwrap(), expr_data(rt, unsafe { Ref::from_raw(expected) }).unwrap());
                    let native = super::super::super::handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(actual) }).unwrap();
                    assert_eq!(native, rt.elab().m.st().app(prop, prop));
                    if unsafe { tag(actual) } == EXTERNAL {
                        let object = super::super::super::handles::native_term(rt, unsafe { Ref::from_raw(actual) }).unwrap().into_raw();
                        assert_eq!(unsafe { tag(object) } as usize, APP);
                        assert!(eq_raw(rt, object, expected, false).unwrap());
                        dec(object);
                    }
                    dec(actual); dec(expected);
                }
            }
            dec(handle); dec(object);
            rt.host.hs.end_declaration();
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn expression_constructor_wrappers_equal_lean_and_transfer_owned_arguments() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let name = lean_rt::images::mk_name("Constructor.x");
            for (wrapper, args) in [
                ("Lean.mkFVar", vec![name as u64]),
                ("Lean.mkMVar", vec![name as u64]),
                ("Lean.mkSort", vec![bx(0) as u64]),
                ("Lean.mkConst", vec![name as u64, bx(0) as u64]),
            ] {
                let f = super::super::super::fun(rt, wrapper);
                assert!(rt.fns[f as usize].head.as_ref().unwrap().params.iter().all(|p| !p.borrow));
                let actual = rt.call_borrowing(f, &args).unwrap() as O;
                for &a in &args { inc(a as O); }
                let expected = rt.call_ir(f, &args).unwrap() as O;
                assert!(eq_raw(rt, actual, expected, false).unwrap(), "{wrapper}");
                assert_eq!(expr_data(rt, unsafe { Ref::from_raw(actual) }).unwrap(), expr_data(rt, unsafe { Ref::from_raw(expected) }).unwrap(), "{wrapper}");
                dec(actual); dec(expected);
            }
            assert_eq!(unsafe { (*name).rc }, 1);
            dec(name);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn expression_query_operations_equal_lean_on_objects_and_views() {
        use lean_rt::prog::{Bi, Op, Prog};
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let prop = rt.elab().m.st.prop();
            let handle = expr(&mut rt.host, prop).into_raw();
            let name = lean_rt::images::mk_name("Query.x");
            let mut pool = vec![handle, mk_bvar(rt, 3).unwrap().into_raw()];
            for kind in [FVAR, MVAR] { pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[kind], &[name as u64]).unwrap() as O); }
            for kind in [4, 5] {
                let u = rt.call_borrowing(rt.host.hs.level_ctor[kind], &[name as u64]).unwrap() as O;
                pool.push(rt.call(rt.host.hs.expr_ctor[SORT], &[u as u64]).unwrap() as O);
            }
            for e in pool.clone() {
                for kind in [APP, LAM, FORALL, LET, MDATA, PROJ] {
                    let args = match kind {
                        APP => vec![e as u64, handle as u64],
                        LAM | FORALL => vec![name as u64, handle as u64, e as u64, 0],
                        LET => vec![name as u64, handle as u64, handle as u64, e as u64, 0],
                        MDATA => vec![bx(0) as u64, e as u64],
                        _ => vec![name as u64, bx(0) as u64, e as u64],
                    };
                    pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[kind], &args).unwrap() as O);
                }
            }
            let mut queries = vec![
                ("hasFVar", Bi::ExprHas { shift: 40, width: 1 }),
                ("hasExprMVar", Bi::ExprHas { shift: 41, width: 1 }),
                ("hasLevelMVar", Bi::ExprHas { shift: 42, width: 1 }),
                ("hasMVar", Bi::ExprHas { shift: 41, width: 2 }),
                ("hasLevelParam", Bi::ExprHas { shift: 43, width: 1 }),
                ("hasLooseBVars", Bi::ExprHas { shift: 44, width: 20 }),
                ("getAppFn", Bi::ExprAppFn { mdata: false }),
                ("getAppFn'", Bi::ExprAppFn { mdata: true }),
                ("getAppNumArgs", Bi::ExprAppNumArgs { mdata: false }),
                ("getAppNumArgs'", Bi::ExprAppNumArgs { mdata: true }),
            ];
            queries.extend(["isBVar", "isFVar", "isMVar", "isSort", "isConst", "isApp", "isLambda", "isForall", "isLet", "isLit", "isMData", "isProj"].into_iter().enumerate().map(|(tag, name)| (name, Bi::ExprIs(tag as u8))));
            for (name, bi) in queries {
                let f = super::super::super::fun(rt, &format!("Lean.Expr.{name}"));
                let probe = Box::leak(Box::new(Prog { ops: vec![Op::Bi2 { x: 1, bi, y: 0, z: 0, n: 1, f }, Op::Ret { y: 1 }], args: vec![], tables: vec![], nvars: 2, np: 1, erased: false }));
                for &e in &pool {
                    let expected = rt.call_ir(f, &[e as u64]).unwrap();
                    let original = rt.fns[f as usize].code.replace(probe);
                    let actual = rt.call_ir(f, &[e as u64]).unwrap();
                    rt.fns[f as usize].code = original;
                    if matches!(bi, Bi::ExprAppFn { .. }) {
                        assert!(eq_raw(rt, expected as O, actual as O, false).unwrap(), "{name}");
                        dec(expected as O); dec(actual as O);
                    } else { assert_eq!(actual, expected, "{name}"); }
                }
            }
            for e in pool { dec(e); }
            dec(name);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn name_constructors_equal_lean_including_large_numerals() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let mut names = vec!["Lean.Name.str._override".to_string(), "Lean.Name.num._override".to_string()];
            names.extend((1..=8).map(|n| format!("Lean.Name.mkStr{n}")));
            names.push("Lean.Name.appendCore".to_string());
            names.push("Lean.Name.append".to_string());
            let fs: Vec<_> = names.iter().map(|n| super::super::super::fun(rt, n)).collect();
            let kinds: Vec<_> = fs.iter().map(|&f| match rt.fns[f as usize].kind {
                lean_rt::interp::Kind::Prim(native, own) => (native, own),
                _ => panic!("native name constructor"),
            }).collect();
            let strings: Vec<_> = ["", "Lean", "λ", "a.b", "_hyg", "x", "123", "last"].into_iter().map(mk_string).collect();
            let max = lean_rt::prims::num::mk_nat_u64(u64::MAX);
            let large = lean_rt::prims::num::mk_nat(lean_rt::prims::num::big(max) + 1);
            let numbers = [bx(0), bx(usize::MAX >> 1), max, large];
            let parent = lean_rt::images::mk_name("Names.test");
            let compare = |rt: &mut Rt<H<Native>>, i: usize, args: &[u64]| {
                for &f in &fs { rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir; rt.fns[f as usize].host = false; }
                let expected = rt.call_borrowing(fs[i], args).unwrap() as O;
                for (&f, &(native, own)) in fs.iter().zip(&kinds) { rt.fns[f as usize].kind = lean_rt::interp::Kind::Prim(native, own); rt.fns[f as usize].host = true; }
                let actual = rt.call_borrowing(fs[i], args).unwrap() as O;
                unsafe {
                    assert_eq!(name_hash(Ref::from_raw(expected)), name_hash(Ref::from_raw(actual)));
                    assert!(lean_rt::name::name_eq(Ref::from_raw(expected), Ref::from_raw(actual)));
                }
                if i < 2 {
                    for &arg in args { inc(arg as O); }
                    let inline = lean_rt::prog::eval_bi(if i == 0 { lean_rt::prog::Bi::NameStr } else { lean_rt::prog::Bi::NameNum }, [args[0], args[1]]).unwrap() as O;
                    unsafe {
                        assert_eq!(name_hash(Ref::from_raw(expected)), name_hash(Ref::from_raw(inline)));
                        assert!(lean_rt::name::name_eq(Ref::from_raw(expected), Ref::from_raw(inline)));
                    }
                    dec(inline);
                }
                dec(expected); dec(actual);
            };
            for p in [bx(0), parent] {
                for &s in &strings { compare(rt, 0, &[p as u64, s as u64]); }
                for &n in &numbers { compare(rt, 1, &[p as u64, n as u64]); }
            }
            for n in 1..=8 { compare(rt, n + 1, &strings[..n].iter().map(|&s| s as u64).collect::<Vec<_>>()); }
            let mut suffixes = vec![bx(0), parent];
            inc(parent);
            for (&s, &n) in strings.iter().zip(numbers.iter()) {
                let tail = *suffixes.last().unwrap();
                inc(tail); inc(s);
                let tail = unsafe { name_node(Obj::from_raw(tail), Obj::from_raw(s), 1) };
                inc(n);
                suffixes.push(name_node(tail, unsafe { Obj::from_raw(n) }, 2).into_raw());
            }
            for &prefix in &suffixes {
                for &suffix in &suffixes {
                    compare(rt, 10, &[prefix as u64, suffix as u64]);
                    compare(rt, 11, &[prefix as u64, suffix as u64]);
                    let args = [prefix as u64, suffix as u64];
                    let lt = super::super::super::fun(rt, "Lean.Name.quickLt");
                    let expected = rt.call_ir(lt, &args).unwrap();
                    assert_eq!(Some(expected), lean_rt::prog::eval_bi(lean_rt::prog::Bi::NameLt, args));
                    let cmp = super::super::super::fun(rt, "_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl");
                    let expected = rt.call_ir(cmp, &args).unwrap();
                    assert_eq!(Some(expected), lean_rt::prog::eval_bi(lean_rt::prog::Bi::NameCmp, args));
                }
            }
            let scoped = lean_rt::name::mk_name_num(lean_rt::images::mk_name("Names.scoped._@.Module._hyg"), 17);
            for &name in &suffixes {
                compare(rt, 11, &[name as u64, scoped as u64]);
                compare(rt, 11, &[scoped as u64, name as u64]);
            }
            dec(scoped);
            for suffix in suffixes { dec(suffix); }
            for s in strings { dec(s); }
            for n in numbers { dec(n); }
            dec(parent);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn atomic_and_level_constructors_equal_lean() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            for f in rt.host.hs.expr_ctor.into_iter().chain(rt.host.hs.level_ctor).filter(|&f| f != 0) {
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
            }
            let name = lean_rt::images::mk_name("Level.name");
            let n = name as u64;
            let mut levels = vec![bx(0)];
            for k in [4, 5] { levels.push(rt.call_borrowing(rt.host.hs.level_ctor[k], &[n]).unwrap() as O); }
            for _ in 0..3 {
                let u = *levels.last().unwrap();
                levels.push(rt.call_borrowing(rt.host.hs.level_ctor[1], &[u as u64]).unwrap() as O);
            }
            for k in [2, 3] {
                levels.push(rt.call_borrowing(rt.host.hs.level_ctor[k], &[levels[1] as u64, levels[3] as u64]).unwrap() as O);
            }
            let equal_data = |rt: &mut Rt<H<Native>>, expected: O, actual: O| {
                unsafe {
                    assert_eq!(tag(expected), tag(actual));
                    assert_eq!(ctor_num_objs(expected), ctor_num_objs(actual));
                    let count = ctor_num_objs(expected);
                    for i in 0..count { assert_eq!(ctor_get(expected, i), ctor_get(actual, i)); }
                    assert_eq!(*(ctor_scalar(expected, count, 0) as *const u64), *(ctor_scalar(actual, count, 0) as *const u64));
                }
                dec(expected); dec(actual);
                let _ = rt;
            };
            for kind in 1..6 {
                let args: Vec<Vec<u64>> = if kind >= 4 { vec![vec![n]] }
                    else if kind == 1 { levels.iter().map(|&u| vec![u as u64]).collect() }
                    else { levels.iter().flat_map(|&u| levels.iter().map(move |&v| vec![u as u64, v as u64])).collect() };
                for args in args {
                    let expected = rt.call_borrowing(rt.host.hs.level_ctor[kind], &args).unwrap() as O;
                    for &arg in &args { inc(arg as O); }
                    let actual = level_node(rt, &args, kind).unwrap() as O;
                    equal_data(rt, expected, actual);
                }
            }
            let mut lists = vec![bx(0)];
            for &u in &levels {
                let cell = unsafe { alloc_ctor(1, 2, 0) };
                inc(u); inc(*lists.last().unwrap());
                unsafe { ctor_set(cell, 0, u); ctor_set(cell, 1, *lists.last().unwrap()); }
                lists.push(cell);
                let args = [u as u64];
                let expected = rt.call_borrowing(rt.host.hs.expr_ctor[SORT], &args).unwrap() as O;
                inc(u);
                let actual = sort(rt, &args).unwrap() as O;
                equal_data(rt, expected, actual);
            }
            for &us in &lists {
                let args = [n, us as u64];
                let expected = rt.call_borrowing(rt.host.hs.expr_ctor[CONST], &args).unwrap() as O;
                inc(name); inc(us);
                let actual = constant(rt, &args).unwrap() as O;
                equal_data(rt, expected, actual);
            }
            for kind in [FVAR, MVAR] {
                let expected = rt.call_borrowing(rt.host.hs.expr_ctor[kind], &[n]).unwrap() as O;
                inc(name);
                let actual = variable(rt, &[n], kind).unwrap() as O;
                equal_data(rt, expected, actual);
            }
            for a in lists { dec(a); }
            for a in levels { dec(a); }
            dec(name);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn binding_constructors_equal_lean_on_objects_and_handles() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let native = elab.m.st().prop();
            layer.rt.host.set_test_elab(&mut elab);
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
            terms.push(expr(&mut rt.host, native).into_raw());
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
                            assert_eq!(expr_data(rt, unsafe { Ref::from_raw(actual) }).unwrap(), expr_data(rt, unsafe { Ref::from_raw(expected) }).unwrap(), "kind {kind}, type {i}");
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
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
