//! Lean's universe-parameter substitution, on expression objects and native handles.
use super::*;
use lean_rt::interp::Own;

type Params = smallvec::SmallVec<[(O, O); 4]>;

struct Subst<const CACHE: bool> {
    params: Params,
    exprs: FxHashMap<usize, O>,
    updates: [Option<u32>; 4],
}

impl<const CACHE: bool> Subst<CACHE> {
    fn level<C: Core>(&mut self, rt: &mut Rt<H<C>>, u: O) -> R<O> {
        if is_scalar(u) { inc(u); return Ok(u); }
        let t = tag_of(rt, u)?;
        if matches!(t, 1 | 2 | 3) {
            let data = if unsafe { tag(u) } == EXTERNAL { super::super::handles::level_data(rt, unsafe { Ref::from_raw(u) })? }
                else { unsafe { *(ctor_scalar(u, ctor_num_objs(u), 0) as *const u64) } };
            if (data >> 33) & 1 == 0 { inc(u); return Ok(u); }
        }
        match t {
            4 => {
                let n = field(rt, u, 0)?;
                let result = self.params.iter().find(|(p, _)| unsafe { name_eq(*p, n) }).map_or(u, |&(_, v)| v);
                inc(result);
                Ok(result)
            }
            1 => {
                let old = field(rt, u, 0)?;
                let new = self.level(rt, old)?;
                if old == new { dec(new); inc(u); Ok(u) }
                else { Ok(rt.call(rt.host.hs.level_ctor[1], &[new as u64])? as O) }
            }
            2 | 3 => {
                let old_a = field(rt, u, 0)?;
                let old_b = field(rt, u, 1)?;
                let a = self.level(rt, old_a)?;
                let b = self.level(rt, old_b)?;
                let unchanged = a == old_a && b == old_b;
                let idx = (t - 2) * 2 + usize::from(unchanged);
                let f = if let Some(f) = self.updates[idx] { f } else {
                    // `updateMax!` and `updateIMax!` simplify even when their children are unchanged.
                    let name = lean_rt::images::mk_name(["Lean.mkLevelMax'", "Lean.simpLevelMax'", "Lean.mkLevelIMax'", "Lean.simpLevelIMax'"][idx]);
                    let f = rt.find(name).expect("level update");
                    dec(name);
                    self.updates[idx] = Some(f);
                    f
                };
                let args = [a as u64, b as u64, u as u64];
                let result = rt.call_borrowing(f, &args[..if unchanged { 3 } else { 2 }]);
                dec(a);
                dec(b);
                Ok(result? as O)
            }
            _ => { inc(u); Ok(u) }
        }
    }

    fn expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: O) -> R<O> {
        if (super::super::handles::expr_flags(rt, unsafe { Ref::from_raw(e) })? >> 43) & 1 == 0 { inc(e); return Ok(e); }
        if CACHE && let Some(&r) = self.exprs.get(&(e as usize)) { inc(r); return Ok(r); }
        let t = tag_of(rt, e)?;
        let result = match t {
            SORT => {
                let old = field(rt, e, 0)?;
                let new = self.level(rt, old)?;
                if old == new { dec(new); inc(e); e }
                else { build(rt, SORT, &[new as u64])? }
            }
            CONST => {
                let mut ls = field(rt, e, 1)?;
                let mut changed = false;
                let mut levels = Vec::new();
                while !is_scalar(ls) {
                    let u = unsafe { ctor_get(ls, 0) };
                    let v = self.level(rt, u)?;
                    changed |= u != v;
                    levels.push(v);
                    ls = unsafe { ctor_get(ls, 1) };
                }
                if !changed {
                    for u in levels { dec(u); }
                    inc(e);
                    e
                } else {
                    let mut ls = bx(0);
                    for u in levels.into_iter().rev() {
                        let cons = unsafe { alloc_ctor(1, 2, 0) };
                        unsafe { ctor_set(cons, 0, u); ctor_set(cons, 1, ls); }
                        ls = cons;
                    }
                    let name = field(rt, e, 0)?;
                    inc(name);
                    build(rt, CONST, &[name as u64, ls as u64])?
                }
            }
            APP | LAM | FORALL | LET | MDATA | PROJ => {
                let (n, first) = match t { APP => (2, 0), LET => (4, 1), MDATA => (2, 1), PROJ => (3, 2), _ => (3, 1) };
                let mut args = [0u64; 5];
                let mut changed = false;
                for (i, arg) in args[..n].iter_mut().enumerate() {
                    let old = field(rt, e, i)?;
                    let new = if i >= first { self.expr(rt, old)? } else { inc(old); old };
                    changed |= new != old;
                    *arg = new as u64;
                }
                if changed {
                    let nargs = if matches!(t, LAM | FORALL | LET) { args[n] = binder_byte(rt, e, n)?; n + 1 } else { n };
                    build(rt, t, &args[..nargs])?
                } else {
                    for &a in &args[..n] { dec(a as O); }
                    inc(e);
                    e
                }
            }
            _ => { inc(e); e }
        };
        if CACHE {
            inc(result);
            self.exprs.insert(e as usize, result);
        }
        Ok(result)
    }
}

fn substitute<C: Core, const CACHE: bool>(rt: &mut Rt<H<C>>, e: O, params: Params) -> R<u64> {
    if params.is_empty() { inc(e); return Ok(e as u64); }
    let mut subst = Subst::<CACHE> { params, exprs: FxHashMap::default(), updates: [None; 4] };
    let result = subst.expr(rt, e);
    for (_, v) in subst.exprs { dec(v); }
    result.map(|o| o as u64)
}

pub(super) fn list<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    list_inner::<C, true>(rt, a)
}

fn list_no_cache<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    list_inner::<C, false>(rt, a)
}

fn list_inner<C: Core, const CACHE: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (mut ps, mut us) = (a[1] as O, a[2] as O);
    if is_scalar(ps) || is_scalar(us) || (super::super::handles::expr_flags(rt, unsafe { Ref::from_raw(a[0] as O) })? >> 43) & 1 == 0 {
        inc(a[0] as O); return Ok(a[0]);
    }
    let mut params = Params::new();
    unsafe {
        while !is_scalar(ps) && !is_scalar(us) {
            params.push((ctor_get(ps, 0), ctor_get(us, 0)));
            ps = ctor_get(ps, 1);
            us = ctor_get(us, 1);
        }
    }
    substitute::<C, CACHE>(rt, a[0] as O, params)
}

fn constant_type<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let value = unsafe { ctor_get(ctor_get(a[0] as O, 0), 0) };
    list(rt, &[unsafe { ctor_get(value, 2) } as u64, unsafe { ctor_get(value, 1) } as u64, a[1]])
}

fn list_core<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    list(rt, &[a[2], a[0], a[1]])
}

fn list_core_no_cache<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    list_no_cache(rt, &[a[2], a[0], a[1]])
}

fn array<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (ps, us) = (a[1] as O, a[2] as O);
    if unsafe { array_size(ps).min(array_size(us)) } == 0
        || (super::super::handles::expr_flags(rt, unsafe { Ref::from_raw(a[0] as O) })? >> 43) & 1 == 0 {
        inc(a[0] as O); return Ok(a[0]);
    }
    let params = unsafe { (0..array_size(ps).min(array_size(us))).map(|j| (array_get(ps, j), array_get(us, j))).collect() };
    substitute::<C, true>(rt, a[0] as O, params)
}

fn array_core<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    array(rt, &[a[2], a[0], a[1]])
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Lean.Expr.instantiateLevelParams", list, Own::Borrow);
    rt.over("Lean.Expr.instantiateLevelParamsNoCache", list_no_cache, Own::Borrow);
    rt.over("Lean.Expr.replaceNoCache._at_.Lean.Expr.instantiateLevelParamsNoCache.spec_0", list_core_no_cache, Own::Borrow);
    rt.over("Lean.ConstantInfo.instantiateTypeLevelParams", constant_type, Own::Borrow);
    rt.over("Lean.Expr.instantiateLevelParamsArray", array, Own::Borrow);
    rt.over("Lean.Expr.instantiateLevelParamsCore._at_.Lean.Expr.instantiateLevelParams.spec_0", list_core, Own::Borrow);
    rt.over("Lean.Expr.instantiateLevelParamsCore._at_.Lean.Expr.instantiateLevelParamsArray.spec_0", array_core, Own::Borrow);
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super::handles::expr;
    use lean_rt::images::mk_name;

    fn list_of(values: &[O]) -> O {
        let mut xs = bx(0);
        for &value in values.iter().rev() {
            inc(value);
            let cell = unsafe { alloc_ctor(1, 2, 0) };
            unsafe { ctor_set(cell, 0, value); ctor_set(cell, 1, xs); }
            xs = cell;
        }
        xs
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn universe_substitution_equals_lean_on_objects_and_handles() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            for name in ["Lean.Expr.replaceNoCache._at_.Lean.Expr.instantiateLevelParamsNoCache.spec_0", "Lean.Expr.instantiateLevelParamsNoCache", "Lean.ConstantInfo.instantiateTypeLevelParams", "Lean.Expr.instantiateLevelParams", "Lean.Expr.instantiateLevelParamsArray", "Lean.Expr.instantiateLevelParamsCore._at_.Lean.Expr.instantiateLevelParams.spec_0", "Lean.Expr.instantiateLevelParamsCore._at_.Lean.Expr.instantiateLevelParamsArray.spec_0"] {
                let f = rt.find(mk_name(name)).unwrap();
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
            }
            let (fl, fa) = (rt.find(mk_name("Lean.Expr.instantiateLevelParams")).unwrap(), rt.find(mk_name("Lean.Expr.instantiateLevelParamsArray")).unwrap());
            let fnc = rt.find(mk_name("Lean.Expr.instantiateLevelParamsNoCache")).unwrap();
            let fc = rt.find(mk_name("Lean.ConstantInfo.instantiateTypeLevelParams")).unwrap();
            let names = [mk_name("u"), mk_name("v"), mk_name("w")];
            let mut levels = vec![bx(0)];
            for n in names {
                levels.push(rt.call_borrowing(rt.host.hs.level_ctor[4], &[n as u64]).unwrap() as O);
            }
            levels.push(rt.call_borrowing(rt.host.hs.level_ctor[1], &[levels[1] as u64]).unwrap() as O);
            for t in [2, 3] {
                for pair in [[1, 1], [1, 2], [1, 0], [0, 1], [0, 0], [4, 1]] {
                    levels.push(rt.call_borrowing(rt.host.hs.level_ctor[t], &[levels[pair[0]] as u64, levels[pair[1]] as u64]).unwrap() as O);
                }
            }
            let mut roots = Vec::new();
            for &u in &levels { roots.push(rt.call_borrowing(rt.host.hs.expr_ctor[SORT], &[u as u64]).unwrap() as O); }
            let ls = list_of(&levels);
            roots.push(rt.call_borrowing(rt.host.hs.expr_ctor[CONST], &[names[0] as u64, ls as u64]).unwrap() as O);
            dec(ls);
            let last = roots.len() - 1;
            for t in [APP, LAM, FORALL, LET, PROJ] {
                let args = match t {
                    APP => vec![roots[last] as u64, roots[1] as u64],
                    LAM | FORALL => vec![names[0] as u64, roots[1] as u64, roots[last] as u64, 1],
                    LET => vec![names[0] as u64, roots[1] as u64, roots[last] as u64, roots[last] as u64, 0],
                    _ => vec![names[0] as u64, bx(0) as u64, roots[last] as u64],
                };
                roots.push(rt.call_borrowing(rt.host.hs.expr_ctor[t], &args).unwrap() as O);
            }
            let ordinary = roots.clone();
            for e in ordinary {
                let native = super::super::super::handles::to_expr(&mut rt.host, unsafe { Ref::from_raw(e) }).unwrap();
                roots.push(expr(&mut rt.host, native).into_raw());
            }
            for &(p, q) in [(names[0], names[1]), (names[1], names[2]), (names[0], names[0])].iter() {
                for us in [vec![], vec![levels[0]], vec![levels[2], levels[1]], vec![levels[4], levels[0], levels[3]]] {
                    let ps = [p, q];
                    let (pl, ul) = (list_of(&ps), list_of(&us));
                    for &o in &ps { inc(o); }
                    for &o in &us { inc(o); }
                    let (pa, ua) = (lean_rt::prims::array::mk_array(&ps), lean_rt::prims::array::mk_array(&us));
                    for &e in &roots {
                        for tag in 0..8 {
                            let val = unsafe { alloc_ctor(0, 3, 0) };
                            for (i, o) in [names[0], pl, e].into_iter().enumerate() { inc(o); unsafe { ctor_set(val, i, o); } }
                            let parent = unsafe { alloc_ctor(0, 1, 0) };
                            unsafe { ctor_set(parent, 0, val); }
                            let info = unsafe { alloc_ctor(tag, 1, 0) };
                            unsafe { ctor_set(info, 0, parent); }
                            let args = [info as u64, ul as u64];
                            let expected = rt.call_borrowing(fc, &args).unwrap() as O;
                            let actual = constant_type(rt, &args).unwrap() as O;
                            assert!(eq(rt, actual, expected, true).unwrap());
                            dec(expected); dec(actual); dec(info);
                        }
                        for (f, p, u, array_input) in [(fl, pl, ul, false), (fnc, pl, ul, false), (fa, pa, ua, true)] {
                            let input = [e as u64, p as u64, u as u64];
                            let expected = rt.call_borrowing(f, &input).unwrap() as O;
                            let actual = if array_input { array(rt, &input) } else if f == fnc { list_no_cache(rt, &input) } else { list(rt, &input) }.unwrap() as O;
                            assert!(eq(rt, actual, expected, true).unwrap());
                            assert_eq!(expr_data(rt, unsafe { Ref::from_raw(actual) }).unwrap(), expr_data(rt, unsafe { Ref::from_raw(expected) }).unwrap());
                            dec(actual);
                            dec(expected);
                        }
                    }
                    for o in [pl, ul, pa, ua] { dec(o); }
                }
            }
            for o in roots { dec(o); }
            for o in levels { dec(o); }
            for o in names { dec(o); }
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
