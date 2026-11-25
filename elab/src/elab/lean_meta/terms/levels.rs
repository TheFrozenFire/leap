//! Lean's universe-parameter substitution, on expression objects and native handles.
use super::*;
use lean_rt::interp::Own;
use lean_rt::typed::arg;

/// Universe parameter names and their levels, borrowed from the caller's lists or arrays.
type Params<'a> = smallvec::SmallVec<[(Ref<'a>, Ref<'a>); 4]>;

struct Subst<'a, const CACHE: bool> {
    params: Params<'a>,
    exprs: FxHashMap<usize, Obj>,
    updates: [Option<u32>; 4],
}

impl<const CACHE: bool> Subst<'_, CACHE> {
    fn level<C: Core>(&mut self, rt: &mut Rt<H<C>>, u: Ref) -> R<Obj> {
        if u.is_scalar() { return Ok(u.to_owned()); }
        let t = tag_of(rt, u)?;
        if matches!(t, 1 | 2 | 3) {
            let data = if u.is_external() { super::super::handles::level_data(rt, u)? }
                else { u.scalar_field::<u64>(u.num_objs(), 0) };
            if (data >> 33) & 1 == 0 { return Ok(u.to_owned()); }
        }
        match t {
            4 => {
                let n = field(rt, u, 0)?;
                Ok(self.params.iter().find(|(p, _)| name_eq(*p, n))
                    .map_or_else(|| u.to_owned(), |&(_, v)| v.to_owned()))
            }
            1 => {
                let old = field(rt, u, 0)?;
                let new = self.level(rt, old)?;
                if new.borrow().same(old) { drop(new); Ok(u.to_owned()) }
                else { owned(rt.call(rt.host.hs.level_ctor[1], &[new.into_raw() as u64])) }
            }
            2 | 3 => {
                let old_a = field(rt, u, 0)?;
                let old_b = field(rt, u, 1)?;
                let a = self.level(rt, old_a)?;
                let b = self.level(rt, old_b)?;
                let unchanged = a.borrow().same(old_a) && b.borrow().same(old_b);
                let idx = (t - 2) * 2 + usize::from(unchanged);
                let f = if let Some(f) = self.updates[idx] { f } else {
                    // `updateMax!` and `updateIMax!` simplify even when their children are unchanged.
                    let name = unsafe { Obj::from_raw(lean_rt::images::mk_name(["Lean.mkLevelMax'", "Lean.simpLevelMax'", "Lean.mkLevelIMax'", "Lean.simpLevelIMax'"][idx])) };
                    let f = rt.find(name.borrow().raw()).expect("level update");
                    drop(name);
                    self.updates[idx] = Some(f);
                    f
                };
                let args = [a.borrow().raw() as u64, b.borrow().raw() as u64, u.raw() as u64];
                let result = owned(rt.call_borrowing(f, &args[..if unchanged { 3 } else { 2 }]));
                drop((a, b));
                result
            }
            _ => Ok(u.to_owned()),
        }
    }

    fn expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Ref) -> R<Obj> {
        if (super::super::handles::expr_flags(rt, e)? >> 43) & 1 == 0 { return Ok(e.to_owned()); }
        if CACHE && let Some(r) = self.exprs.get(&e.addr()) { return Ok(r.clone()); }
        let t = tag_of(rt, e)?;
        let result = match t {
            SORT => {
                let old = field(rt, e, 0)?;
                let new = self.level(rt, old)?;
                if new.borrow().same(old) { drop(new); e.to_owned() }
                else { build(rt, SORT, [new], &[])? }
            }
            CONST => {
                let mut ls = field(rt, e, 1)?;
                let mut changed = false;
                let mut levels = Vec::new();
                while !ls.is_scalar() {
                    let u = ls.field(0);
                    let v = self.level(rt, u)?;
                    changed |= !u.same(v.borrow());
                    levels.push(v);
                    ls = ls.field(1);
                }
                if !changed {
                    drop(levels);
                    e.to_owned()
                } else {
                    let ls = Obj::list(levels.into_iter());
                    let name = field(rt, e, 0)?.to_owned();
                    build(rt, CONST, [name, ls], &[])?
                }
            }
            APP | LAM | FORALL | LET | MDATA | PROJ => {
                let (n, first) = match t { APP => (2, 0), LET => (4, 1), MDATA => (2, 1), PROJ => (3, 2), _ => (3, 1) };
                let mut fields: smallvec::SmallVec<[Obj; 4]> = smallvec::SmallVec::new();
                let mut changed = false;
                for i in 0..n {
                    let old = field(rt, e, i)?;
                    let new = if i >= first { self.expr(rt, old)? } else { old.to_owned() };
                    changed |= !new.borrow().same(old);
                    fields.push(new);
                }
                if changed {
                    let binder = if matches!(t, LAM | FORALL | LET) { vec![binder_byte(rt, e, n)?] } else { vec![] };
                    build(rt, t, fields, &binder)?
                } else {
                    drop(fields);
                    e.to_owned()
                }
            }
            _ => e.to_owned(),
        };
        if CACHE {
            self.exprs.insert(e.addr(), result.clone());
        }
        Ok(result)
    }
}

fn substitute<C: Core, const CACHE: bool>(rt: &mut Rt<H<C>>, e: Ref, params: Params) -> R<Obj> {
    if params.is_empty() { return Ok(e.to_owned()); }
    // On the engine's terms, its substitution is Lean's: its `max` and `imax` are `mkLevelMax'` and `mkLevelIMax'`,
    // and interned levels make the `update*!` functions' pointer tests identities.
    if e.is_external() && let Some(native) = super::super::handles::known_expr(&mut rt.host, e)? {
        let mut ps = smallvec::SmallVec::<[crate::name::Name; 4]>::new();
        let mut us = smallvec::SmallVec::<[crate::level::Level; 4]>::new();
        for &(p, u) in &params {
            let Some(u) = super::super::handles::known_level(&mut rt.host, u)? else { return Subst::<CACHE>::new(params).expr(rt, e) };
            ps.push(super::super::syntax::native_name(&mut rt.host, p.raw()));
            us.push(u);
        }
        let r = rt.elab().m.st().instantiate_lparams(native, &ps, &us);
        return Ok(if r == native { e.to_owned() } else { super::super::handles::expr(&mut rt.host, r) });
    }
    Subst::<CACHE>::new(params).expr(rt, e)
}

impl<'a, const CACHE: bool> Subst<'a, CACHE> {
    fn new(params: Params<'a>) -> Self { Subst { params, exprs: FxHashMap::default(), updates: [None; 4] } }
}

/// `instantiateLevelParams e ps us` on the lists `ps` and `us`.
fn instantiate_list<C: Core, const CACHE: bool>(rt: &mut Rt<H<C>>, e: Ref, mut ps: Ref, mut us: Ref) -> R<Obj> {
    if ps.is_scalar() || us.is_scalar() || (super::super::handles::expr_flags(rt, e)? >> 43) & 1 == 0 {
        return Ok(e.to_owned());
    }
    let mut params = Params::new();
    while !ps.is_scalar() && !us.is_scalar() {
        params.push((ps.field(0), us.field(0)));
        ps = ps.field(1);
        us = us.field(1);
    }
    substitute::<C, CACHE>(rt, e, params)
}

/// `instantiateLevelParamsArray e ps us` on the arrays `ps` and `us`.
fn instantiate_array<C: Core>(rt: &mut Rt<H<C>>, e: Ref, ps: Ref, us: Ref) -> R<Obj> {
    let n = ps.array_size().min(us.array_size());
    if n == 0 || (super::super::handles::expr_flags(rt, e)? >> 43) & 1 == 0 {
        return Ok(e.to_owned());
    }
    let params = (0..n).map(|j| (ps.array_get(j), us.array_get(j))).collect();
    substitute::<C, true>(rt, e, params)
}

fn list<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (e, ps, us) = unsafe { (arg(a, 0), arg(a, 1), arg(a, 2)) };
    instantiate_list::<C, true>(rt, e, ps, us).map(|o| o.into_raw() as u64)
}

fn list_no_cache<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (e, ps, us) = unsafe { (arg(a, 0), arg(a, 1), arg(a, 2)) };
    instantiate_list::<C, false>(rt, e, ps, us).map(|o| o.into_raw() as u64)
}

fn constant_type<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (info, us) = unsafe { (arg(a, 0), arg(a, 1)) };
    let value = info.field(0).field(0);
    instantiate_list::<C, true>(rt, value.field(2), value.field(1), us).map(|o| o.into_raw() as u64)
}

fn list_core<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (ps, us, e) = unsafe { (arg(a, 0), arg(a, 1), arg(a, 2)) };
    instantiate_list::<C, true>(rt, e, ps, us).map(|o| o.into_raw() as u64)
}

fn list_core_no_cache<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (ps, us, e) = unsafe { (arg(a, 0), arg(a, 1), arg(a, 2)) };
    instantiate_list::<C, false>(rt, e, ps, us).map(|o| o.into_raw() as u64)
}

fn array<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (e, ps, us) = unsafe { (arg(a, 0), arg(a, 1), arg(a, 2)) };
    instantiate_array(rt, e, ps, us).map(|o| o.into_raw() as u64)
}

fn array_core<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (ps, us, e) = unsafe { (arg(a, 0), arg(a, 1), arg(a, 2)) };
    instantiate_array(rt, e, ps, us).map(|o| o.into_raw() as u64)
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
            layer.rt.host.set_test_elab(&mut elab);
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
                            assert!(eq(rt, unsafe { Ref::from_raw(actual) }, unsafe { Ref::from_raw(expected) }, true).unwrap());
                            dec(expected); dec(actual); dec(info);
                        }
                        for (f, p, u, array_input) in [(fl, pl, ul, false), (fnc, pl, ul, false), (fa, pa, ua, true)] {
                            let input = [e as u64, p as u64, u as u64];
                            let expected = rt.call_borrowing(f, &input).unwrap() as O;
                            let actual = if array_input { array(rt, &input) } else if f == fnc { list_no_cache(rt, &input) } else { list(rt, &input) }.unwrap() as O;
                            assert!(eq(rt, unsafe { Ref::from_raw(actual) }, unsafe { Ref::from_raw(expected) }, true).unwrap());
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
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
