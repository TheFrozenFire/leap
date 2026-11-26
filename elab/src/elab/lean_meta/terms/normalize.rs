//! Core expression transformations, using Lean's level normalizer, head beta reduction and system checks.
use super::*;
use super::raw::*;
use lean_rt::interp::Own;
use lean_rt::typed::arg;

enum Step {
    Expr(Obj),
    Error(Obj),
    Depth,
}

struct Normalize<'a> {
    ctx: Ref<'a>,
    state: Ref<'a>,
    world: u64,
    component: Obj,
    beta: bool,
    cache: FxHashMap<u32, Vec<(Obj, Obj)>>,
}

impl Normalize<'_> {
    fn visit<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Ref, budget: usize) -> R<Step> {
        let hash = expr_data(rt, term(e))? as u32;
        if let Some(entries) = self.cache.get(&hash) {
            for (key, value) in entries {
                let same = if self.beta { super::super::boundary::eq_go(rt, &[key.borrow().raw() as u64, e.raw() as u64], true)? != 0 } else { eq(rt, term(key.borrow()), term(e), true)? };
                if same { return Ok(Step::Expr(value.clone())); }
            }
        }
        // Core.transform increments the depth on each cache miss, including leaves. Its error path
        // runs from Lean's IR, with the original context and reference syntax.
        if budget == 0 { return Ok(Step::Depth); }
        let checked = owned(super::super::boundary::check_system(rt, &[self.component.borrow().raw() as u64, self.ctx.raw() as u64, self.state.raw() as u64, self.world]))?;
        if checked.borrow().tag() != 0 { return Ok(Step::Error(checked)); }
        drop(checked);
        let t = tag_of(rt, e)?;
        macro_rules! visit {
            ($child:expr) => {
                match self.visit(rt, $child, budget - 1)? { Step::Expr(e) => e, out => return Ok(out) }
            };
        }
        let mut head = e;
        if self.beta && t == APP {
            while tag_of(rt, head)? == APP { head = field(rt, head, 0)?; }
            while tag_of(rt, head)? == MDATA { head = field(rt, head, 1)?; }
        }
        let out = if self.beta && t == APP && tag_of(rt, head)? == LAM {
            let reduced = owned(rt.call_borrowing(rt.host.fns.head_beta, &[e.raw() as u64]))?;
            let out = self.visit(rt, reduced.borrow(), budget - 1);
            drop(reduced);
            match out? { Step::Expr(e) => e, out => return Ok(out) }
        } else { match t {
            SORT if !self.beta => {
                let old = field(rt, e, 0)?;
                let new = owned(rt.call_borrowing(rt.host.fns.normalize_level, &[old.raw() as u64]))?;
                if new.borrow().same(old) { drop(new); e.to_owned() }
                else { build(rt, SORT, [new], &[])? }
            }
            CONST if !self.beta => {
                let mut us = field(rt, e, 1)?;
                let mut changed = false;
                let mut levels = Vec::new();
                while !us.is_scalar() {
                    let old = us.field(0);
                    let new = owned(rt.call_borrowing(rt.host.fns.normalize_level, &[old.raw() as u64]))?;
                    changed |= !old.same(new.borrow());
                    levels.push(new);
                    us = us.field(1);
                }
                if changed {
                    let us = Obj::list(levels.into_iter());
                    let name = field(rt, e, 0)?.to_owned();
                    build(rt, CONST, [name, us], &[])?
                } else {
                    drop(levels);
                    e.to_owned()
                }
            }
            APP => {
                // Core.transform visits an application spine's head and arguments, then uses mkAppN;
                // it does not visit or cache the intermediate application nodes.
                let mut head = e;
                let mut args = Vec::new();
                while tag_of(rt, head)? == APP {
                    args.push(field(rt, head, 1)?);
                    head = field(rt, head, 0)?;
                }
                let mut children = vec![visit!(head)];
                for arg in args.into_iter().rev() { children.push(visit!(arg)); }
                let mut children = children.into_iter();
                let mut r = children.next().expect("application head");
                for arg in children { r = build(rt, APP, [r, arg], &[])?; }
                r
            }
            LAM | FORALL | LET | MDATA | PROJ => {
                let (n, first) = match t { LET => (4, 1), MDATA => (2, 1), PROJ => (3, 2), _ => (3, 1) };
                let mut fields: smallvec::SmallVec<[Obj; 4]> = smallvec::SmallVec::new();
                let mut changed = false;
                for i in 0..n {
                    let old = field(rt, e, i)?;
                    let new = if i < first { old.to_owned() } else { visit!(old) };
                    changed |= !old.same(new.borrow());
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
        }};
        self.cache.entry(hash).or_default().push((e.to_owned(), out.clone()));
        Ok(Step::Expr(out))
    }
}

fn normalize<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    transform::<C, false>(rt, a)
}

fn beta_reduce<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    transform::<C, true>(rt, a)
}

fn transform<C: Core, const BETA: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (e, ctx, state) = unsafe { (arg(a, 0), arg(a, 1), arg(a, 2)) };
    if !BETA && super::queries::levels_normalized(rt, term(e))? {
        return Ok(io_ok(e.to_owned()).into_raw() as u64);
    }
    let (max, depth) = (ctx.field(0).field(3), ctx.field(1));
    let budget = if max.is_scalar() && depth.is_scalar() {
        let (max, depth) = (max.unbox(), depth.unbox());
        if max != 0 && depth <= max { max - depth } else { usize::MAX }
    } else { 0 };
    let mut n = Normalize { ctx, state, world: a[3], component: Obj::string("transform"), beta: BETA, cache: FxHashMap::default() };
    let out = n.visit(rt, e, budget);
    drop(n);
    match out? {
        Step::Expr(e) => Ok(io_ok(e).into_raw() as u64),
        Step::Error(e) => Ok(e.into_raw() as u64),
        Step::Depth => {
            let f = rt.current();
            original(rt, f, a)
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Lean.Meta.Sym.normalizeLevels", normalize, Own::Borrow);
    rt.over("Lean.Core.betaReduce", beta_reduce, Own::Borrow);
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::{images::mk_name, interp::Kind};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn normalization_matches_lean_with_structural_cache_and_recursion_limits() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let functions = [("Lean.Meta.Sym.normalizeLevels", normalize::<Native> as lean_rt::interp::Prim<H<Native>>), ("Lean.Core.betaReduce", beta_reduce::<Native>)].map(|(name, native)| (rt.find(mk_name(name)).unwrap(), native));
            let node = |fields: &[O]| unsafe {
                let out = alloc_ctor(0, fields.len(), 0);
                for (i, &field) in fields.iter().enumerate() { ctor_set(out, i, field); }
                out
            };
            let state = unsafe { alloc_cell(REF, node(&[bx(0); 9]), bx(0)) };
            let name = mk_name("u");
            let param = rt.call_borrowing(rt.host.hs.level_ctor[4], &[name as u64]).unwrap() as O;
            let succ = rt.call_borrowing(rt.host.hs.level_ctor[1], &[param as u64]).unwrap() as O;
            let max = rt.call_borrowing(rt.host.hs.level_ctor[2], &[param as u64, succ as u64]).unwrap() as O;
            let mut pool = Vec::new();
            for u in [bx(0), param, succ, max] {
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[SORT], &[u as u64]).unwrap() as O);
                inc(u);
                let us = unsafe { alloc_ctor(1, 2, 0) };
                unsafe { ctor_set(us, 0, u); ctor_set(us, 1, bx(0)); }
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[CONST], &[name as u64, us as u64]).unwrap() as O);
                dec(us);
            }
            let ty = pool[0];
            let var = mk_bvar(rt, 0).unwrap().into_raw();
            let lambda = rt.call_borrowing(rt.host.hs.expr_ctor[LAM], &[name as u64, ty as u64, var as u64, 0]).unwrap() as O;
            for head in [lambda, rt.call_borrowing(rt.host.hs.expr_ctor[MDATA], &[bx(0) as u64, lambda as u64]).unwrap() as O] {
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[APP], &[head as u64, pool[1] as u64]).unwrap() as O);
                dec(head);
            }
            dec(var);
            for _ in 0..2 {
                let old = pool.clone();
                for &e in &old {
                    for &t in &[APP, LAM, FORALL, LET, MDATA, PROJ] {
                        let args = match t {
                            APP => vec![e as u64, e as u64],
                            LAM | FORALL => vec![name as u64, ty as u64, e as u64, 0],
                            LET => vec![name as u64, ty as u64, e as u64, e as u64, 0],
                            MDATA => vec![bx(0) as u64, e as u64],
                            _ => vec![name as u64, bx(0) as u64, e as u64],
                        };
                        pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[t], &args).unwrap() as O);
                    }
                }
            }
            for limit in [0, 1, 2, 3, 1000] {
                let mut fields = [bx(0); 12]; fields[3] = bx(limit);
                let cold = node(&fields);
                let ctx = unsafe { alloc_ctor(0, 3, 2) };
                unsafe {
                    ctor_set(ctx, 0, cold); ctor_set(ctx, 1, bx(0)); ctor_set(ctx, 2, bx(0));
                    *ctor_scalar(ctx, 3, 0) = 0; *ctor_scalar(ctx, 3, 1) = 0;
                }
                for &e in &pool {
                    let args = [e as u64, ctx as u64, state as u64, 0];
                    for (f, native) in functions {
                        rt.fns[f as usize].kind = Kind::Ir;
                        rt.fns[f as usize].host = false;
                        let expected = rt.call_borrowing(f, &args).unwrap() as O;
                        rt.fns[f as usize].kind = Kind::Prim(native, Own::Borrow);
                        rt.fns[f as usize].host = true;
                        let actual = rt.call_borrowing(f, &args).unwrap() as O;
                        unsafe {
                            assert_eq!(tag(actual), tag(expected), "limit {limit}");
                            if tag(actual) == 0 {
                                assert!(eq(rt, term(Ref::from_raw(actual).field(0)), term(Ref::from_raw(expected).field(0)), true).unwrap());
                            } else {
                                assert_eq!(tag(ctor_get(actual, 0)), tag(ctor_get(expected, 0)));
                            }
                        }
                        dec(actual); dec(expected);
                    }
                }
                dec(ctx);
            }
            for e in pool { dec(e); }
            dec(max); dec(succ); dec(param); dec(name); dec(state);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
