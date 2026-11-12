//! Pure queries used by Lean's symbolic simplifier and grind.
use super::*;
use lean_rt::interp::Own;

fn level_list_eq<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    Ok(levels_eq(rt, a[0] as O, a[1] as O)? as u64)
}

fn levels_normalized<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    fn level_normalized<C: Core>(rt: &mut Rt<H<C>>, mut u: O) -> R<bool> {
        loop {
            if is_scalar(u) { return Ok(true); }
            match tag_of(rt, u)? {
                1 => u = field(rt, u, 0)?,
                4 | 5 => return Ok(true),
                _ => return Ok(false),
            }
        }
    }
    let mut seen = FxHashSet::default();
    let mut todo = vec![a[0] as O];
    while let Some(e) = todo.pop() {
        if !seen.insert(e as usize) { continue; }
        match tag_of(rt, e)? {
            SORT => {
                let u = field(rt, e, 0)?;
                if !level_normalized(rt, u)? { return Ok(0); }
            }
            CONST => {
                let mut us = field(rt, e, 1)?;
                while !is_scalar(us) {
                    if !level_normalized(rt, unsafe { ctor_get(us, 0) })? { return Ok(0); }
                    us = unsafe { ctor_get(us, 1) };
                }
            }
            APP => todo.extend([field(rt, e, 0)?, field(rt, e, 1)?]),
            LAM | FORALL => todo.extend([field(rt, e, 1)?, field(rt, e, 2)?]),
            LET => todo.extend([field(rt, e, 1)?, field(rt, e, 2)?, field(rt, e, 3)?]),
            MDATA => todo.push(field(rt, e, 1)?),
            PROJ => todo.push(field(rt, e, 2)?),
            _ => {}
        }
    }
    Ok(1)
}

fn parent_contains<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let mut xs = a[1] as O;
    while !is_scalar(xs) {
        if super::super::boundary::eq_go(rt, &[a[0], unsafe { ctor_get(xs, 0) } as u64], false)? != 0 { return Ok(1); }
        xs = unsafe { ctor_get(xs, 1) };
    }
    Ok(0)
}

fn alpha_eq<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (x, y) = (a[0] as O, a[1] as O);
    if x == y { return Ok(1); }
    let t = tag_of(rt, x)?;
    if t <= CONST || t == 9 { return Ok(eq(rt, x, y, false)? as u64); }
    if t != tag_of(rt, y)? { return Ok(0); }
    let same = match t {
        APP => field(rt, x, 0)? == field(rt, y, 0)? && field(rt, x, 1)? == field(rt, y, 1)?,
        LAM | FORALL => field(rt, x, 1)? == field(rt, y, 1)? && field(rt, x, 2)? == field(rt, y, 2)?,
        LET => binder_byte(rt, x, 4)? == binder_byte(rt, y, 4)?
            && field(rt, x, 2)? == field(rt, y, 2)? && field(rt, x, 3)? == field(rt, y, 3)?,
        PROJ => (unsafe { name_eq(field(rt, x, 0)?, field(rt, y, 0)?) })
            && lean_rt::prims::num::big(field(rt, x, 1)?) == lean_rt::prims::num::big(field(rt, y, 1)?)
            && field(rt, x, 2)? == field(rt, y, 2)?,
        MDATA => {
            // Metadata equality is Lean's DataValue-map equality; expression equality ignores metadata.
            let f = rt.current();
            return rt.call_ir(f, a);
        }
        _ => unreachable!("expression constructor"),
    };
    Ok(same as u64)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("_private.Lean.Meta.Sym.Util.0.Lean.Meta.Sym.levelsAlreadyNormalized", levels_normalized, Own::Borrow);
    rt.over("List.beq._at_.Lean.Core.instantiateTypeLevelParams.spec_2", level_list_eq, Own::Borrow);
    rt.over("List.elem._at_.Lean.Meta.Grind.ParentSet.insert.spec_0", parent_contains, Own::Borrow);
    rt.over("_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.alphaEq", alpha_eq, Own::Borrow);
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::images::mk_name;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn symbolic_queries_equal_lean_with_shared_and_distinct_children() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let alpha = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.alphaEq").unwrap() as u32;
            let member = rt.find(mk_name("List.elem._at_.Lean.Meta.Grind.ParentSet.insert.spec_0")).unwrap();
            let levels = rt.find(mk_name("List.beq._at_.Lean.Core.instantiateTypeLevelParams.spec_2")).unwrap();
            let normalized = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == "_private.Lean.Meta.Sym.Util.0.Lean.Meta.Sym.levelsAlreadyNormalized").unwrap() as u32;
            for f in [alpha, member, levels, normalized] {
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
            }
            let x = mk_name("x");
            let y = mk_name("y");
            let mut pool = vec![mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 1).unwrap()];
            pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[SORT], &[bx(0) as u64]).unwrap() as O);
            for name in [x, y] {
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[CONST], &[name as u64, bx(0) as u64]).unwrap() as O);
                for bi in [0, 1] {
                    for kind in [LAM, FORALL] {
                        pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[kind], &[name as u64, pool[0] as u64, pool[2] as u64, bi]).unwrap() as O);
                    }
                }
                for kind in [FVAR, MVAR] {
                    pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[kind], &[name as u64]).unwrap() as O);
                }
                for i in 0..3 {
                    pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[PROJ], &[name as u64, bx(i) as u64, pool[0] as u64]).unwrap() as O);
                }
            }
            for i in 0..3 {
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[APP], &[pool[i] as u64, pool[2] as u64]).unwrap() as O);
                for nd in [0, 1] {
                    pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[LET], &[x as u64, pool[i] as u64, pool[0] as u64, pool[2] as u64, nd]).unwrap() as O);
                }
            }
            let empty = rt.find(mk_name("Lean.KVMap.empty")).unwrap();
            let metadata = rt.call(empty, &[]).unwrap();
            for i in 0..3 {
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[MDATA], &[metadata, pool[i] as u64]).unwrap() as O);
            }
            dec(metadata as O);
            for &a in &pool {
                for &b in &pool {
                    let args = [a as u64, b as u64];
                    let expected = rt.call_borrowing(alpha, &args).unwrap();
                    // The metadata branch runs this same function's IR body.
                    rt.fns[alpha as usize].kind = lean_rt::interp::Kind::Prim(alpha_eq, Own::Borrow);
                    let actual = rt.call_borrowing(alpha, &args).unwrap();
                    rt.fns[alpha as usize].kind = lean_rt::interp::Kind::Ir;
                    assert_eq!(actual, expected, "alpha equality");
                }
            }
            let mut xs = bx(0);
            for &a in &pool {
                inc(a);
                let cell = unsafe { alloc_ctor(1, 2, 0) };
                unsafe { ctor_set(cell, 0, a); ctor_set(cell, 1, xs); }
                xs = cell;
                for &b in &pool {
                    let args = [b as u64, xs as u64];
                    assert_eq!(parent_contains(rt, &args).unwrap(), rt.call_borrowing(member, &args).unwrap());
                }
            }
            dec(xs);
            let u = rt.call_borrowing(rt.host.hs.level_ctor[4], &[x as u64]).unwrap() as O;
            let v = rt.call_borrowing(rt.host.hs.level_ctor[4], &[y as u64]).unwrap() as O;
            let max = rt.call_borrowing(rt.host.hs.level_ctor[2], &[u as u64, v as u64]).unwrap() as O;
            let mut lists = vec![bx(0)];
            for a in [bx(0), u, v, max] {
                let cell = unsafe { alloc_ctor(1, 2, 0) };
                inc(a);
                unsafe { ctor_set(cell, 0, a); ctor_set(cell, 1, bx(0)); }
                lists.push(cell);
            }
            for &us in &lists {
                let e = rt.call_borrowing(rt.host.hs.expr_ctor[CONST], &[x as u64, us as u64]).unwrap() as O;
                pool.push(e);
            }
            for &e in &pool {
                let args = [e as u64];
                assert_eq!(levels_normalized(rt, &args).unwrap(), rt.call_borrowing(normalized, &args).unwrap());
            }
            for &a in &lists {
                for &b in &lists {
                    let args = [a as u64, b as u64];
                    assert_eq!(level_list_eq(rt, &args).unwrap(), rt.call_borrowing(levels, &args).unwrap());
                }
            }
            for a in lists { dec(a); }
            dec(u); dec(v); dec(max);
            for a in pool { dec(a); }
            dec(x); dec(y);
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
