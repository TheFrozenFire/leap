//! Core expression queries and immutable cache lookups used by the symbolic simplifier and grind.
use super::*;
use lean_rt::interp::Own;
use lean_rt::typed::arg;

/// The value of `key` in a `NameMap` or `NameSet` (the same size-balanced tree in `Name.quickCmp` order), borrowed
/// from the tree.
fn name_tree_value<'a>(mut tree: Ref<'a>, key: Ref) -> Option<Ref<'a>> {
    while !tree.is_scalar() {
        match unsafe { lean_rt::name::name_quick_cmp(key.raw(), tree.field(1).raw()) } {
            std::cmp::Ordering::Less => tree = tree.field(3),
            std::cmp::Ordering::Greater => tree = tree.field(4),
            std::cmp::Ordering::Equal => return Some(tree.field(2)),
        }
    }
    None
}

/// `Option.some` of a borrowed value.
fn some(v: Ref) -> Obj {
    Obj::ctor(1, [v.to_owned()], 0)
}

fn name_map_find<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let n = a.len();
    let (tree, key) = unsafe { (arg(a, n - 2), arg(a, n - 1)) };
    Ok(name_tree_value(tree, key).map_or(Obj::scalar(0), some).into_raw() as u64)
}

fn name_map_contains<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let n = a.len();
    let (tree, key) = unsafe { (arg(a, n - 2), arg(a, n - 1)) };
    Ok(name_tree_value(tree, key).is_some() as u64)
}

fn name_tree_contains<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (key, tree) = unsafe { (arg(a, 0), arg(a, 1)) };
    Ok(name_tree_value(tree, key).is_some() as u64)
}

fn level_list_eq<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    Ok(levels_eq(rt, unsafe { arg(a, 0) }, unsafe { arg(a, 1) })? as u64)
}

/// `FunInfo.collectDeps` returns the sorted indices of free variables occurring in the expression.
fn collect_deps<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (fvars, root) = unsafe { (arg(a, 0), arg(a, 1)) };
    if !has_fvar(rt, root)? { return Ok(Obj::array(std::iter::empty()).into_raw() as u64); }
    let mut indices = FxHashMap::default();
    for i in 0..fvars.array_size() {
        let e = fvars.array_get(i);
        if tag_of(rt, e)? == FVAR {
            indices.entry(lean_rt::name::NameKey(field(rt, e, 0)?.raw())).or_insert(i);
        }
    }
    let mut deps = FxHashSet::default();
    let mut seen = FxHashSet::default();
    let mut todo = vec![root];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) || !has_fvar(rt, e)? { continue; }
        match tag_of(rt, e)? {
            FVAR => {
                if let Some(&i) = indices.get(&lean_rt::name::NameKey(field(rt, e, 0)?.raw())) { deps.insert(i); }
            }
            APP => todo.extend([field(rt, e, 0)?, field(rt, e, 1)?]),
            LAM | FORALL => todo.extend([field(rt, e, 1)?, field(rt, e, 2)?]),
            LET => todo.extend([field(rt, e, 1)?, field(rt, e, 2)?, field(rt, e, 3)?]),
            MDATA => todo.push(field(rt, e, 1)?),
            PROJ => todo.push(field(rt, e, 2)?),
            _ => {}
        }
    }
    let mut deps: Vec<_> = deps.into_iter().collect();
    deps.sort_unstable();
    Ok(Obj::array(deps.into_iter().map(Obj::scalar)).into_raw() as u64)
}

/// `Sym.levelsAlreadyNormalized`: every universe level of `root` is a successor chain over zero, a parameter or a
/// metavariable.
pub(super) fn levels_normalized<C: Core>(rt: &mut Rt<H<C>>, root: Ref) -> R<bool> {
    fn level_normalized<C: Core>(rt: &mut Rt<H<C>>, mut u: Ref) -> R<bool> {
        loop {
            if u.is_scalar() { return Ok(true); }
            match tag_of(rt, u)? {
                1 => u = field(rt, u, 0)?,
                4 | 5 => return Ok(true),
                _ => return Ok(false),
            }
        }
    }
    let mut seen = FxHashSet::default();
    let mut todo = vec![root];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) { continue; }
        match tag_of(rt, e)? {
            SORT => {
                let u = field(rt, e, 0)?;
                if !level_normalized(rt, u)? { return Ok(false); }
            }
            CONST => {
                let mut us = field(rt, e, 1)?;
                while !us.is_scalar() {
                    if !level_normalized(rt, us.field(0))? { return Ok(false); }
                    us = us.field(1);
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
    Ok(true)
}

fn levels_normalized_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    levels_normalized(rt, unsafe { arg(a, 0) }).map(u64::from)
}

fn parent_contains<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let mut xs = unsafe { arg(a, 1) };
    while !xs.is_scalar() {
        if super::super::boundary::eq_go(rt, &[a[0], xs.field(0).raw() as u64], false)? != 0 { return Ok(1); }
        xs = xs.field(1);
    }
    Ok(0)
}

/// `AlphaShareCommon.alphaEq`: equality up to physically shared children.
pub(super) fn alpha_eq_of<C: Core>(rt: &mut Rt<H<C>>, x: Ref, y: Ref) -> R<bool> {
    if x.same(y) { return Ok(true); }
    let t = tag_of(rt, x)?;
    if t <= CONST || t == 9 { return eq(rt, x, y, false); }
    if t != tag_of(rt, y)? { return Ok(false); }
    let same = |rt: &mut Rt<H<C>>, i: usize| -> R<bool> { Ok(field(rt, x, i)?.same(field(rt, y, i)?)) };
    Ok(match t {
        APP => same(rt, 0)? && same(rt, 1)?,
        LAM | FORALL => same(rt, 1)? && same(rt, 2)?,
        LET => binder_byte(rt, x, 4)? == binder_byte(rt, y, 4)? && same(rt, 2)? && same(rt, 3)?,
        PROJ => (unsafe { name_eq(field(rt, x, 0)?.raw(), field(rt, y, 0)?.raw()) })
            && lean_rt::prims::num::big(field(rt, x, 1)?.raw()) == lean_rt::prims::num::big(field(rt, y, 1)?.raw())
            && same(rt, 2)?,
        MDATA => {
            if !same(rt, 1)? { return Ok(false); }
            let args = [field(rt, x, 0)?.raw() as u64, field(rt, y, 0)?.raw() as u64];
            return Ok(rt.call_borrowing(rt.host.fns.kvmap_eqv, &args)? != 0);
        }
        _ => unreachable!("expression constructor"),
    })
}

fn alpha_eq<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    alpha_eq_of(rt, unsafe { arg(a, 0) }, unsafe { arg(a, 1) }).map(u64::from)
}

/// The entry of persistent hash map `node` whose key is alpha-equivalent to `key`, borrowed from the map.
pub(super) fn alpha_find<'a, C: Core>(rt: &mut Rt<H<C>>, node: Ref<'a>, hash: u64, key: Ref) -> R<Option<(Ref<'a>, Ref<'a>)>> {
    let found = unsafe { super::super::phm::phm_find(node.raw(), hash, |other| alpha_eq_of(rt, key, Ref::from_raw(other)))? };
    Ok(found.map(|(k, v)| unsafe { (Ref::from_raw(k), Ref::from_raw(v)) }))
}

fn alpha_find_key<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (node, key, default) = unsafe { (arg(a, 0), arg(a, 2), arg(a, 3)) };
    let found = alpha_find(rt, node, a[1], key)?.map_or(default, |(key, _)| key);
    Ok(found.to_owned().into_raw() as u64)
}

fn alpha_find_entry<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (node, key) = unsafe { (arg(a, 0), arg(a, 2)) };
    let Some((key, value)) = alpha_find(rt, node, a[1], key)? else { return Ok(bx(0) as u64); };
    Ok(Obj::ctor(1, [Obj::ctor(0, [key.to_owned(), value.to_owned()], 0)], 0).into_raw() as u64)
}

fn core_type_cache<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], state: usize) -> R<u64> {
    let (info, us, state) = unsafe { (arg(a, 0), arg(a, 1), arg(a, state)) };
    let name = info.field(0);
    let map = state.cell().field(5).field(0);
    let found = unsafe { super::super::phm::phm_find(map.raw(), lean_rt::name::name_hash(name.raw()), |other| Ok::<_, lean_rt::interp::Trap>(name_eq(name.raw(), other)))? };
    if let Some((_, pair)) = found {
        let pair = unsafe { Ref::from_raw(pair) };
        if levels_eq(rt, us, pair.field(0))? {
            return Ok(io_ok(pair.field(1).to_owned()).into_raw() as u64);
        }
    }
    // Lean's miss path instantiates the type and inserts its result into this Core.State's cache.
    let f = rt.current();
    original(rt, f, a)
}

fn core_type_cache_reduced<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { core_type_cache(rt, a, 2) }
fn core_type_cache_full<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { core_type_cache(rt, a, 3) }

fn expr_assoc_find<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let mut list = unsafe { arg(a, 1) };
    while !list.is_scalar() {
        if super::super::boundary::eq_go(rt, &[a[0], list.field(0).raw() as u64], true)? != 0 {
            return Ok(some(list.field(1)).into_raw() as u64);
        }
        list = list.field(2);
    }
    Ok(bx(0) as u64)
}

fn reducibility_search<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (entries, key, lo, hi) = unsafe { (arg(a, 0), arg(a, 1).field(0), arg(a, 2), arg(a, 3)) };
    if !lo.is_scalar() || !hi.is_scalar() { return rt.fallback(a); }
    let found = unsafe {
        lean_rt::prims::array::bin_search(entries.raw(), lo.unbox(), hi.unbox(), |entry| {
            lean_rt::name::name_quick_cmp(Ref::from_raw(entry).field(0).raw(), key.raw())
        })
    };
    Ok(found.map_or(Obj::scalar(0), |entry| some(unsafe { Ref::from_raw(entry) })).into_raw() as u64)
}

fn grind_const_info<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let env = unsafe { arg(a, 4) }.cell().field(0);
    let Some(info) = super::super::env::lookup_constant(rt, env.raw(), a[0] as O)? else { return rt.fallback(a); };
    Ok(io_ok(unsafe { Obj::from_raw(info.into_object()) }).into_raw() as u64)
}

/// `Sym.isUnfoldReducibleTarget`: a constant's status is independent of its universe arguments.
pub(super) fn unfold_target<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let env = unsafe { arg(a, a.len() - 2) }.cell().field(0);
    let [status, projection] = rt.host.fns.unfold_queries;
    let mut constants = FxHashMap::default();
    let mut seen = FxHashSet::default();
    let mut todo = vec![unsafe { arg(a, 0) }];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) { continue; }
        match tag_of(rt, e)? {
            CONST => {
                let name = field(rt, e, 0)?;
                let key = lean_rt::name::NameKey(name.raw());
                let candidate = match constants.get(&key) {
                    Some(&value) => value,
                    None => {
                        let mut candidate = rt.call_borrowing(status, &[env.raw() as u64, name.raw() as u64])? == 0;
                        if candidate && !name.is_scalar() && name.tag() == 1 {
                            let prefix = name.field(0);
                            if !prefix.is_scalar() && prefix.tag() == 1 {
                                let root = prefix.field(0);
                                if !root.is_scalar() && root.tag() == 1 && root.field(0).same(Ref::scalar(0))
                                    && root.field(1).bytes() == b"Lean" && prefix.field(1).bytes() == b"Grind"
                                    && matches!(name.field(1).bytes(), b"EqMatch" | b"MatchCond" | b"nestedDecidable")
                                { candidate = false; }
                            }
                        }
                        if candidate {
                            let info = owned(rt.call_borrowing(projection, &[env.raw() as u64, name.raw() as u64]))?;
                            candidate = info.borrow().is_scalar();
                        }
                        constants.insert(key, candidate);
                        candidate
                    }
                };
                if candidate { return Ok(io_ok(Obj::scalar(1)).into_raw() as u64); }
            }
            APP => todo.extend([field(rt, e, 1)?, field(rt, e, 0)?]),
            LAM | FORALL => todo.extend([field(rt, e, 2)?, field(rt, e, 1)?]),
            LET => todo.extend([field(rt, e, 3)?, field(rt, e, 2)?, field(rt, e, 1)?]),
            MDATA => todo.push(field(rt, e, 1)?),
            PROJ => todo.push(field(rt, e, 2)?),
            _ => {}
        }
    }
    Ok(io_ok(Obj::scalar(0)).into_raw() as u64)
}

fn app_of_arity<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], skip_metadata: bool) -> R<u64> {
    let (mut e, name, arity) = unsafe { (arg(a, 0), arg(a, 1), arg(a, 2)) };
    // A spine has at most as many nodes as fit in the address space.
    if !arity.is_scalar() { return Ok(0); }
    let mut remaining = arity.unbox();
    loop {
        let tag = tag_of(rt, e)?;
        if skip_metadata && tag == MDATA { e = field(rt, e, 1)?; continue; }
        if remaining == 0 {
            return Ok(u64::from(tag == CONST && unsafe { lean_rt::name::name_eq(field(rt, e, 0)?.raw(), name.raw()) }));
        }
        if tag != APP { return Ok(0); }
        e = field(rt, e, 0)?;
        remaining -= 1;
    }
}

/// Find an erased FVarId key in a Lean hash map using its derived hash and scrambled bucket index.
fn fvar_hashmap_find<'a>(map: Ref<'a>, key: Ref<'_>) -> Option<Ref<'a>> {
    let buckets = map.field(1);
    let hash = lean_rt::name::mix_hash(0, unsafe { lean_rt::name::name_hash(key.raw()) });
    let fold = hash ^ (hash >> 32);
    let index = ((fold ^ (fold >> 16)) as usize) & (buckets.array_size() - 1);
    let mut list = buckets.array_get(index);
    while !list.is_scalar() {
        if unsafe { name_eq(list.field(0).raw(), key.raw()) } {
            return Some(list.field(1));
        }
        list = list.field(2);
    }
    None
}

fn fvar_hashmap_get<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (map, key) = unsafe { (arg(a, 0), arg(a, 1)) };
    Ok(fvar_hashmap_find(map, key).map_or(bx(0), |value| some(value).into_raw()) as u64)
}

fn fvar_hashmap_get_default<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (map, key, default) = unsafe { (arg(a, 0), arg(a, 1), arg(a, 2)) };
    Ok(fvar_hashmap_find(map, key).unwrap_or(default).to_owned().into_raw() as u64)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Std.DHashMap.Internal.Raw₀.Const.get?._at_.Lean.Compiler.LCNF.getType.spec_0._redArg", fvar_hashmap_get, Own::Borrow);
    if std::env::var_os("LEAP_AB_BRANCH_HASH_LOOKUP").is_some() {
        rt.over("Std.DHashMap.Internal.Raw₀.Const.getD._at_.Lean.Compiler.LCNF.UnreachableBranches.findVarValue.spec_0._redArg",
            fvar_hashmap_get_default, Own::Borrow);
    }
    rt.over("Lean.Expr.isAppOfArity", |rt, a| app_of_arity(rt, a, false), Own::Borrow);
    rt.over("Lean.Expr.isAppOfArity'", |rt, a| app_of_arity(rt, a, true), Own::Borrow);
    rt.over("Lean.NameMap.find?", name_map_find, Own::Borrow);
    rt.over("Std.DTreeMap.Internal.Impl.Const.get?._at_.Lean.NameMap.find?.spec_0._redArg", name_map_find, Own::Borrow);
    rt.over("Lean.NameMap.contains", name_map_contains, Own::Borrow);
    rt.over("Lean.NameSet.contains", name_map_contains, Own::Borrow);
    rt.over("Std.DTreeMap.Internal.Impl.contains._at_.Lean.NameMap.contains.spec_0._redArg", name_tree_contains, Own::Borrow);
    for name in ["Lean.Meta.Sym.isUnfoldReducibleTarget", "Lean.Meta.Sym.isUnfoldReducibleTarget._redArg"] {
        rt.over(name, unfold_target, Own::Borrow);
    }
    rt.over("_private.Lean.Meta.FunInfo.0.Lean.Meta.collectDeps", collect_deps, Own::Borrow);
    rt.over("Lean.getConstInfo._at_._private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.classifyResultType.spec_0", grind_const_info, Own::Borrow);
    rt.over("Array.binSearchAux._at_.Lean.getReducibilityStatusCore.spec_1._redArg", reducibility_search, Own::Borrow);
    rt.over("Lean.Name.quickLt", |_, a| Ok(unsafe { lean_rt::name::name_quick_cmp(arg(a, 0).raw(), arg(a, 1).raw()).is_lt() } as u64), Own::Borrow);
    for name in ["Lean.Name.quickCmp", "_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl"] {
        rt.over(name, |_, a| Ok(lean_rt::prog::eval_bi(lean_rt::prog::Bi::NameCmp, [a[0], a[1]]).unwrap()), Own::Borrow);
    }
    rt.over("_private.Lean.Meta.Sym.Util.0.Lean.Meta.Sym.levelsAlreadyNormalized", levels_normalized_in, Own::Borrow);
    rt.over("List.beq._at_.Lean.Core.instantiateTypeLevelParams.spec_2", level_list_eq, Own::Borrow);
    rt.over("List.elem._at_.Lean.Meta.Grind.ParentSet.insert.spec_0", parent_contains, Own::Borrow);
    rt.over("_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.alphaEq", alpha_eq, Own::Borrow);
    rt.over("Lean.PersistentHashMap.findKeyDAux._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_0._redArg", alpha_find_key, Own::Borrow);
    rt.over("Lean.PersistentHashMap.findEntryAux._at_.Lean.PersistentHashMap.findEntry?._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go.spec_0.spec_0._redArg", alpha_find_entry, Own::Borrow);
    rt.over("Lean.Core.instantiateTypeLevelParams._redArg", core_type_cache_reduced, Own::Borrow);
    rt.over("Lean.Core.instantiateTypeLevelParams", core_type_cache_full, Own::Borrow);
    for name in [
        "Std.DHashMap.Internal.AssocList.get?._at_.Std.DHashMap.Internal.Raw₀.Const.get?._at_._private.Lean.Meta.Transform.0.Lean.Core.transform.visit._at_.Lean.Core.transform._at_.Lean.Meta.Sym.normalizeLevels.spec_1.spec_1.spec_4.spec_5._redArg",
        "Std.DHashMap.Internal.AssocList.get?._at_.Std.DHashMap.Internal.Raw₀.Const.get?._at_._private.Lean.Meta.Transform.0.Lean.Meta.transformWithCache.visit._at_.Lean.Meta.transform._at_.Lean.Meta.Sym.unfoldReducible.spec_0.spec_0.spec_4.spec_5._redArg",
    ] {
        rt.over(name, expr_assoc_find, Own::Borrow);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super::handles::expr;
    use lean_rt::images::mk_name;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_fvar_hashmap_lookup_matches_lean_buckets_and_collisions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let f = super::super::super::fun(rt, "Std.DHashMap.Internal.Raw₀.Const.get?._at_.Lean.Compiler.LCNF.getType.spec_0._redArg");
            let keys: Vec<_> = (0..192).map(|i| match i {
                0 => bx(0),
                1 => mk_name("hashmap.λ"),
                _ if i % 3 == 0 => lean_rt::name::mk_name_num(mk_name("hashmap"), i),
                _ => mk_name(&format!("hashmap.key{i}")),
            }).collect();
            for n in [1, 2, 16, 64, 256] {
                unsafe {
                    let mut buckets = vec![bx(0); n];
                    for (i, &key) in keys[..128].iter().enumerate() {
                        let hash = lean_rt::name::mix_hash(0, lean_rt::name::name_hash(key));
                        let fold = hash ^ (hash >> 32);
                        let index = ((fold ^ (fold >> 16)) as usize) & (n - 1);
                        let list = alloc_ctor(1, 3, 0);
                        inc(key);
                        ctor_set(list, 0, key);
                        let value = alloc_ctor(0, 1, 0);
                        ctor_set(value, 0, bx(i));
                        ctor_set(list, 1, value);
                        ctor_set(list, 2, buckets[index]);
                        buckets[index] = list;
                    }
                    let map = alloc_ctor(0, 2, 0);
                    ctor_set(map, 0, bx(128));
                    ctor_set(map, 1, lean_rt::prims::array::mk_array(&buckets));
                    for (i, &key) in keys.iter().enumerate() {
                        // A distinct allocation checks structural Name equality.
                        let query = match i {
                            0 => bx(0),
                            _ if i > 1 && i % 3 == 0 => lean_rt::name::mk_name_num(mk_name("hashmap"), i),
                            _ => mk_name(&lean_rt::name::name_string(key)),
                        };
                        let args = [map as u64, query as u64];
                        let expected = rt.call_ir(f, &args).unwrap() as O;
                        let actual = fvar_hashmap_get(rt, &args).unwrap() as O;
                        assert_eq!(is_scalar(actual), is_scalar(expected), "bucket count {n}, key {i}");
                        assert_eq!(is_scalar(actual), i >= 128);
                        if i < 128 {
                            assert_eq!(ctor_get(actual, 0), ctor_get(expected, 0));
                            assert_eq!(unbx(ctor_get(ctor_get(actual, 0), 0)), i);
                        }
                        dec(actual); dec(expected); dec(query);
                    }
                    dec(map);
                }
            }
            for key in keys { dec(key); }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn application_arity_queries_match_lean_with_metadata_and_partial_spines() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let functions = ["Lean.Expr.isAppOfArity", "Lean.Expr.isAppOfArity'"]
                .map(|name| super::super::super::fun(rt, name));
            let name = mk_name("arity.head");
            let other = mk_name("arity.other");
            inc(name);
            let head = build(rt, CONST, [unsafe { Obj::from_raw(name) }, Obj::scalar(0)], &[]).unwrap().into_raw();
            let arg = mk_bvar(rt, 0).unwrap().into_raw();
            let mut nodes = vec![head];
            for depth in 0..32 {
                let last = *nodes.last().unwrap();
                inc(last); inc(arg);
                nodes.push(build(rt, APP, unsafe { [Obj::from_raw(last), Obj::from_raw(arg)] }, &[]).unwrap().into_raw());
                if depth % 3 == 0 {
                    inc(*nodes.last().unwrap());
                    let last = unsafe { Obj::from_raw(*nodes.last().unwrap()) };
                    nodes.push(build(rt, MDATA, [Obj::scalar(0), last], &[]).unwrap().into_raw());
                }
            }
            for &e in &nodes {
                for arity in 0..=34 {
                    for n in [name, other] {
                        let args = [e as u64, n as u64, bx(arity) as u64];
                        for (i, &f) in functions.iter().enumerate() {
                            let expected = rt.call_ir(f, &args).unwrap();
                            assert_eq!(app_of_arity(rt, &args, i != 0).unwrap(), expected);
                        }
                    }
                }
            }
            let huge = lean_rt::prims::num::mk_nat(num_bigint::BigInt::from(1u8) << 100);
            for &e in &nodes {
                let args = [e as u64, name as u64, huge as u64];
                for (i, &f) in functions.iter().enumerate() {
                    inc(huge);
                    assert_eq!(app_of_arity(rt, &args, i != 0).unwrap(), rt.call_ir(f, &args).unwrap());
                }
            }
            dec(huge);
            for e in nodes { dec(e); }
            dec(arg); dec(name); dec(other);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn name_map_queries_equal_lean_for_persistent_maps_and_sets() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let seams: [(&str, lean_rt::interp::Prim<H<Native>>); 5] = [
                ("Lean.NameMap.find?", name_map_find),
                ("Std.DTreeMap.Internal.Impl.Const.get?._at_.Lean.NameMap.find?.spec_0._redArg", name_map_find),
                ("Lean.NameMap.contains", name_map_contains),
                ("Lean.NameSet.contains", name_map_contains),
                ("Std.DTreeMap.Internal.Impl.contains._at_.Lean.NameMap.contains.spec_0._redArg", name_tree_contains),
            ];
            let functions: Vec<_> = seams.iter().map(|(name, _)| super::super::super::fun(rt, name)).collect();
            for &f in &functions {
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
            }
            let insert = super::super::super::fun(rt, "Lean.NameMap.insert");
            let set_insert = super::super::super::fun(rt, "Lean.NameSet.insert");
            let mut names: Vec<_> = ["", "tree", "tree.child", "tree.λ", "other", "tree.0"].into_iter().map(mk_name).collect();
            for i in 0..64 {
                let parent = mk_name("tree");
                names.push(lean_rt::name::mk_name_num(parent, i));
            }
            // Equal keys need not share their objects with the keys stored in a map.
            let queries: Vec<_> = names.iter().copied().chain([mk_name("missing"), mk_name("tree.child")]).collect();
            let mut trees = vec![(bx(1), bx(1))];
            for reverse in [false, true] {
                let (mut map, mut set) = (bx(1), bx(1));
                for j in 0..names.len() {
                    let i = if reverse { names.len() - 1 - j } else { j };
                    inc(names[i]);
                    let value = lean_rt::name::mk_name_str(names[i], "value");
                    let next = rt.call_borrowing(insert, &[bx(0) as u64, map as u64, names[i] as u64, value as u64]).unwrap() as O;
                    let next_set = rt.call_borrowing(set_insert, &[set as u64, names[i] as u64]).unwrap() as O;
                    dec(value); dec(map); dec(set);
                    (map, set) = (next, next_set);
                    if j % 9 == 0 || j + 1 == names.len() { inc(map); inc(set); trees.push((map, set)); }
                }
                dec(map); dec(set);
            }
            let mut retained = Vec::new();
            for &(map, set) in &trees {
                for &key in &queries {
                    for (i, &f) in functions.iter().enumerate() {
                        let args = match i {
                            0 | 2 => vec![bx(0) as u64, map as u64, key as u64],
                            1 => vec![map as u64, key as u64],
                            3 => vec![set as u64, key as u64],
                            _ => vec![key as u64, map as u64],
                        };
                        let expected = rt.call_borrowing(f, &args).unwrap();
                        let actual = seams[i].1(rt, &args).unwrap();
                        if i < 2 {
                            unsafe {
                                assert_eq!(is_scalar(actual as O), is_scalar(expected as O));
                                if !is_scalar(expected as O) {
                                    assert_eq!(ctor_get(actual as O, 0), ctor_get(expected as O, 0));
                                    retained.push(actual as O); inc(actual as O);
                                }
                            }
                            dec(expected as O); dec(actual as O);
                        } else { assert_eq!(actual, expected); }
                    }
                }
            }
            for (map, set) in trees { dec(map); dec(set); }
            for result in retained {
                unsafe { assert_eq!(lean_rt::name::name_string(ctor_get(result, 0)).rsplit('.').next(), Some("value")); }
                dec(result);
            }
            for query in &queries[names.len()..] { dec(*query); }
            for name in names { dec(name); }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn unfold_targets_equal_lean_across_environment_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let name = elab.m.st().names.of("UnfoldQuery.target");
            let native = elab.m.st().cnst(name, &[]);
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let native = expr(&mut rt.host, native).into_raw();
            let mut env = super::super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_object();
            let initial = env; inc(initial);
            let set = super::super::super::fun(rt, "_private.Lean.ReducibilityAttrs.0.Lean.setReducibilityStatusCore");
            let projection = super::super::super::fun(rt, "Lean.addProjectionFnInfo");
            let target = super::super::super::fun(rt, "Lean.Meta.Sym.isUnfoldReducibleTarget._redArg");
            let full = super::super::super::fun(rt, "Lean.Meta.Sym.isUnfoldReducibleTarget");
            for f in [target, full] {
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
            }
            let names: Vec<_> = ["UnfoldQuery.target", "UnfoldQuery.proj", "Lean.Grind.EqMatch", "Lean.Grind.MatchCond", "Lean.Grind.nestedDecidable", "Other.Grind.EqMatch", "Lean.Grind.EqMatch.child"].into_iter().map(mk_name).collect();
            for &name in &names {
                let next = rt.call_borrowing(set, &[env as u64, name as u64, 0, 0, bx(0) as u64]).unwrap() as O;
                dec(env); env = next;
            }
            let extended = rt.call_borrowing(projection, &[env as u64, names[1] as u64, names[0] as u64, bx(0) as u64, bx(0) as u64, 0]).unwrap() as O;
            let mut pool = vec![native, mk_bvar(rt, 0).unwrap().into_raw()];
            for &name in &names {
                let u = rt.call_borrowing(rt.host.hs.level_ctor[4], &[name as u64]).unwrap() as O;
                let list = unsafe { alloc_ctor(1, 2, 0) };
                unsafe { ctor_set(list, 0, u); ctor_set(list, 1, bx(0)); }
                for us in [bx(0), list] {
                    pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[CONST], &[name as u64, us as u64]).unwrap() as O);
                    dec(us);
                }
            }
            let atoms = pool.clone();
            let empty = super::super::super::fun(rt, "Lean.KVMap.empty");
            let metadata = rt.call(empty, &[]).unwrap();
            for &e in &atoms {
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[APP], &[e as u64, e as u64]).unwrap() as O);
                for kind in [LAM, FORALL] {
                    pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[kind], &[names[0] as u64, e as u64, pool[1] as u64, 0]).unwrap() as O);
                }
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[LET], &[names[0] as u64, pool[1] as u64, e as u64, pool[1] as u64, 0]).unwrap() as O);
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[MDATA], &[metadata, e as u64]).unwrap() as O);
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[PROJ], &[names[0] as u64, bx(0) as u64, e as u64]).unwrap() as O);
            }
            dec(metadata as O);
            for source in [initial, env, extended, env, initial] {
                let core = unsafe { alloc_ctor(0, 1, 0) };
                inc(source); unsafe { ctor_set(core, 0, source); }
                let state = unsafe { alloc_cell(REF, core, bx(0)) };
                for &e in &pool {
                    for args in [vec![e as u64, state as u64, 0], vec![e as u64, bx(0) as u64, state as u64, 0]] {
                        let f = if args.len() == 3 { target } else { full };
                        let expected = rt.call_borrowing(f, &args).unwrap() as O;
                        let actual = unfold_target(rt, &args).unwrap() as O;
                        unsafe { assert_eq!(ctor_get(actual, 0), ctor_get(expected, 0)); }
                        dec(actual); dec(expected);
                    }
                }
                dec(state);
            }
            for e in pool { dec(e); }
            for n in names { dec(n); }
            rt.host.reducibility.clear();
            dec(extended); dec(env); dec(initial);
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }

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
            let search = rt.find(mk_name("Array.binSearchAux._at_.Lean.getReducibilityStatusCore.spec_1._redArg")).unwrap();
            rt.fns[search as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[search as usize].host = false;
            unsafe {
                let mut names: Vec<_> = (0..20).map(|i| mk_name(&format!("Search.n{i}"))).collect();
                names.sort_by(|&a, &b| lean_rt::name::name_quick_cmp(a, b));
                let mut entries = Vec::new();
                for (i, &name) in names.iter().enumerate() {
                    for j in 0..2 {
                        let entry = alloc_ctor(0, 2, 0);
                        inc(name); ctor_set(entry, 0, name); ctor_set(entry, 1, bx(i * 2 + j));
                        entries.push(entry);
                    }
                }
                for &entry in &entries { inc(entry); }
                let array = lean_rt::prims::array::mk_array(&entries);
                for lo in [0, entries.len() / 3, entries.len() - 1] {
                    for hi in [lo, (lo + entries.len() - 1) / 2, entries.len() - 1] {
                        for &key in &entries {
                            let args = [array as u64, key as u64, bx(lo) as u64, bx(hi) as u64];
                            let expected = rt.call_borrowing(search, &args).unwrap() as O;
                            let actual = reducibility_search(rt, &args).unwrap() as O;
                            assert_eq!(is_scalar(actual), is_scalar(expected));
                            if !is_scalar(actual) { assert_eq!(ctor_get(actual, 0), ctor_get(expected, 0)); }
                            dec(actual); dec(expected);
                        }
                    }
                }
                dec(array);
                for entry in entries { dec(entry); }
                for name in names { dec(name); }
            }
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
            let mut pool = vec![mk_bvar(rt, 0).unwrap().into_raw(), mk_bvar(rt, 0).unwrap().into_raw(), mk_bvar(rt, 1).unwrap().into_raw()];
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
            let dependencies = super::super::super::fun(rt, "_private.Lean.Meta.FunInfo.0.Lean.Meta.collectDeps");
            rt.fns[dependencies as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[dependencies as usize].host = false;
            // Include repeated variables, non-variables and structurally equal but distinct terms.
            let mut vars = pool.clone();
            vars.extend(pool.iter().rev().copied());
            for &e in &vars { inc(e); }
            let vars = lean_rt::prims::array::mk_array(&vars);
            let mut applications = Vec::new();
            for &e in &pool {
                for &arg in &pool {
                    applications.push(rt.call_borrowing(rt.host.hs.expr_ctor[APP], &[e as u64, arg as u64]).unwrap() as O);
                }
            }
            for &e in pool.iter().chain(&applications) {
                let args = [vars as u64, e as u64];
                let expected = rt.call_borrowing(dependencies, &args).unwrap() as O;
                let actual = collect_deps(rt, &args).unwrap() as O;
                unsafe {
                    assert_eq!(array_size(actual), array_size(expected));
                    for i in 0..array_size(actual) { assert_eq!(array_get(actual, i), array_get(expected, i)); }
                }
                dec(actual); dec(expected);
            }
            for e in applications { dec(e); }
            dec(vars);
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
            let find_key = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == "Lean.PersistentHashMap.findKeyDAux._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_0._redArg").unwrap() as u32;
            let find_entry = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == "Lean.PersistentHashMap.findEntryAux._at_.Lean.PersistentHashMap.findEntry?._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go.spec_0.spec_0._redArg").unwrap() as u32;
            for f in [find_key, find_entry] {
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
            }
            let node = |kind, fields: &[O]| unsafe {
                let out = alloc_ctor(kind, fields.len(), 0);
                for (i, &field) in fields.iter().enumerate() { ctor_set(out, i, field); }
                out
            };
            // Collision order, empty slots, direct entries, and shared nested references.
            for length in [0, 1, pool.len() / 2, pool.len()] {
                for &e in &pool[..length] { inc(e); }
                let keys = lean_rt::prims::array::mk_array(&pool[..length]);
                let values = lean_rt::prims::array::mk_array(&(0..length).map(bx).collect::<Vec<_>>());
                let collision = node(1, &[keys, values]);
                inc(pool[0]);
                let direct = node(0, &[pool[0], bx(17)]);
                inc(collision);
                let reference = node(1, &[collision]);
                let mut slots = vec![bx(2); 32];
                slots[3] = direct; slots[7] = reference;
                let branch = node(0, &[lean_rt::prims::array::mk_array(&slots)]);
                for (root, hash) in [(collision, 0), (branch, 3), (branch, 7), (branch, 15)] {
                    for &key in &pool {
                        let args = [root as u64, hash, key as u64, pool[0] as u64];
                        let expected = rt.call_borrowing(find_key, &args).unwrap() as O;
                        let actual = alpha_find_key(rt, &args).unwrap() as O;
                        assert_eq!(actual, expected);
                        dec(actual); dec(expected);
                        let expected = rt.call_borrowing(find_entry, &args[..3]).unwrap() as O;
                        let actual = alpha_find_entry(rt, &args[..3]).unwrap() as O;
                        unsafe {
                            assert_eq!(is_scalar(actual), is_scalar(expected));
                            if is_scalar(actual) { assert_eq!(actual, expected); }
                            if !is_scalar(actual) {
                                let (actual, expected) = (ctor_get(actual, 0), ctor_get(expected, 0));
                                assert_eq!(ctor_get(actual, 0), ctor_get(expected, 0));
                                assert_eq!(ctor_get(actual, 1), ctor_get(expected, 1));
                            }
                        }
                        dec(actual); dec(expected);
                    }
                }
                dec(branch); dec(collision);
            }
            let assoc = rt.fns.iter().position(|f| {
                let n = lean_rt::name::name_string(f.name);
                n.starts_with("Std.DHashMap.Internal.AssocList.get?.") && n.contains("normalizeLevels") && n.ends_with("._redArg")
            }).unwrap() as u32;
            rt.fns[assoc as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[assoc as usize].host = false;
            let mut associations = bx(0);
            for (i, &key) in pool.iter().enumerate() {
                inc(key);
                associations = node(1, &[key, bx(i), associations]);
                for &query in &pool {
                    let args = [query as u64, associations as u64];
                    let expected = rt.call_borrowing(assoc, &args).unwrap() as O;
                    let actual = expr_assoc_find(rt, &args).unwrap() as O;
                    assert_eq!(is_scalar(actual), is_scalar(expected));
                    if is_scalar(actual) { assert_eq!(actual, expected); }
                    else { unsafe { assert_eq!(ctor_get(actual, 0), ctor_get(expected, 0)); } }
                    dec(actual); dec(expected);
                }
            }
            dec(associations);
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
                assert_eq!(levels_normalized_in(rt, &args).unwrap(), rt.call_borrowing(normalized, &args).unwrap());
            }
            for &a in &lists {
                for &b in &lists {
                    let args = [a as u64, b as u64];
                    assert_eq!(level_list_eq(rt, &args).unwrap(), rt.call_borrowing(levels, &args).unwrap());
                }
            }
            let instantiate = rt.find(mk_name("Lean.Core.instantiateTypeLevelParams._redArg")).unwrap();
            rt.fns[instantiate as usize].host = false;
            let empty_map = node(0, &[lean_rt::prims::array::mk_array(&[bx(2); 32])]);
            inc(empty_map);
            let cache = node(0, &[empty_map, empty_map]);
            inc(cache);
            let state = |cache| {
                let mut fields = [bx(0); 9]; fields[5] = cache;
                unsafe { alloc_cell(REF, node(0, &fields), bx(0)) }
            };
            let (expected_state, actual_state) = (state(cache), state(cache));
            inc(x);
            let params = node(1, &[x, bx(0)]);
            let ty = rt.call_borrowing(rt.host.hs.expr_ctor[SORT], &[u as u64]).unwrap() as O;
            inc(x);
            let cv = node(0, &[x, params, ty]);
            for &us in lists.iter().chain(lists.iter().rev()).chain(lists.iter()) {
                rt.fns[instantiate as usize].kind = lean_rt::interp::Kind::Ir;
                let expected = rt.call_borrowing(instantiate, &[cv as u64, us as u64, expected_state as u64, 0]).unwrap() as O;
                rt.fns[instantiate as usize].kind = lean_rt::interp::Kind::Prim(core_type_cache_reduced, Own::Borrow);
                let actual = rt.call_borrowing(instantiate, &[cv as u64, us as u64, actual_state as u64, 0]).unwrap() as O;
                unsafe {
                    assert_eq!(tag(actual), tag(expected));
                    assert!(eq(rt, Ref::from_raw(actual).field(0), Ref::from_raw(expected).field(0), true).unwrap());
                    let cached = |state| ctor_get(ctor_get(*cell_val(state), 5), 0);
                    let (mut a, mut e) = (Vec::new(), Vec::new());
                    super::super::super::phm::phm_all(cached(actual_state), &mut a);
                    super::super::super::phm::phm_all(cached(expected_state), &mut e);
                    assert_eq!(a.len(), 1); assert_eq!(e.len(), 1);
                    assert!(name_eq(a[0].0, e[0].0));
                    assert!(levels_eq(rt, Ref::from_raw(a[0].1).field(0), Ref::from_raw(e[0].1).field(0)).unwrap());
                    assert!(eq(rt, Ref::from_raw(a[0].1).field(1), Ref::from_raw(e[0].1).field(1), true).unwrap());
                }
                dec(actual); dec(expected);
            }
            dec(cv); dec(actual_state); dec(expected_state);
            for a in lists { dec(a); }
            dec(u); dec(v); dec(max);
            for a in pool { dec(a); }
            dec(x); dec(y);
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
