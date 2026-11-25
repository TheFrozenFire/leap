//! Lean's alpha-sharing traversal, retaining its persistent set, pointer cache and admission checks.
use super::*;
use super::raw::*;
use lean_rt::interp::Own;
use lean_rt::typed::{arg, take};

struct AlphaKeys<'a, C: Core>(&'a mut Rt<H<C>>);

impl<C: Core> super::super::phm::Keys for AlphaKeys<'_, C> {
    type Error = lean_rt::interp::Trap;
    fn hash(&mut self, key: O) -> R<u64> {
        alpha_hash_of(self.0, unsafe { Ref::from_raw(key) })
    }
    fn equal(&mut self, key: O, other: O) -> R<bool> {
        super::queries::alpha_eq_of(self.0, term(unsafe { Ref::from_raw(key) }), term(unsafe { Ref::from_raw(other) }))
    }
}

/// `PersistentHashMap.insert` into an alpha-equivalence set (all consumed).
fn alpha_insert<C: Core>(rt: &mut Rt<H<C>>, set: Obj, key: Obj, value: Obj) -> R<Obj> {
    use super::super::phm::Keys;
    let mut keys = AlphaKeys(rt);
    let hash = keys.hash(key.borrow().raw())?;
    let inserted = unsafe { super::super::phm::phm_insert(&mut keys, set.into_raw(), hash, 1, key.into_raw(), value.into_raw()) };
    inserted.map(|o| unsafe { Obj::from_raw(o) })
}

fn set_insert<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (set, key, value) = unsafe { (take(a, 0), take(a, 1), take(a, 2)) };
    alpha_insert(rt, set, key, value).map(|o| o.into_raw() as u64)
}

// ExprPtr's hash and Raw₀'s bucket scrambling, without materializing a key wrapper.
fn pointer_bucket(key: Ref, len: usize) -> usize {
    let hash = (key.addr() >> 3) as u64;
    let fold = hash ^ (hash >> 32);
    ((fold ^ (fold >> 16)) as usize) & (len - 1)
}

/// The value `map` (a `Raw₀` keyed by `ExprPtr`) has for `key`, borrowed from the map.
pub(super) fn pointer_find<'a>(map: Ref<'a>, key: Ref) -> Option<Ref<'a>> {
    let buckets = map.field(1);
    let mut bucket = buckets.array_get(pointer_bucket(key, buckets.array_size()));
    while !bucket.is_scalar() {
        if bucket.field(0).same(key) { return Some(bucket.field(1)); }
        bucket = bucket.field(2);
    }
    None
}

/// Raw₀.insert for ExprPtr keys, consuming its map, key and value.
pub(super) fn pointer_insert(map: Obj, key: Obj, value: Obj) -> Obj {
    let found = pointer_find(map.borrow(), key.borrow()).is_some();
    let mut map = map.unshared();
    let mut buckets = lean_rt::prims::array::unshared(map.take(1));
    let n = buckets.borrow().array_size();
    let i = pointer_bucket(key.borrow(), n);
    let mut bucket = buckets.array_take(i);
    if found {
        // Keep the prefix and its order, reusing each exclusive list cell.
        let mut prefix = Vec::new();
        loop {
            bucket = bucket.unshared();
            if bucket.borrow().field(0).same(key.borrow()) { break; }
            let next = bucket.take(2);
            prefix.push(bucket);
            bucket = next;
        }
        bucket.set(0, key);
        bucket.set(1, value);
        for mut node in prefix.into_iter().rev() { node.set(2, bucket); bucket = node; }
        buckets.array_set(i, bucket);
    } else {
        buckets.array_set(i, Obj::ctor(1, [key, value, bucket], 0));
        let size = map.borrow().field(0).unbox() + 1;
        map.set(0, Obj::scalar(size));
        if size * 4 / 3 > n {
            let mut expanded = Obj::array((0..n * 2).map(|_| Obj::scalar(0)));
            // Raw₀.expand folds buckets in array order and lists head to tail.
            for j in 0..n {
                let mut bucket = buckets.array_take(j);
                while !bucket.borrow().is_scalar() {
                    let mut node = bucket.unshared();
                    let next = node.take(2);
                    let k = pointer_bucket(node.borrow().field(0), n * 2);
                    node.set(2, expanded.array_take(k));
                    expanded.array_set(k, node);
                    bucket = next;
                }
            }
            buckets = expanded;
        }
    }
    map.set(1, buckets);
    map
}

fn map_insert<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (map, key, value) = unsafe { (take(a, 0), take(a, 1), take(a, 2)) };
    Ok(pointer_insert(map, key, value).into_raw() as u64)
}

fn map_get<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (map, key) = unsafe { (arg(a, 0), arg(a, 1)) };
    Ok(match pointer_find(map, key) {
        None => Obj::scalar(0),
        Some(value) => Obj::ctor(1, [value.to_owned()], 0),
    }.into_raw() as u64)
}

/// The key of `set` alpha-equivalent to `e`, unless it is the dummy constant (borrowed from the set).
fn shared_key<'s, C: Core>(rt: &mut Rt<H<C>>, set: Ref<'s>, hash: u64, e: Ref) -> R<Option<Ref<'s>>> {
    let Some((key, _)) = super::queries::alpha_find(rt, unsafe { set.cast() }, hash, term(e))? else { return Ok(None); };
    let key = key.erase();
    if tag_of(rt, key)? != CONST { return Ok(Some(key)); }
    let dummy = owned(rt.call_borrowing(rt.host.fns.alpha_dummy, &[]))?;
    Ok((!key.same(dummy.borrow())).then_some(key))
}

/// `AlphaShareCommon.save`: `r`, the result for `e`, made canonical in `state` (all consumed).
fn save_in<C: Core>(rt: &mut Rt<H<C>>, e: Obj, r: Obj, state: Obj) -> R<Obj> {
    let hash = alpha_hash_of(rt, r.borrow())?;
    let prev = shared_key(rt, state.borrow().field(1), hash, r.borrow())?;
    let fresh = prev.is_none();
    let canonical = match prev { Some(p) => p.to_owned(), None => r.clone() };
    let mut state = state.unshared();
    let (mut map, mut set) = (state.take(0), state.take(1));
    if fresh {
        set = alpha_insert(rt, set, canonical.clone(), Obj::scalar(0))?;
    }
    map = pointer_insert(map, e, canonical.clone());
    if fresh {
        map = pointer_insert(map, canonical.clone(), canonical.clone());
    }
    state.set(0, map);
    state.set(1, set);
    drop(r);
    Ok(result(canonical, state))
}

fn save<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (e, r, state) = unsafe { (take(a, 0), take(a, 1), take(a, 2)) };
    save_in(rt, e, r, state).map(|o| o.into_raw() as u64)
}

/// `AlphaShareCommon.saveInc`: `e` made canonical in the alpha-equivalence set `state` (both consumed).
fn save_incremental_in<C: Core>(rt: &mut Rt<H<C>>, e: Obj, state: Obj) -> R<Obj> {
    let hash = alpha_hash_of(rt, e.borrow())?;
    let prev = shared_key(rt, state.borrow(), hash, e.borrow())?.map(Ref::to_owned);
    if let Some(prev) = prev {
        drop(e);
        return Ok(result(prev, state));
    }
    let state = alpha_insert(rt, state, e.clone(), Obj::scalar(0))?;
    Ok(result(e, state))
}

fn save_incremental<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (e, state) = unsafe { (take(a, 0), take(a, 1)) };
    save_incremental_in(rt, e, state).map(|o| o.into_raw() as u64)
}

fn save_incremental_full<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (e, state) = unsafe { (take(a, 0), take(a, 2)) };
    save_incremental_in(rt, e, state).map(|o| o.into_raw() as u64)
}

fn child_hash<C: Core>(rt: &mut Rt<H<C>>, e: Ref) -> R<u64> {
    Ok(if matches!(tag_of(rt, e)?, BVAR | FVAR | MVAR | SORT | CONST | 9) {
        expr_data(rt, term(e))? as u32 as u64
    } else { (e.addr() >> 3) as u64 })
}

/// `AlphaShareCommon.alphaHash`.
fn alpha_hash_of<C: Core>(rt: &mut Rt<H<C>>, e: Ref) -> R<u64> {
    let child = |rt: &mut Rt<H<C>>, i| { let e = field(rt, e, i)?; child_hash(rt, e) };
    use lean_rt::name::mix_hash;
    Ok(match tag_of(rt, e)? {
        APP => mix_hash(child(rt, 0)?, child(rt, 1)?),
        LAM | FORALL => mix_hash(child(rt, 1)?, child(rt, 2)?),
        LET => mix_hash(if binder_byte(rt, e, 4)? != 0 { 17 } else { 19 }, mix_hash(child(rt, 2)?, child(rt, 3)?)),
        MDATA => mix_hash(13, child(rt, 1)?),
        PROJ => return rt.call_ir(rt.host.fns.alpha_hash, &[e.raw() as u64]),
        _ => expr_data(rt, term(e))? as u32 as u64,
    })
}

fn alpha_hash<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    alpha_hash_of(rt, unsafe { arg(a, 0) })
}

struct Functions {
    go: u32,
}

fn result(value: Obj, state: Obj) -> Obj {
    Obj::ctor(0, [value, state], 0)
}

impl Functions {
    /// Consumes the input expression and state, as `AlphaShareCommon.go` does.
    fn visit<C: Core, const CACHED: bool>(&self, rt: &mut Rt<H<C>>, e: Obj, ctx: Ref, state: Obj) -> R<Obj> {
        let t = tag_of(rt, e.borrow())?;
        if CACHED && matches!(t, APP | LAM | FORALL | LET | MDATA | PROJ)
            && let Some(r) = pointer_find(state.borrow().field(0), e.borrow()).map(Ref::to_owned)
        {
            drop(e);
            return Ok(result(r, state));
        }
        let set = if CACHED { state.borrow().field(1) } else { state.borrow() };
        let hash = alpha_hash_of(rt, e.borrow())?;
        let known = if !CACHED || matches!(t, APP | LAM | FORALL | LET | MDATA | PROJ) {
            shared_key(rt, set, hash, e.borrow())?
        } else { super::queries::alpha_find(rt, unsafe { set.cast() }, hash, term(e.borrow()))?.map(|(key, _)| key.erase()) };
        if let Some(r) = known.map(Ref::to_owned) {
            drop(e);
            return Ok(result(r, state));
        }
        if t <= SORT || t == 9 {
            let state = if CACHED {
                let mut state = state.unshared();
                let set = state.take(1);
                let set = alpha_insert(rt, set, e.clone(), Obj::scalar(0))?;
                state.set(1, set);
                state
            } else {
                alpha_insert(rt, state, e.clone(), Obj::scalar(0))?
            };
            return Ok(result(e, state));
        }
        // Constants and projections retain Lean's admission checks.
        if !matches!(t, APP | LAM | FORALL | LET | MDATA) {
            return owned(rt.call_ir(self.go, &[e.into_raw() as u64, ctx.raw() as u64, state.into_raw() as u64]));
        }
        let (n, first) = match t {
            APP => (2, 0),
            LET => (4, 1),
            MDATA => (2, 1),
            PROJ => (3, 2),
            _ => (3, 1),
        };
        let mut state = state;
        let mut fields: smallvec::SmallVec<[Obj; 4]> = smallvec::SmallVec::new();
        let mut changed = false;
        for i in 0..n {
            let old = field(rt, e.borrow(), i)?;
            let new = if i < first { old.to_owned() } else {
                let out = self.visit::<C, CACHED>(rt, old.to_owned(), ctx, state)?;
                if out.borrow().tag() != 0 {
                    return Ok(out);
                }
                let (r, next) = (out.borrow().field(0).to_owned(), out.borrow().field(1).to_owned());
                drop(out);
                state = next;
                r
            };
            changed |= !new.borrow().same(old);
            fields.push(new);
        }
        let r = if changed {
            let binder = if matches!(t, LAM | FORALL | LET) { vec![binder_byte(rt, e.borrow(), n)?] } else { vec![] };
            build(rt, t, fields, &binder)?
        } else {
            drop(fields);
            e.clone()
        };
        if CACHED { save_in(rt, e, r, state) }
        else { drop(e); save_incremental_in(rt, r, state) }
    }
}

fn share_with_cache<C: Core, const CACHED: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let fs = Functions {
        go: rt.current(),
    };
    let (e, ctx, state) = unsafe { (take(a, 0), arg(a, 1), take(a, 2)) };
    fs.visit::<C, CACHED>(rt, e, ctx, state).map(|o| o.into_raw() as u64)
}

fn share<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { share_with_cache::<C, true>(rt, a) }
fn share_incremental<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { share_with_cache::<C, false>(rt, a) }

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.alphaHash", alpha_hash, Own::Borrow);
    rt.over("Std.DHashMap.Internal.Raw₀.Const.get?._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go.spec_1._redArg", map_get, Own::Borrow);
    rt.over("Std.DHashMap.Internal.Raw₀.insert._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_1._redArg", map_insert, Own::Decl);
    rt.over("_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save._redArg", save, Own::Decl);
    rt.over("_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go", share, Own::Decl);
    rt.over("_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.shareCommonAlphaInc.go", share_incremental, Own::Decl);
    rt.over("_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.saveInc._redArg", save_incremental, Own::Decl);
    rt.over("_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.saveInc", save_incremental_full, Own::Decl);
    rt.over("Lean.PersistentHashMap.insert._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_2._redArg", set_insert, Own::Decl);
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::{images::mk_name, interp::Kind};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn alpha_sharing_preserves_lean_state_and_partial_failures() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go").unwrap() as u32;
            let node = |fields: &[O]| unsafe {
                let out = alloc_ctor(0, fields.len(), 0);
                for (i, &field) in fields.iter().enumerate() { ctor_set(out, i, field); }
                out
            };
            let make_state = || {
                let map = node(&[bx(0), lean_rt::prims::array::mk_array(&[bx(0); 16])]);
                let set = node(&[lean_rt::prims::array::mk_array(&[bx(2); 32])]);
                node(&[map, set])
            };
            let mut states = [make_state(), make_state()];
            let ctx = unsafe { alloc_ctor(0, 1, 2) };
            unsafe { ctor_set(ctx, 0, bx(0)); *ctor_scalar(ctx, 1, 0) = 0; *ctor_scalar(ctx, 1, 1) = 0; }
            let name = mk_name("x");
            let mut pool = Vec::new();
            for args in [[bx(0) as u64], [bx(1) as u64]] {
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[BVAR], &args).unwrap() as O);
            }
            let sort = rt.call_borrowing(rt.host.hs.expr_ctor[SORT], &[bx(0) as u64]).unwrap() as O;
            pool.push(sort);
            pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[CONST], &[name as u64, bx(0) as u64]).unwrap() as O);
            // Different metadata on the same body gives distinct keys with identical alpha hashes,
            // exercising collision expansion all the way to maxDepth.
            for i in 0..8 {
                let data = unsafe { alloc_ctor(3, 1, 0) };
                unsafe { ctor_set(data, 0, bx(i)); }
                inc(name);
                let pair = node(&[name, data]);
                let metadata = unsafe { alloc_ctor(1, 2, 0) };
                unsafe { ctor_set(metadata, 0, pair); ctor_set(metadata, 1, bx(0)); }
                pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[MDATA], &[metadata as u64, sort as u64]).unwrap() as O);
                dec(metadata);
            }
            for _ in 0..2 {
                let old = pool.clone();
                for &e in &old {
                    for &t in &[APP, LAM, FORALL, LET, MDATA, PROJ] {
                        let args = match t {
                            APP => vec![e as u64, e as u64],
                            LAM | FORALL => vec![name as u64, sort as u64, e as u64, 0],
                            LET => vec![name as u64, sort as u64, sort as u64, e as u64, 0],
                            MDATA => vec![bx(0) as u64, e as u64],
                            _ => vec![name as u64, bx(0) as u64, e as u64],
                        };
                        pool.push(rt.call_borrowing(rt.host.hs.expr_ctor[t], &args).unwrap() as O);
                    }
                }
            }
            unsafe fn same_nodes(a: O, b: O) {
                unsafe {
                    assert_eq!(tag(a), tag(b));
                    if tag(a) == 0 {
                        let (a, b) = (ctor_get(a, 0), ctor_get(b, 0));
                        assert_eq!(array_size(a), array_size(b));
                        for i in 0..array_size(a) {
                            let (a, b) = (array_get(a, i), array_get(b, i));
                            assert_eq!(is_scalar(a), is_scalar(b));
                            if is_scalar(a) { assert_eq!(a, b); }
                            else if tag(a) == 1 { assert_eq!(tag(a), tag(b)); same_nodes(ctor_get(a, 0), ctor_get(b, 0)); }
                            else { assert_eq!(tag(a), tag(b)); assert_eq!(ctor_get(a, 0), ctor_get(b, 0)); assert_eq!(ctor_get(a, 1), ctor_get(b, 1)); }
                        }
                    } else {
                        for j in 0..2 {
                            let (a, b) = (ctor_get(a, j), ctor_get(b, j));
                            assert_eq!(array_size(a), array_size(b));
                            for i in 0..array_size(a) { assert_eq!(array_get(a, i), array_get(b, i)); }
                        }
                    }
                }
            }
            unsafe fn same_pointer_maps(a: O, b: O) {
                unsafe {
                    assert_eq!(ctor_get(a, 0), ctor_get(b, 0));
                    let (a, b) = (ctor_get(a, 1), ctor_get(b, 1));
                    assert_eq!(array_size(a), array_size(b));
                    for i in 0..array_size(a) {
                        let (mut a, mut b) = (array_get(a, i), array_get(b, i));
                        while !is_scalar(a) && !is_scalar(b) {
                            assert_eq!(tag(a), tag(b));
                            assert_eq!(ctor_get(a, 0), ctor_get(b, 0));
                            assert_eq!(ctor_get(a, 1), ctor_get(b, 1));
                            a = ctor_get(a, 2); b = ctor_get(b, 2);
                        }
                        assert_eq!(a, b);
                    }
                }
            }
            let insert_pointer = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == "Std.DHashMap.Internal.Raw₀.insert._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_1._redArg").unwrap() as u32;
            let empty_map = || node(&[bx(0), lean_rt::prims::array::mk_array(&[bx(0); 16])]);
            let mut pointer_maps = [empty_map(), empty_map()];
            let mut pointer_versions = Vec::new();
            for (i, &key) in pool.iter().chain(pool.iter().rev()).enumerate() {
                inc(pointer_maps[0]); inc(pointer_maps[1]); inc(key); inc(key);
                let expected = rt.call_ir(insert_pointer, &[pointer_maps[0] as u64, key as u64, bx(i) as u64]).unwrap() as O;
                let actual = unsafe { pointer_insert(Obj::from_raw(pointer_maps[1]), Obj::from_raw(key), Obj::scalar(i)).into_raw() };
                unsafe {
                    same_pointer_maps(expected, actual);
                    assert_eq!(pointer_find(Ref::from_raw(actual), Ref::from_raw(key)).map(Ref::raw), Some(bx(i)));
                }
                for map in pointer_maps { dec(map); }
                pointer_maps = [expected, actual];
                if i % 17 == 0 { inc(expected); inc(actual); pointer_versions.push(pointer_maps); }
            }
            for version in pointer_versions { unsafe { same_pointer_maps(version[0], version[1]); } for map in version { dec(map); } }
            for map in pointer_maps { dec(map); }
            let insert = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == "Lean.PersistentHashMap.insert._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_2._redArg").unwrap() as u32;
            let mut maps = [node(&[lean_rt::prims::array::mk_array(&[bx(2); 32])]), node(&[lean_rt::prims::array::mk_array(&[bx(2); 32])])];
            let mut versions = Vec::new();
            for (i, &key) in pool.iter().chain(pool.iter().rev()).enumerate() {
                inc(maps[0]); inc(maps[1]); inc(key); inc(key);
                let expected = rt.call_ir(insert, &[maps[0] as u64, key as u64, bx(i) as u64]).unwrap() as O;
                let actual = set_insert(rt, &[maps[1] as u64, key as u64, bx(i) as u64]).unwrap() as O;
                unsafe { same_nodes(expected, actual); }
                for map in maps { dec(map); }
                maps = [expected, actual];
                if i % 17 == 0 { inc(expected); inc(actual); versions.push(maps); }
            }
            for version in versions { unsafe { same_nodes(version[0], version[1]); } for map in version { dec(map); } }
            for map in maps { dec(map); }
            for reject_proj in [false, true] {
                if reject_proj {
                    for state in &mut states { dec(*state); *state = make_state(); }
                }
                unsafe { *ctor_scalar(ctx, 1, 1) = reject_proj as u8; }
                for &e in pool.iter().chain(pool.iter().rev()) {
                    let args = [e as u64];
                    let expected_hash = rt.call_ir(rt.host.fns.alpha_hash, &args).unwrap();
                    let actual_hash = rt.call_borrowing(rt.host.fns.alpha_hash, &args).unwrap();
                    assert_eq!(actual_hash, expected_hash);
                    rt.fns[f as usize].kind = Kind::Ir;
                    rt.fns[f as usize].host = false;
                    let expected = rt.call_borrowing(f, &[e as u64, ctx as u64, states[0] as u64]).unwrap() as O;
                    rt.fns[f as usize].kind = Kind::Prim(share, Own::Decl);
                    rt.fns[f as usize].host = true;
                    let actual = rt.call_borrowing(f, &[e as u64, ctx as u64, states[1] as u64]).unwrap() as O;
                    unsafe {
                        assert_eq!(tag(actual), tag(expected));
                        if tag(actual) == 0 {
                            assert!(eq(rt, term(Ref::from_raw(actual).field(0)), term(Ref::from_raw(expected).field(0)), true).unwrap());
                        }
                        for (i, out) in [expected, actual].into_iter().enumerate() {
                            let state = ctor_get(out, 1);
                            inc(state); dec(states[i]); states[i] = state;
                        }
                        let (mut a, mut b) = (Vec::new(), Vec::new());
                        super::super::super::phm::phm_all(ctor_get(states[0], 1), &mut a);
                        super::super::super::phm::phm_all(ctor_get(states[1], 1), &mut b);
                        assert_eq!(a.len(), b.len());
                        for &(e, _) in &a {
                            assert!(b.iter().any(|&(r, _)| eq(rt, term(Ref::from_raw(e)), term(Ref::from_raw(r)), true).unwrap()));
                        }
                    }
                    dec(actual); dec(expected);
                }
            }
            let incremental = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.shareCommonAlphaInc.go").unwrap() as u32;
            for reject_proj in [false, true] {
                let mut states = [node(&[lean_rt::prims::array::mk_array(&[bx(2); 32])]), node(&[lean_rt::prims::array::mk_array(&[bx(2); 32])])];
                unsafe { *ctor_scalar(ctx, 1, 1) = reject_proj as u8; }
                for &e in pool.iter().chain(pool.iter().rev()) {
                    rt.fns[incremental as usize].kind = Kind::Ir;
                    rt.fns[incremental as usize].host = false;
                    let expected = rt.call_borrowing(incremental, &[e as u64, ctx as u64, states[0] as u64]).unwrap() as O;
                    rt.fns[incremental as usize].kind = Kind::Prim(share_incremental, Own::Decl);
                    rt.fns[incremental as usize].host = true;
                    let actual = rt.call_borrowing(incremental, &[e as u64, ctx as u64, states[1] as u64]).unwrap() as O;
                    unsafe {
                        assert_eq!(tag(actual), tag(expected));
                        if tag(actual) == 0 { assert!(eq(rt, term(Ref::from_raw(actual).field(0)), term(Ref::from_raw(expected).field(0)), true).unwrap()); }
                        for (i, out) in [expected, actual].into_iter().enumerate() {
                            let state = ctor_get(out, 1);
                            inc(state); dec(states[i]); states[i] = state;
                        }
                        let (mut a, mut b) = (Vec::new(), Vec::new());
                        super::super::super::phm::phm_all(states[0], &mut a);
                        super::super::super::phm::phm_all(states[1], &mut b);
                        assert_eq!(a.len(), b.len());
                        for &(e, _) in &a { assert!(b.iter().any(|&(r, _)| eq(rt, term(Ref::from_raw(e)), term(Ref::from_raw(r)), true).unwrap())); }
                    }
                    dec(actual); dec(expected);
                }
                for state in states { dec(state); }
            }
            for e in pool { dec(e); }
            for s in states { dec(s); }
            dec(ctx); dec(name);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
