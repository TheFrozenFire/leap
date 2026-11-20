//! Lean's alpha-sharing traversal, retaining its persistent set, pointer cache and admission checks.
use super::*;
use lean_rt::interp::Own;

struct AlphaKeys<'a, C: Core>(&'a mut Rt<H<C>>);

impl<C: Core> super::super::phm::Keys for AlphaKeys<'_, C> {
    type Error = lean_rt::interp::Trap;
    fn hash(&mut self, key: O) -> R<u64> {
        alpha_hash(self.0, &[key as u64])
    }
    fn equal(&mut self, key: O, other: O) -> R<bool> {
        super::queries::alpha_eq(self.0, &[key as u64, other as u64]).map(|v| v != 0)
    }
}

fn set_insert<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    use super::super::phm::Keys;
    let mut keys = AlphaKeys(rt);
    let hash = keys.hash(a[1] as O)?;
    unsafe { super::super::phm::phm_insert(&mut keys, a[0] as O, hash, 1, a[1] as O, a[2] as O).map(|o| o as u64) }
}

// ExprPtr's hash and Raw₀'s bucket scrambling, without materializing a key wrapper.
fn pointer_bucket(key: O, len: usize) -> usize {
    let hash = (key as usize >> 3) as u64;
    let fold = hash ^ (hash >> 32);
    ((fold ^ (fold >> 16)) as usize) & (len - 1)
}

unsafe fn unique(node: O) -> O {
    unsafe {
        if is_exclusive(node) { node } else {
            let copy = copy_ctor(node);
            dec(node);
            copy
        }
    }
}

pub(super) unsafe fn pointer_find(map: O, key: O) -> Option<O> {
    unsafe {
        let buckets = ctor_get(map, 1);
        let mut bucket = array_get(buckets, pointer_bucket(key, array_size(buckets)));
        while !is_scalar(bucket) {
            if ctor_get(bucket, 0) == key { return Some(ctor_get(bucket, 1)); }
            bucket = ctor_get(bucket, 2);
        }
        None
    }
}

/// Raw₀.insert for ExprPtr keys, consuming its map, key and value.
pub(super) unsafe fn pointer_insert(map: O, key: O, value: O) -> O {
    unsafe {
        let found = pointer_find(map, key).is_some();
        let map = unique(map);
        let buckets = lean_rt::prims::array::exclusive(ctor_get(map, 1), 0);
        ctor_set(map, 1, buckets);
        let n = array_size(buckets);
        let i = pointer_bucket(key, n);
        let mut bucket = array_get(buckets, i);
        *array_data(buckets).add(i) = bx(0);
        if found {
            // Keep the prefix and its order, reusing each exclusive list cell.
            let mut prefix = Vec::new();
            loop {
                bucket = unique(bucket);
                if ctor_get(bucket, 0) == key { break; }
                let next = ctor_get(bucket, 2);
                ctor_set(bucket, 2, bx(0));
                prefix.push(bucket);
                bucket = next;
            }
            dec(ctor_get(bucket, 0)); dec(ctor_get(bucket, 1));
            ctor_set(bucket, 0, key); ctor_set(bucket, 1, value);
            for node in prefix.into_iter().rev() { ctor_set(node, 2, bucket); bucket = node; }
            *array_data(buckets).add(i) = bucket;
        } else {
            let cons = alloc_ctor(1, 3, 0);
            ctor_set(cons, 0, key); ctor_set(cons, 1, value); ctor_set(cons, 2, bucket);
            *array_data(buckets).add(i) = cons;
            let size = unbx(ctor_get(map, 0)) + 1;
            ctor_set(map, 0, bx(size));
            if size * 4 / 3 > n {
                let expanded = lean_rt::prims::array::mk_array(&vec![bx(0); n * 2]);
                // Raw₀.expand folds buckets in array order and lists head to tail.
                for j in 0..n {
                    let mut bucket = array_get(buckets, j);
                    *array_data(buckets).add(j) = bx(0);
                    while !is_scalar(bucket) {
                        bucket = unique(bucket);
                        let next = ctor_get(bucket, 2);
                        let k = pointer_bucket(ctor_get(bucket, 0), n * 2);
                        ctor_set(bucket, 2, array_get(expanded, k));
                        *array_data(expanded).add(k) = bucket;
                        bucket = next;
                    }
                }
                dec(buckets);
                ctor_set(map, 1, expanded);
            }
        }
        map
    }
}

fn map_insert<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    Ok(unsafe { pointer_insert(a[0] as O, a[1] as O, a[2] as O) } as u64)
}

fn map_get<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    Ok(unsafe {
        match pointer_find(a[0] as O, a[1] as O) {
            None => bx(0),
            Some(value) => {
                inc(value);
                let some = alloc_ctor(1, 1, 0);
                ctor_set(some, 0, value);
                some
            }
        }
    } as u64)
}

fn shared_key<C: Core>(rt: &mut Rt<H<C>>, set: O, hash: u64, e: O) -> R<Option<O>> {
    let Some((key, _)) = super::queries::alpha_find(rt, set, hash, e)? else { return Ok(None); };
    if tag_of(rt, key)? != CONST { return Ok(Some(key)); }
    let dummy = rt.call_borrowing(rt.host.fns.alpha_dummy, &[])? as O;
    let found = key != dummy;
    dec(dummy);
    Ok(found.then_some(key))
}

fn save<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (e, r, state) = (a[0] as O, a[1] as O, a[2] as O);
    let hash = alpha_hash(rt, &[r as u64])?;
    let prev = shared_key(rt, unsafe { ctor_get(state, 1) }, hash, r)?;
    let canonical = prev.unwrap_or(r);
    inc(canonical);
    unsafe {
        let state = unique(state);
        let mut map = ctor_get(state, 0);
        let mut set = ctor_get(state, 1);
        if prev.is_none() {
            inc(canonical);
            set = set_insert(rt, &[set as u64, canonical as u64, bx(0) as u64])? as O;
        }
        inc(canonical);
        map = pointer_insert(map, e, canonical);
        if prev.is_none() {
            inc(canonical); inc(canonical);
            map = pointer_insert(map, canonical, canonical);
        }
        ctor_set(state, 0, map); ctor_set(state, 1, set);
        dec(r);
        Ok(result(canonical, state) as u64)
    }
}

fn save_incremental<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (e, mut state) = (a[0] as O, a[1] as O);
    let hash = alpha_hash(rt, &[e as u64])?;
    if let Some(prev) = shared_key(rt, state, hash, e)? {
        inc(prev); dec(e);
        return Ok(result(prev, state) as u64);
    }
    inc(e);
    state = set_insert(rt, &[state as u64, e as u64, bx(0) as u64])? as O;
    Ok(result(e, state) as u64)
}

fn save_incremental_full<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    save_incremental(rt, &[a[0], a[2]])
}

fn child_hash<C: Core>(rt: &mut Rt<H<C>>, e: O) -> R<u64> {
    Ok(if matches!(tag_of(rt, e)?, BVAR | FVAR | MVAR | SORT | CONST | 9) {
        expr_data(rt, unsafe { Ref::from_raw(e) })? as u32 as u64
    } else { (e as usize >> 3) as u64 })
}

fn alpha_hash<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let e = a[0] as O;
    let child = |rt: &mut Rt<H<C>>, i| { let e = field(rt, e, i)?; child_hash(rt, e) };
    use lean_rt::name::mix_hash;
    Ok(match tag_of(rt, e)? {
        APP => mix_hash(child(rt, 0)?, child(rt, 1)?),
        LAM | FORALL => mix_hash(child(rt, 1)?, child(rt, 2)?),
        LET => mix_hash(if binder_byte(rt, e, 4)? != 0 { 17 } else { 19 }, mix_hash(child(rt, 2)?, child(rt, 3)?)),
        MDATA => mix_hash(13, child(rt, 1)?),
        PROJ => return rt.call_ir(rt.host.fns.alpha_hash, a),
        _ => expr_data(rt, unsafe { Ref::from_raw(e) })? as u32 as u64,
    })
}

struct Functions {
    go: u32,
}

fn result(value: O, state: O) -> O {
    unsafe {
        let out = alloc_ctor(0, 2, 0);
        ctor_set(out, 0, value);
        ctor_set(out, 1, state);
        out
    }
}

impl Functions {
    /// Consumes the input expression and state, as `AlphaShareCommon.go` does.
    fn visit<C: Core, const CACHED: bool>(&self, rt: &mut Rt<H<C>>, e: O, ctx: O, mut state: O) -> R<O> {
        let t = tag_of(rt, e)?;
        if CACHED && matches!(t, APP | LAM | FORALL | LET | MDATA | PROJ) {
            let map = unsafe { ctor_get(state, 0) };
            if let Some(r) = unsafe { pointer_find(map, e) } {
                inc(r);
                dec(e);
                return Ok(result(r, state));
            }
        }
        let set = if CACHED { unsafe { ctor_get(state, 1) } } else { state };
        let hash = alpha_hash(rt, &[e as u64])?;
        if let Some(r) = if !CACHED || matches!(t, APP | LAM | FORALL | LET | MDATA | PROJ) {
            shared_key(rt, set, hash, e)?
        } else { super::queries::alpha_find(rt, set, hash, e)?.map(|(key, _)| key) } {
            inc(r);
            dec(e);
            return Ok(result(r, state));
        }
        if t <= SORT || t == 9 {
            inc(e);
            if CACHED {
                state = unsafe { unique(state) };
                let set = set_insert(rt, &[set as u64, e as u64, bx(0) as u64])? as O;
                unsafe { ctor_set(state, 1, set); }
            } else {
                state = set_insert(rt, &[state as u64, e as u64, bx(0) as u64])? as O;
            }
            return Ok(result(e, state));
        }
        // Constants and projections retain Lean's admission checks.
        if !matches!(t, APP | LAM | FORALL | LET | MDATA) {
            return rt.call_ir(self.go, &[e as u64, ctx as u64, state as u64]).map(|o| o as O);
        }
        let (n, first) = match t {
            APP => (2, 0),
            LET => (4, 1),
            MDATA => (2, 1),
            PROJ => (3, 2),
            _ => (3, 1),
        };
        let mut args = [0u64; 5];
        let mut changed = false;
        for i in 0..n {
            let old = field(rt, e, i)?;
            let new = if i < first { inc(old); old } else {
                inc(old);
                let out = self.visit::<C, CACHED>(rt, old, ctx, state)?;
                if unsafe { tag(out) } != 0 {
                    for &a in &args[..i] { dec(a as O); }
                    dec(e);
                    return Ok(out);
                }
                unsafe {
                    let r = ctor_get(out, 0);
                    state = ctor_get(out, 1);
                    inc(r);
                    inc(state);
                    dec(out);
                    r
                }
            };
            changed |= old != new;
            args[i] = new as u64;
        }
        let r = if changed {
            let nargs = if matches!(t, LAM | FORALL | LET) {
                args[n] = binder_byte(rt, e, n)?;
                n + 1
            } else { n };
            build(rt, t, &args[..nargs])?
        } else {
            for &a in &args[..n] { dec(a as O); }
            inc(e);
            e
        };
        if CACHED { save(rt, &[e as u64, r as u64, state as u64]).map(|o| o as O) }
        else { dec(e); save_incremental(rt, &[r as u64, state as u64]).map(|o| o as O) }
    }
}

fn share_with_cache<C: Core, const CACHED: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let fs = Functions {
        go: rt.current(),
    };
    fs.visit::<C, CACHED>(rt, a[0] as O, a[1] as O, a[2] as O).map(|o| o as u64)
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
            layer.rt.host.elab = &mut elab;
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
                let actual = unsafe { pointer_insert(pointer_maps[1], key, bx(i)) };
                unsafe {
                    same_pointer_maps(expected, actual);
                    assert_eq!(pointer_find(actual, key), Some(bx(i)));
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
                            assert!(eq(rt, ctor_get(actual, 0), ctor_get(expected, 0), true).unwrap());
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
                            assert!(b.iter().any(|&(r, _)| eq(rt, e, r, true).unwrap()));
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
                        if tag(actual) == 0 { assert!(eq(rt, ctor_get(actual, 0), ctor_get(expected, 0), true).unwrap()); }
                        for (i, out) in [expected, actual].into_iter().enumerate() {
                            let state = ctor_get(out, 1);
                            inc(state); dec(states[i]); states[i] = state;
                        }
                        let (mut a, mut b) = (Vec::new(), Vec::new());
                        super::super::super::phm::phm_all(states[0], &mut a);
                        super::super::super::phm::phm_all(states[1], &mut b);
                        assert_eq!(a.len(), b.len());
                        for &(e, _) in &a { assert!(b.iter().any(|&(r, _)| eq(rt, e, r, true).unwrap())); }
                    }
                    dec(actual); dec(expected);
                }
                for state in states { dec(state); }
            }
            for e in pool { dec(e); }
            for s in states { dec(s); }
            dec(ctx); dec(name);
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
