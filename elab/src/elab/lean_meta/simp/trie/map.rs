//! The simp trie root's `PersistentHashMap.alterAux` specialization.
use super::*;

const ALTER: &str = "Lean.PersistentHashMap.alterAux._at_.Lean.Meta.DiscrTree.insertKeyValue._at_.Lean.Meta.SimpTheorems.addSimpTheorem.spec_0.spec_1";

/// Consume a one-field constructor, retaining its cell when exclusive.
unsafe fn take_one(o: O) -> (O, O) {
    unsafe {
        let a = ctor_get(o, 0);
        if is_exclusive(o) {
            ctor_set(o, 0, bx(0));
            (o, a)
        } else {
            inc(a);
            dec(o);
            (bx(0), a)
        }
    }
}

unsafe fn one(cell: O, kind: u8, a: O) -> O {
    unsafe {
        let o = if is_scalar(cell) { alloc_ctor(kind, 1, 0) } else { cell };
        ctor_set(o, 0, a);
        o
    }
}

unsafe fn collision(cell: O, keys: O, values: O) -> O {
    unsafe {
        let cell = if is_scalar(cell) { alloc_ctor(1, 2, 0) } else { cell };
        ctor_set(cell, 0, keys);
        ctor_set(cell, 1, values);
        cell
    }
}

unsafe fn append(a: O, value: O) -> O {
    unsafe {
        let a = lean_rt::prims::array::exclusive(a, 1);
        let n = array_size(a);
        *array_data(a).add(n) = value;
        set_array_size(a, n + 1);
        a
    }
}

fn key_eq(a: O, b: O) -> bool {
    a == b || (!key_lt(a, b) && !key_lt(b, a))
}

/// An owned entry for a unary node, as `PersistentHashMap.isUnaryNode` observes it.
unsafe fn unary(node: O) -> Option<O> {
    unsafe {
        if tag(node) == 1 {
            let (keys, values) = (ctor_get(node, 0), ctor_get(node, 1));
            if array_size(keys) != 1 { return None; }
            let (k, v) = (array_get(keys, 0), array_get(values, 0));
            inc(k);
            inc(v);
            return Some(join(bx(0), k, v));
        }
        let entries = ctor_get(node, 0);
        let mut found = None;
        for j in 0..array_size(entries) {
            let e = array_get(entries, j);
            if is_scalar(e) { continue; }
            if tag(e) == 1 || found.is_some() { return None; }
            found = Some(e);
        }
        found.inspect(|&e| inc(e))
    }
}

/// `insertAux` used when a collision grows: insert an already constructed child trie.
fn map_insert<C: Core>(rt: &mut Rt<H<C>>, node: O, h: usize, depth: usize, key: O, value: O) -> R<O> {
    unsafe {
        if tag(node) == 1 {
            let (cell, mut keys, mut values) = split(node);
            if let Some(j) = (0..array_size(keys)).find(|&j| key_eq(key, array_get(keys, j))) {
                keys = lean_rt::prims::array::exclusive(keys, 0);
                values = lean_rt::prims::array::exclusive(values, 0);
                dec(array_get(keys, j));
                dec(array_get(values, j));
                *array_data(keys).add(j) = key;
                *array_data(values).add(j) = value;
            } else {
                keys = append(keys, key);
                values = append(values, value);
            }
            let node = collision(cell, keys, values);
            if depth >= 7 || array_size(keys) < 4 { return Ok(node); }
            let hash_name = lean_rt::images::mk_name("Lean.Meta.DiscrTree.Key.hash");
            let hash = rt.find(hash_name).expect("discrimination key hash");
            dec(hash_name);
            let mut entries = one(bx(0), 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
            for j in 0..array_size(keys) {
                let (k, v) = (array_get(keys, j), array_get(values, j));
                let h = rt.call_borrowing(hash, &[k as u64])? as usize >> (5 * (depth - 1));
                inc(k);
                inc(v);
                entries = map_insert(rt, entries, h, depth, k, v)?;
            }
            dec(node);
            return Ok(entries);
        }
        let (cell, entries) = take_one(node);
        let entries = lean_rt::prims::array::exclusive(entries, 0);
        let j = h & 31;
        let entry = array_get(entries, j);
        *array_data(entries).add(j) = bx(2);
        let new = if is_scalar(entry) {
            join(bx(0), key, value)
        } else if tag(entry) == 1 {
            let (cell, child) = take_one(entry);
            one(cell, 1, map_insert(rt, child, h >> 5, depth + 1, key, value)?)
        } else {
            let (cell, k, v) = split(entry);
            if key_eq(key, k) {
                dec(k);
                dec(v);
                join(cell, key, value)
            } else {
                dec(cell);
                one(bx(0), 1, collision(bx(0), lean_rt::prims::array::mk_array(&[k, key]), lean_rt::prims::array::mk_array(&[v, value])))
            }
        };
        *array_data(entries).add(j) = new;
        Ok(one(cell, 0, entries))
    }
}

/// The simp callback always returns a trie. Collision hits move the key to the end;
/// missing keys use `insertAux`, including its depth-limited collision expansion.
fn alter<C: Core>(rt: &mut Rt<H<C>>, keys: O, value: O, node: O, h: usize, depth: usize, key: O) -> R<O> {
    unsafe {
        if tag(node) == 1 {
            let old_keys = ctor_get(node, 0);
            if let Some(j) = (0..array_size(old_keys)).find(|&j| key_eq(key, array_get(old_keys, j))) {
                let (cell, old_keys, values) = split(node);
                let old_keys = lean_rt::prims::array::exclusive(old_keys, 0);
                let values = lean_rt::prims::array::exclusive(values, 0);
                let n = array_size(old_keys);
                dec(array_get(old_keys, j));
                let child = array_get(values, j);
                std::ptr::copy(array_data(old_keys).add(j + 1), array_data(old_keys).add(j), n - j - 1);
                std::ptr::copy(array_data(values).add(j + 1), array_data(values).add(j), n - j - 1);
                inc(key);
                *array_data(old_keys).add(n - 1) = key;
                *array_data(values).add(n - 1) = bx(0);
                *array_data(values).add(n - 1) = insert(rt, keys, value, 1, child)?;
                return Ok(collision(cell, old_keys, values));
            }
            inc(key);
            return map_insert(rt, node, h, depth, key, create(keys, value, 1));
        }
        let (cell, entries) = take_one(node);
        let entries = lean_rt::prims::array::exclusive(entries, 0);
        let j = h & 31;
        let entry = array_get(entries, j);
        *array_data(entries).add(j) = bx(2);
        let new = if is_scalar(entry) {
            inc(key);
            join(bx(0), key, create(keys, value, 1))
        } else if tag(entry) == 1 {
            let (cell, child) = take_one(entry);
            let child = alter(rt, keys, value, child, h >> 5, depth + 1, key)?;
            if let Some(entry) = unary(child) {
                dec(child);
                dec(cell);
                entry
            } else {
                one(cell, 1, child)
            }
        } else {
            let (cell, old_key, child) = split(entry);
            inc(key);
            if key_eq(key, old_key) {
                dec(old_key);
                join(cell, key, insert(rt, keys, value, 1, child)?)
            } else {
                dec(cell);
                one(bx(0), 1, collision(bx(0), lean_rt::prims::array::mk_array(&[old_key, key]), lean_rt::prims::array::mk_array(&[child, create(keys, value, 1)])))
            }
        };
        *array_data(entries).add(j) = new;
        Ok(one(cell, 0, entries))
    }
}

fn alter_aux<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let r = alter(rt, a[0] as O, a[1] as O, a[2] as O, a[3] as usize, a[4] as usize, a[5] as O);
    dec(a[1] as O);
    dec(a[5] as O);
    r.map(|o| o as u64)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over(ALTER, alter_aux, Own::Decl);
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::images::mk_name;

    unsafe fn same(a: O, b: O) {
        unsafe {
            assert_eq!(tag(a), tag(b));
            if tag(a) == 1 {
                let (ak, bk, av, bv) = (ctor_get(a, 0), ctor_get(b, 0), ctor_get(a, 1), ctor_get(b, 1));
                assert_eq!(array_size(ak), array_size(bk));
                for j in 0..array_size(ak) {
                    assert_eq!(array_get(ak, j), array_get(bk, j));
                    super::super::tests::same(array_get(av, j), array_get(bv, j));
                }
            } else {
                let (a, b) = (ctor_get(a, 0), ctor_get(b, 0));
                assert_eq!(array_size(a), array_size(b));
                for j in 0..array_size(a) {
                    let (a, b) = (array_get(a, j), array_get(b, j));
                    if is_scalar(a) || is_scalar(b) { assert_eq!(a, b); continue; }
                    assert_eq!(tag(a), tag(b));
                    if tag(a) == 1 { same(ctor_get(a, 0), ctor_get(b, 0)); }
                    else {
                        assert_eq!(ctor_get(a, 0), ctor_get(b, 0));
                        super::super::tests::same(ctor_get(a, 1), ctor_get(b, 1));
                    }
                }
            }
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn simp_root_alter_equals_lean_with_collisions_and_shared_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.elab = &mut e;
            let rt = &mut layer.rt;
            let f = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == ALTER).unwrap() as u32;
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let hash = rt.find(mk_name("Lean.Meta.DiscrTree.Key.hash")).unwrap();
            unsafe {
                let mut keys = Vec::new();
                for j in 0..350 {
                    let key = alloc_ctor(4, 2, 0);
                    let name = mk_name(&format!("MapTest.n{j}"));
                    // Exact full-hash collisions exercise maxDepth, as well as ordinary root collisions.
                    if j < 30 { *(ctor_scalar(name, 2, 0) as *mut u64) = 42; }
                    ctor_set(key, 0, name);
                    ctor_set(key, 1, bx(0));
                    keys.push(lean_rt::prims::array::mk_array(&[key, bx(j % 2)]));
                }
                for j in 0..35 {
                    keys.push(lean_rt::prims::array::mk_array(&[super::super::tests::test_key(j), bx(0)]));
                }
                let mut a = one(bx(0), 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
                let mut b = one(bx(0), 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
                let mut versions = Vec::new();
                for j in 0..900 {
                    let ks = keys[j % keys.len()];
                    let k = array_get(ks, 0);
                    let h = rt.call_borrowing(hash, &[k as u64]).unwrap();
                    let proof = alloc_ctor(4, 2, 8);
                    ctor_set(proof, 0, mk_name(&format!("MapTest.p{}", j % 3)));
                    ctor_set(proof, 1, bx(0));
                    *(ctor_scalar(proof, 2, 0) as *mut u64) = 0;
                    let v = alloc_ctor(0, 5, 6);
                    for (i, x) in [bx(0), bx(0), proof, bx(j), bx(0)].into_iter().enumerate() { ctor_set(v, i, x); }
                    std::ptr::write_bytes(ctor_scalar(v, 5, 0), 0, 6);
                    inc(v);
                    inc(k);
                    a = rt.call(f, &[ks as u64, v as u64, a as u64, h, 1, k as u64]).unwrap() as O;
                    inc(k);
                    b = alter_aux(rt, &[ks as u64, v as u64, b as u64, h, 1, k as u64]).unwrap() as O;
                    same(a, b);
                    if j % 71 == 0 { inc(a); inc(b); versions.push((a, b)); }
                }
                for (a, b) in versions { same(a, b); dec(a); dec(b); }
                dec(a);
                dec(b);
                for ks in keys { dec(ks); }
            }
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
