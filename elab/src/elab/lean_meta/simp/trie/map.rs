//! The simp trie root's `PersistentHashMap.alterAux` specialization.
use super::*;

const INSTANCE_ALTER: &str = "Lean.PersistentHashMap.alterAux._at_.Lean.Meta.DiscrTree.insertKeyValue._at_.Lean.Meta.addInstanceEntry.spec_0.spec_1";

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

trait MapKey {
    fn eq(a: O, b: O) -> bool;
    fn hash(a: O) -> u64;
}

struct DiscrKey;

impl MapKey for DiscrKey {
    fn eq(a: O, b: O) -> bool { key_eq(a, b) }
    fn hash(a: O) -> u64 {
        use lean_rt::name::{mix_hash, name_hash, string_hash};
        let nat = |n| if is_scalar(n) { unbx(n) as u64 } else { unsafe { mpz_value(n) }.iter_u64_digits().next().unwrap_or(0) };
        unsafe {
            if is_scalar(a) { return match unbx(a) { 0 => 7883, 1 => 2411, 5 => 17, _ => unreachable!("a scalar discrimination key") }; }
            match tag(a) {
                2 => {
                    let literal = ctor_get(a, 0);
                    let value = ctor_get(literal, 0);
                    mix_hash(1879, if tag(literal) == 0 { nat(value) } else { string_hash(str_bytes(value)) })
                }
                3 => mix_hash(3541, mix_hash(mix_hash(0, name_hash(Ref::from_raw(ctor_get(a, 0)))), nat(ctor_get(a, 1)))),
                4 => mix_hash(5237, mix_hash(name_hash(Ref::from_raw(ctor_get(a, 0))), nat(ctor_get(a, 1)))),
                6 => mix_hash(nat(ctor_get(a, 2)), mix_hash(name_hash(Ref::from_raw(ctor_get(a, 0))), nat(ctor_get(a, 1)))),
                _ => unreachable!("a discrimination key"),
            }
        }
    }
}

/// The borrowed trie at a discrimination key in a persistent root map.
pub(in crate::elab::lean_meta) fn find(root: O, key: O) -> Option<O> {
    unsafe {
        super::super::super::phm::phm_find::<Any, Any, _>(unsafe { Ref::from_raw(root).cast() }, DiscrKey::hash(key), |other| {
            Ok::<_, std::convert::Infallible>(DiscrKey::eq(key, other.raw()))
        }).unwrap().map(|(_, value)| value.raw())
    }
}

pub(in crate::elab::lean_meta) fn find_typed<'a, T>(root: Ref<'a, lean_rt::views::DiscrTree<T>>, key: Ref<lean_rt::views::DiscrKey>) -> Option<Ref<'a, lean_rt::views::DiscrTrie<T>>> {
    find(root.raw(), key.raw()).map(|node| unsafe { Ref::from_raw(node).cast() })
}

struct NameKey;
impl MapKey for NameKey {
    fn eq(a: O, b: O) -> bool { unsafe { lean_rt::name::name_eq(Ref::from_raw(a), Ref::from_raw(b)) } }
    fn hash(a: O) -> u64 { unsafe { lean_rt::name::name_hash(Ref::from_raw(a)) } }
}

struct OriginKey;

impl MapKey for OriginKey {
    fn eq(a: O, b: O) -> bool {
        unsafe {
            if (tag(a) == 0) != (tag(b) == 0) { return false; }
            lean_rt::name::name_eq(Ref::from_raw(ctor_get(a, 0)), Ref::from_raw(ctor_get(b, 0))) && (tag(a) != 0 || *ctor_scalar(a, 1, 1) == *ctor_scalar(b, 1, 1))
        }
    }
    fn hash(a: O) -> u64 {
        unsafe {
            let h = lean_rt::name::name_hash(Ref::from_raw(ctor_get(a, 0)));
            if tag(a) == 0 { lean_rt::name::mix_hash(h, if *ctor_scalar(a, 1, 1) == 0 { 13 } else { 11 }) } else { h }
        }
    }
}

/// `insertAux` used when a collision grows: insert an already constructed child trie.
fn map_insert<K: MapKey>(node: O, h: usize, depth: usize, key: O, value: O) -> O {
    unsafe {
        if tag(node) == 1 {
            let (cell, mut keys, mut values) = split(node);
            if let Some(j) = (0..array_size(keys)).find(|&j| K::eq(key, array_get(keys, j))) {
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
            if depth >= 7 || array_size(keys) < 4 { return node; }
            let mut entries = one(bx(0), 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
            for j in 0..array_size(keys) {
                let (k, v) = (array_get(keys, j), array_get(values, j));
                let h = K::hash(k) as usize >> (5 * (depth - 1));
                inc(k);
                inc(v);
                entries = map_insert::<K>(entries, h, depth, k, v);
            }
            dec(node);
            return entries;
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
            one(cell, 1, map_insert::<K>(child, h >> 5, depth + 1, key, value))
        } else {
            let (cell, k, v) = split(entry);
            if K::eq(key, k) {
                dec(k);
                dec(v);
                join(cell, key, value)
            } else {
                dec(cell);
                one(bx(0), 1, collision(bx(0), lean_rt::prims::array::mk_array(&[k, key]), lean_rt::prims::array::mk_array(&[v, value])))
            }
        };
        *array_data(entries).add(j) = new;
        one(cell, 0, entries)
    }
}

/// The simp callback always returns a trie. Collision hits move the key to the end;
/// missing keys use `insertAux`, including its depth-limited collision expansion.
fn alter<C: Core, V: Value>(rt: &mut Rt<H<C>>, keys: O, value: O, node: O, h: usize, depth: usize, key: O) -> R<O> {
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
                *array_data(values).add(n - 1) = insert::<C, V>(rt, keys, value, 1, child)?;
                return Ok(collision(cell, old_keys, values));
            }
            inc(key);
            return Ok(map_insert::<DiscrKey>(node, h, depth, key, create(rt, keys, value, 1)));
        }
        let (cell, entries) = take_one(node);
        let entries = lean_rt::prims::array::exclusive(entries, 0);
        let j = h & 31;
        let entry = array_get(entries, j);
        *array_data(entries).add(j) = bx(2);
        let new = if is_scalar(entry) {
            inc(key);
            join(bx(0), key, create(rt, keys, value, 1))
        } else if tag(entry) == 1 {
            let (cell, child) = take_one(entry);
            let child = alter::<C, V>(rt, keys, value, child, h >> 5, depth + 1, key)?;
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
                join(cell, key, insert::<C, V>(rt, keys, value, 1, child)?)
            } else {
                dec(cell);
                one(bx(0), 1, collision(bx(0), lean_rt::prims::array::mk_array(&[old_key, key]), lean_rt::prims::array::mk_array(&[child, create(rt, keys, value, 1)])))
            }
        };
        *array_data(entries).add(j) = new;
        Ok(one(cell, 0, entries))
    }
}

lean_rt::prim! {
    /// `alterAux (keys) (v) (node) (hash) (depth) (k)` of `insertKeyValue`, specialized to one value type.
    fn alter_aux[C: Core, V: Value](rt: H<C>, keys: Ref, value: Obj, node: Obj, hash: usize, depth: usize, k: Obj) -> Obj {
        alter::<C, V>(rt, keys.raw(), value.borrow().raw(), node.into_raw(), hash, depth, k.borrow().raw()).map(|o| unsafe { Obj::from_raw(o) })
    }
}

fn contains<K: MapKey>(mut node: O, mut h: usize, key: O) -> bool {
    unsafe {
        loop {
            if tag(node) == 1 {
                let keys = ctor_get(node, 0);
                return (0..array_size(keys)).any(|j| K::eq(key, array_get(keys, j)));
            }
            let entry = array_get(ctor_get(node, 0), h & 31);
            if is_scalar(entry) { return false; }
            if tag(entry) == 0 { return K::eq(key, ctor_get(entry, 0)); }
            node = ctor_get(entry, 0);
            h >>= 5;
        }
    }
}

/// Lean's `eraseAux`, preserving collision order and collapsing unary references.
fn erase<K: MapKey>(node: O, h: usize, key: O) -> O {
    unsafe {
        if tag(node) == 1 {
            let keys = ctor_get(node, 0);
            let Some(j) = (0..array_size(keys)).find(|&j| K::eq(key, array_get(keys, j))) else { return node; };
            let (cell, keys, values) = split(node);
            let remove = |a: O| {
                let a = lean_rt::prims::array::exclusive(a, 0);
                let n = array_size(a);
                dec(array_get(a, j));
                std::ptr::copy(array_data(a).add(j + 1), array_data(a).add(j), n - j - 1);
                set_array_size(a, n - 1);
                a
            };
            return collision(cell, remove(keys), remove(values));
        }
        let entry = array_get(ctor_get(node, 0), h & 31);
        if is_scalar(entry) || (tag(entry) == 0 && !K::eq(key, ctor_get(entry, 0))) { return node; }
        let (cell, entries) = take_one(node);
        let entries = lean_rt::prims::array::exclusive(entries, 0);
        let j = h & 31;
        let entry = array_get(entries, j);
        *array_data(entries).add(j) = bx(2);
        if tag(entry) == 0 { dec(entry); }
        else {
            let (ref_cell, child) = take_one(entry);
            let child = erase::<K>(child, h >> 5, key);
            *array_data(entries).add(j) = if let Some(entry) = unary(child) {
                dec(child); dec(ref_cell); entry
            } else { one(ref_cell, 1, child) };
        }
        one(cell, 0, entries)
    }
}

lean_rt::prim! {
    /// Lean's pure simproc insertion: register the name, clear erasure, then update one trie.
    fn add_simproc[C: Core](rt: H<C>, state: Obj, keys: Obj, name: Obj, post: u8, proc: Obj) -> Obj {
        add_simproc_in(rt, state.into_raw(), keys.into_raw(), name.into_raw(), post, proc.into_raw()).map(|o| unsafe { Obj::from_raw(o) })
    }
}

/// `add_simproc` on owned arguments, which it consumes.
fn add_simproc_in<C: Core>(rt: &mut Rt<H<C>>, mut state: O, keys: O, name: O, post: u8, proc: O) -> R<O> {
    unsafe {
        if !is_exclusive(state) { let copy = copy_ctor(state); dec(state); state = copy; }
        let hash = NameKey::hash(name) as usize;
        let names = ctor_get(state, 2);
        ctor_set(state, 2, bx(0));
        inc(name);
        ctor_set(state, 2, map_insert::<NameKey>(names, hash, 1, name, bx(0)));
        let erased = ctor_get(state, 3);
        ctor_set(state, 3, bx(0));
        ctor_set(state, 3, erase::<NameKey>(erased, hash, name));
        let olean = alloc_ctor(0, 2, 1);
        ctor_set(olean, 0, name); ctor_set(olean, 1, keys);
        *ctor_scalar(olean, 2, 0) = post;
        let entry = join(bx(0), olean, proc);
        let which = usize::from(post != 0);
        let root = ctor_get(state, which);
        ctor_set(state, which, bx(0));
        let root = if array_size(keys) == 0 {
            eprintln!("PANIC: invalid key sequence");
            dec(root);
            one(bx(0), 0, lean_rt::prims::array::mk_array(&[bx(2); 32]))
        } else {
            let key = array_get(keys, 0);
            alter::<C, Simproc>(rt, keys, entry, root, DiscrKey::hash(key) as usize, 1, key)?
        };
        ctor_set(state, which, root);
        dec(entry);
        Ok(state)
    }
}

lean_rt::prim! {
    /// Lean's `addSimpTheorem`: erase the converse, update one trie, and register the origin.
    fn add_theorem[C: Core](rt: H<C>, d: Obj, e: Obj) -> Obj {
        add_theorem_in(rt, d.into_raw(), e.into_raw()).map(|o| unsafe { Obj::from_raw(o) })
    }
}

/// `add_theorem` on owned arguments, which it consumes.
fn add_theorem_in<C: Core>(rt: &mut Rt<H<C>>, mut d: O, e: O) -> R<O> {
    unsafe {
        let origin = ctor_get(e, 4);
        if tag(origin) == 0 {
            let converse = copy_ctor(origin);
            *ctor_scalar(converse, 1, 1) ^= 1;
            if contains::<OriginKey>(ctor_get(d, 2), OriginKey::hash(converse) as usize, converse) {
                let name = lean_rt::images::mk_name("Lean.Meta.SimpTheorems.eraseCore");
                let f = rt.find(name).expect("simp erasure");
                dec(name);
                d = rt.call(f, &[d as u64, converse as u64])? as O;
            } else { dec(converse); }
        }
        if !is_exclusive(d) { let copy = copy_ctor(d); dec(d); d = copy; }
        let which = usize::from(*ctor_scalar(e, 5, 0) != 0);
        let keys = ctor_get(e, 0);
        let root = ctor_get(d, which);
        ctor_set(d, which, bx(0));
        let root = if array_size(keys) == 0 {
            eprintln!("PANIC: invalid key sequence");
            dec(root);
            one(bx(0), 0, lean_rt::prims::array::mk_array(&[bx(2); 32]))
        } else {
            let key = array_get(keys, 0);
            alter::<C, SimpTheorem>(rt, keys, e, root, DiscrKey::hash(key) as usize, 1, key)?
        };
        ctor_set(d, which, root);
        let names = ctor_get(d, 2);
        ctor_set(d, 2, bx(0));
        inc(origin);
        ctor_set(d, 2, map_insert::<OriginKey>(names, OriginKey::hash(origin) as usize, 1, origin, bx(0)));
        dec(e);
        Ok(d)
    }
}

lean_rt::prim! {
    /// `SimpEntry` updates the theorem trie, unfold set, or equation-name map.
    fn add_entry[C: Core](rt: H<C>, state: Obj, entry: Obj) -> Obj {
        add_entry_in(rt, state.into_raw(), entry.into_raw()).map(|o| unsafe { Obj::from_raw(o) })
    }
}

/// `add_entry` on owned arguments, which it consumes.
fn add_entry_in<C: Core>(rt: &mut Rt<H<C>>, mut state: O, entry: O) -> R<O> {
    unsafe {
        let kind = tag(entry);
        if kind == 0 {
            let (cell, theorem) = take_one(entry);
            dec(cell);
            return add_theorem_in(rt, state, theorem);
        }
        let (cell, name, value) = if kind == 1 {
            let (cell, name) = take_one(entry);
            (cell, name, bx(0))
        } else { split(entry) };
        dec(cell);
        if !is_exclusive(state) { let copy = copy_ctor(state); dec(state); state = copy; }
        let field = if kind == 1 { 3 } else { 5 };
        let map = ctor_get(state, field);
        ctor_set(state, field, bx(0));
        let map = map_insert::<NameKey>(map, NameKey::hash(name) as usize, 1, name, value);
        ctor_set(state, field, map);
        Ok(state)
    }
}

lean_rt::prim! {
    /// Insert the instance in the trie and, for global entries, register and unerase its name.
    fn add_instance[C: Core](rt: H<C>, state: Obj, entry: Obj) -> Obj {
        add_instance_in(rt, state.into_raw(), entry.into_raw()).map(|o| unsafe { Obj::from_raw(o) })
    }
}

/// `add_instance` on owned arguments, which it consumes.
fn add_instance_in<C: Core>(rt: &mut Rt<H<C>>, mut state: O, entry: O) -> R<O> {
    unsafe {
        if !is_exclusive(state) { let copy = copy_ctor(state); dec(state); state = copy; }
        let keys = ctor_get(entry, 0);
        let root = ctor_get(state, 0);
        ctor_set(state, 0, bx(0));
        let root = if array_size(keys) == 0 {
            eprintln!("PANIC: invalid key sequence");
            dec(root);
            one(bx(0), 0, lean_rt::prims::array::mk_array(&[bx(2); 32]))
        } else {
            let key = array_get(keys, 0);
            alter::<C, InstanceEntry>(rt, keys, entry, root, DiscrKey::hash(key) as usize, 1, key)?
        };
        ctor_set(state, 0, root);
        let name = ctor_get(entry, 3);
        if !is_scalar(name) {
            let name = ctor_get(name, 0);
            let hash = NameKey::hash(name) as usize;
            let names = ctor_get(state, 1);
            ctor_set(state, 1, bx(0));
            inc(name); inc(entry);
            ctor_set(state, 1, map_insert::<NameKey>(names, hash, 1, name, entry));
            let erased = ctor_get(state, 2);
            ctor_set(state, 2, bx(0));
            ctor_set(state, 2, erase::<NameKey>(erased, hash, name));
        }
        dec(entry);
        Ok(state)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Lean.Meta.addInstanceEntry", add_instance::<C>());
    rt.over_typed("Lean.Meta.Simp.Simprocs.addCore", add_simproc::<C>());
    rt.over_typed(INSTANCE_ALTER, alter_aux::<C, InstanceEntry>());
    rt.over_typed(ALTER, alter_aux::<C, SimpTheorem>());
    rt.over_typed("Lean.PersistentHashMap.alterAux._at_.Lean.Meta.DiscrTree.insertKeyValue._at_.Lean.Meta.Simp.Simprocs.addCore.spec_0.spec_1", alter_aux::<C, Simproc>());
    rt.over_typed("Lean.Meta.SimpTheorems.addSimpTheorem", add_theorem::<C>());
    rt.over_typed("Lean.Meta.SimpTheorems.addSimpEntry", add_entry::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn instance_insertion_matches_lean_with_erasure_collisions_and_saved_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = rt.find_str("Lean.Meta.addInstanceEntry").unwrap();
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let init = rt.find_str("Lean.Meta.instInhabitedInstances").unwrap();
            let erase_fn = rt.find_str("Lean.Meta.Instances.eraseCore").unwrap();
            unsafe {
                let mut expected = rt.call(init, &[]).unwrap() as O;
                inc(expected);
                let mut actual = expected;
                let names: Vec<_> = (0..80).map(|j| {
                    let name = mk_name(&format!("InstanceTest.n{j}"));
                    if j < 30 { *(ctor_scalar(name, 2, 0) as *mut u64) = 42; }
                    name
                }).collect();
                let keys: Vec<_> = (0..35).map(|j| lean_rt::prims::array::mk_array(&[super::super::tests::test_key(j), bx(j % 2)])).collect();
                let mut saved = Vec::new();
                for j in 0..500 {
                    let name = names[(j / 2) % names.len()];
                    if j % 7 == 0 {
                        let out = rt.call_borrowing(erase_fn, &[expected as u64, name as u64]).unwrap() as O;
                        dec(expected); expected = out;
                        let out = rt.call_borrowing(erase_fn, &[actual as u64, name as u64]).unwrap() as O;
                        dec(actual); actual = out;
                    }
                    let global = if j % 3 == 0 { bx(0) } else { inc(name); one(bx(0), 1, name) };
                    let value = alloc_ctor(4, 2, 8);
                    ctor_set(value, 0, names[j % names.len()]); inc(names[j % names.len()]);
                    ctor_set(value, 1, bx(0));
                    *(ctor_scalar(value, 2, 0) as *mut u64) = 0;
                    let entry = alloc_ctor(0, 5, 1);
                    let keys = keys[j % keys.len()]; inc(keys);
                    for (i, o) in [keys, value, bx(j), global, lean_rt::prims::array::mk_array(&[bx(j % 2)])].into_iter().enumerate() { ctor_set(entry, i, o); }
                    *ctor_scalar(entry, 5, 0) = (j % 3) as u8;
                    inc(entry);
                    expected = rt.call(f, &[expected as u64, entry as u64]).unwrap() as O;
                    actual = (add_instance::<_>().imp)(rt, &[actual as u64, entry as u64]).unwrap() as O;
                    objects_same(expected, actual);
                    if j % 53 == 0 { inc(expected); inc(actual); saved.push((expected, actual)); }
                    for &(a, b) in &saved { objects_same(a, b); }
                }
                for (a, b) in saved { dec(a); dec(b); }
                dec(expected); dec(actual);
                for name in names { dec(name); }
                for key in keys { dec(key); }
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn simp_entry_unfold_maps_match_lean_with_collisions_and_saved_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let f = rt.find_str("Lean.Meta.SimpTheorems.addSimpEntry").unwrap();
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let default = rt.find_str("Lean.Meta.instInhabitedSimpTheorems").unwrap();
            unsafe {
                let mut expected = rt.call(default, &[]).unwrap() as O;
                inc(expected);
                let mut actual = expected;
                let names: Vec<_> = (0..48).map(|i| {
                    let name = mk_name(&format!("SimpEntryTest.n{i}"));
                    if i < 16 { *(ctor_scalar(name, 2, 0) as *mut u64) = 42; }
                    name
                }).collect();
                let mut saved = Vec::new();
                for i in 0..200 {
                    if i % 13 == 0 { inc(expected); inc(actual); saved.push((expected, actual)); }
                    let kind = 1 + (i / 3) % 2;
                    let entry = alloc_ctor(kind as u8, kind, 0);
                    let name = names[i % names.len()]; inc(name);
                    ctor_set(entry, 0, name);
                    if kind == 2 {
                        let eqn = names[(i + 7) % names.len()]; inc(eqn);
                        ctor_set(entry, 1, lean_rt::prims::array::mk_array(&[eqn]));
                    }
                    inc(entry);
                    expected = rt.call(f, &[expected as u64, entry as u64]).unwrap() as O;
                    actual = (add_entry::<_>().imp)(rt, &[actual as u64, entry as u64]).unwrap() as O;
                    objects_same(actual, expected);
                    for &(a, e) in &saved { objects_same(a, e); }
                }
                dec(actual); dec(expected);
                for (a, e) in saved { dec(a); dec(e); }
                for name in names { dec(name); }
            }
        }).unwrap().join().unwrap();
    }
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

    unsafe fn objects_same(a: O, b: O) {
        unsafe {
            if a == b { return; }
            assert!(!is_scalar(a) && !is_scalar(b));
            assert_eq!(tag(a), tag(b));
            if tag(a) == ARRAY {
                assert_eq!(array_size(a), array_size(b));
                for j in 0..array_size(a) { objects_same(array_get(a, j), array_get(b, j)); }
            } else if tag(a) == STRING { assert_eq!(str_bytes(a), str_bytes(b)); }
            else if tag(a) == MPZ { assert_eq!(mpz_value(a), mpz_value(b)); }
            else {
                assert!(tag(a) <= MAX_CTOR_TAG);
                assert_eq!(ctor_num_objs(a), ctor_num_objs(b));
                for j in 0..ctor_num_objs(a) { objects_same(ctor_get(a, j), ctor_get(b, j)); }
                if tag(a) == 0 && ctor_num_objs(a) == 5 {
                    let bytes = if tag(ctor_get(a, 1)) == ARRAY { 6 } else { 1 };
                    assert_eq!(std::slice::from_raw_parts(ctor_scalar(a, 5, 0), bytes), std::slice::from_raw_parts(ctor_scalar(b, 5, 0), bytes));
                }
            }
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn simproc_insertion_equals_lean_with_erasure_collisions_and_shared_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let f = rt.find(mk_name("Lean.Meta.Simp.Simprocs.addCore")).unwrap();
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let init = rt.find(mk_name("Lean.Meta.Simp.instInhabitedSimprocs")).unwrap();
            let erase_fn = rt.find(mk_name("Lean.Meta.Simp.Simprocs.erase")).unwrap();
            unsafe {
                let mut expected = rt.call(init, &[]).unwrap() as O;
                inc(expected);
                let mut actual = expected;
                let names: Vec<_> = (0..80).map(|j| {
                    let n = mk_name(&format!("SimprocTest.n{j}"));
                    if j < 30 { *(ctor_scalar(n, 2, 0) as *mut u64) = 42; }
                    n
                }).collect();
                let keys: Vec<_> = (0..35).map(|j| lean_rt::prims::array::mk_array(&[super::super::tests::test_key(j), bx(j % 2)])).collect();
                let mut versions = Vec::new();
                for j in 0..500 {
                    let name = names[j % names.len()];
                    if j % 7 == 0 {
                        let out = rt.call_borrowing(erase_fn, &[expected as u64, name as u64]).unwrap() as O;
                        dec(expected); expected = out;
                        let out = rt.call_borrowing(erase_fn, &[actual as u64, name as u64]).unwrap() as O;
                        dec(actual); actual = out;
                    }
                    let ks = keys[j % keys.len()];
                    let proc = one(bx(0), (j % 2) as u8, alloc_closure(j % 5, 2, 0));
                    let args = [expected as u64, ks as u64, name as u64, (j % 2) as u64, proc as u64];
                    expected = rt.call_borrowing(f, &args).unwrap() as O;
                    dec(args[0] as O);
                    for o in [ks, name, proc] { inc(o); }
                    actual = (add_simproc::<_>().imp)(rt, &[actual as u64, ks as u64, name as u64, (j % 2) as u64, proc as u64]).unwrap() as O;
                    objects_same(expected, actual);
                    if j % 53 == 0 { inc(expected); inc(actual); versions.push((expected, actual)); }
                    dec(proc);
                }
                for (a, b) in versions { objects_same(a, b); dec(a); dec(b); }
                for k in keys { dec(k); }
                for n in names { dec(n); }
                dec(expected); dec(actual);
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn simp_theorem_insertion_equals_lean_including_converse_erasure() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let f = rt.find(mk_name("Lean.Meta.SimpTheorems.addSimpTheorem")).unwrap();
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let default = rt.find(mk_name("Lean.Meta.instInhabitedSimpTheorems")).unwrap();
            let hash = rt.find(mk_name("Lean.Meta.DiscrTree.Key.hash")).unwrap();
            unsafe {
                let mut a = rt.call(default, &[]).unwrap() as O;
                inc(a);
                let mut b = a;
                let mut versions = Vec::new();
                let mut names = Vec::new();
                for j in 0..80 {
                    let n = mk_name(&format!("TheoremTest.n{j}"));
                    if j < 15 { *(ctor_scalar(n, 2, 0) as *mut u64) = 42; }
                    names.push(n);
                }
                let keys: Vec<_> = (0..35).map(|j| lean_rt::prims::array::mk_array(&[super::super::tests::test_key(j), bx(j % 2)])).collect();
                for (j, &ks) in keys.iter().enumerate() {
                    let k = array_get(ks, 0);
                    assert_eq!(DiscrKey::hash(k), rt.call_borrowing(hash, &[k as u64]).unwrap(), "key {j}");
                }
                for j in 0..500 {
                    let kind = (j / 80) % 4;
                    let origin = alloc_ctor(kind as u8, if kind == 2 { 2 } else { 1 }, if kind == 0 { 2 } else { 0 });
                    let name = names[(j / 2) % 80];
                    inc(name);
                    ctor_set(origin, 0, name);
                    if kind == 0 {
                        *ctor_scalar(origin, 1, 0) = (j / 2 % 2) as u8;
                        *ctor_scalar(origin, 1, 1) = (j % 2) as u8;
                    }
                    if kind == 2 { ctor_set(origin, 1, bx(0)); }
                    let proof = alloc_ctor(4, 2, 8);
                    ctor_set(proof, 0, mk_name(&format!("TheoremTest.proof{}", j % 3)));
                    ctor_set(proof, 1, bx(0));
                    let theorem = alloc_ctor(0, 5, 6);
                    let ks = keys[j % keys.len()];
                    inc(ks);
                    for (i, o) in [ks, lean_rt::prims::array::mk_array(&[]), proof, bx(j), origin].into_iter().enumerate() { ctor_set(theorem, i, o); }
                    *ctor_scalar(theorem, 5, 0) = (j % 2) as u8;
                    inc(theorem);
                    a = rt.call(f, &[a as u64, theorem as u64]).unwrap() as O;
                    let entry = alloc_ctor(0, 1, 0);
                    ctor_set(entry, 0, theorem);
                    b = (add_entry::<_>().imp)(rt, &[b as u64, entry as u64]).unwrap() as O;
                    objects_same(a, b);
                    for field in [2, 4] {
                        let (mut av, mut bv) = (Vec::new(), Vec::new());
                        super::super::super::super::phm::phm_all::<Any, Any>(Ref::from_raw(ctor_get(a, field)).cast(), &mut av);
                        super::super::super::super::phm::phm_all::<Any, Any>(Ref::from_raw(ctor_get(b, field)).cast(), &mut bv);
                        assert_eq!(av.len(), bv.len());
                        for ((a, _), (b, _)) in av.into_iter().zip(bv) {
                            let (a, b) = (a.raw(), b.raw());
                            assert_eq!(tag(a), tag(b));
                            if tag(a) == 0 {
                                assert_eq!(*ctor_scalar(a, 1, 0), *ctor_scalar(b, 1, 0));
                                assert_eq!(*ctor_scalar(a, 1, 1), *ctor_scalar(b, 1, 1));
                            }
                        }
                    }
                    if j % 57 == 0 { inc(a); inc(b); versions.push((a, b)); }
                }
                for (a, b) in versions { objects_same(a, b); dec(a); dec(b); }
                for ks in keys { dec(ks); }
                for n in names { dec(n); }
                dec(a);
                dec(b);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn trie_root_alter_equals_lean_with_collisions_replacement_and_shared_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut e);
            let rt = &mut layer.rt;
            for (simproc, instance) in [(false, false), (true, false), (false, true)] {
                let alter_name = if instance { INSTANCE_ALTER } else if simproc { "Lean.PersistentHashMap.alterAux._at_.Lean.Meta.DiscrTree.insertKeyValue._at_.Lean.Meta.Simp.Simprocs.addCore.spec_0.spec_1" } else { ALTER };
                let insert_name = if instance { INSTANCE_INSERT } else if simproc { "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.insertAux._at_.Lean.Meta.DiscrTree.insertKeyValue._at_.Lean.Meta.Simp.Simprocs.addCore.spec_0.spec_0" } else { INSERT };
                let insert = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == insert_name).unwrap();
                rt.fns[insert].kind = lean_rt::interp::Kind::Ir;
                rt.fns[insert].host = false;
                let f = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == alter_name).unwrap() as u32;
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
                    for j in 0..1500 {
                        let ks = keys[j % keys.len()];
                        let k = array_get(ks, 0);
                        let h = rt.call_borrowing(hash, &[k as u64]).unwrap();
                        let proof = alloc_ctor(4, 2, 8);
                        ctor_set(proof, 0, mk_name(&format!("MapTest.p{}", j % 3)));
                        ctor_set(proof, 1, bx(0));
                        *(ctor_scalar(proof, 2, 0) as *mut u64) = 0;
                        let v = if instance {
                            let value = alloc_ctor(0, 5, 1);
                            inc(ks);
                            for (i, x) in [ks, proof, bx(j), bx(0), lean_rt::prims::array::mk_array(&[])].into_iter().enumerate() { ctor_set(value, i, x); }
                            *ctor_scalar(value, 5, 0) = (j % 3) as u8;
                            value
                        } else if simproc {
                            dec(proof);
                            let entry = alloc_ctor(0, 2, 1);
                            ctor_set(entry, 0, mk_name(&format!("MapTest.proc{}", j % 3)));
                            inc(ks); ctor_set(entry, 1, ks);
                            *ctor_scalar(entry, 2, 0) = (j % 2) as u8;
                            let value = alloc_ctor(0, 2, 0);
                            ctor_set(value, 0, entry); ctor_set(value, 1, bx(j));
                            value
                        } else {
                            let value = alloc_ctor(0, 5, 6);
                            for (i, x) in [bx(0), bx(0), proof, bx(j), bx(0)].into_iter().enumerate() { ctor_set(value, i, x); }
                            std::ptr::write_bytes(ctor_scalar(value, 5, 0), 0, 6);
                            value
                        };
                        inc(v);
                        inc(k);
                        a = rt.call(f, &[ks as u64, v as u64, a as u64, h, 1, k as u64]).unwrap() as O;
                        inc(k);
                        let native = if instance { alter_aux::<Native, InstanceEntry>() } else if simproc { alter_aux::<Native, Simproc>() } else { alter_aux::<Native, SimpTheorem>() };
                        b = (native.imp)(rt, &[ks as u64, v as u64, b as u64, h, 1, k as u64]).unwrap() as O;
                        same(a, b);
                        if j % 71 == 0 { inc(a); inc(b); versions.push((a, b)); }
                    }
                    for (a, b) in versions { same(a, b); dec(a); dec(b); }
                    dec(a);
                    dec(b);
                    for ks in keys { dec(ks); }
                }
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
