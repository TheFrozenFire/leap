//! Lean's persistent hash maps (`PersistentHashMap`, and `PersistentHashSet` over one), read in place: the
//! entries one map has that another lacks, skipping the subtrees the two share. A map is its root node:
//! `entries` (tag 0: an array of `entry k v` (tag 0), `ref node` (tag 1) or `null` (a scalar)) or `collision`
//! (tag 1: keys, values).
use lean_rt::obj::*;
use lean_rt::views::{PhmEntryView, PhmNode, PhmNodeView};

pub trait Keys {
    type Error;
    fn hash(&mut self, key: O) -> Result<u64, Self::Error>;
    fn equal(&mut self, key: O, other: O) -> Result<bool, Self::Error>;
}

unsafe fn unique(node: O) -> O {
    if unsafe { is_exclusive(node) } { node } else {
        let copy = unsafe { copy_ctor(node) };
        dec(node);
        copy
    }
}

/// Lean's `insertAux`, on owned nodes, keys and values. Collision expansion preserves array order.
pub unsafe fn phm_insert<K: Keys>(keys: &mut K, node: O, hash: u64, depth: u64, key: O, value: O) -> Result<O, K::Error> {
    unsafe {
        let node = unique(node);
        if tag(node) == 1 {
            let (ks, vs) = (ctor_get(node, 0), ctor_get(node, 1));
            let n = array_size(ks);
            let mut i = 0;
            while i < n && !keys.equal(key, array_get(ks, i))? { i += 1; }
            let extra = usize::from(i == n);
            let ks = lean_rt::prims::array::exclusive(ks, extra);
            let vs = lean_rt::prims::array::exclusive(vs, extra);
            ctor_set(node, 0, ks); ctor_set(node, 1, vs);
            if i < n { dec(array_get(ks, i)); dec(array_get(vs, i)); }
            *array_data(ks).add(i) = key;
            *array_data(vs).add(i) = value;
            set_array_size(ks, n + extra); set_array_size(vs, n + extra);
            if depth >= 7 || n + extra < 4 { return Ok(node); }
            let mut root = alloc_ctor(0, 1, 0);
            ctor_set(root, 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
            for i in 0..array_size(ks) {
                let (k, v) = (array_get(ks, i), array_get(vs, i));
                let h = keys.hash(k)? >> (5 * (depth - 1));
                inc(k); inc(v);
                root = phm_insert(keys, root, h, depth, k, v)?;
            }
            dec(node);
            return Ok(root);
        }
        let entries = lean_rt::prims::array::exclusive(ctor_get(node, 0), 0);
        ctor_set(node, 0, entries);
        let i = (hash & 31) as usize;
        assert!(i < array_size(entries));
        let entry = array_get(entries, i);
        *array_data(entries).add(i) = bx(2);
        let entry = if is_scalar(entry) {
            let entry = alloc_ctor(0, 2, 0);
            ctor_set(entry, 0, key); ctor_set(entry, 1, value);
            entry
        } else if tag(entry) == 1 {
            let entry = unique(entry);
            let child = phm_insert(keys, ctor_get(entry, 0), hash >> 5, depth + 1, key, value)?;
            ctor_set(entry, 0, child);
            entry
        } else if keys.equal(key, ctor_get(entry, 0))? {
            let entry = unique(entry);
            dec(ctor_get(entry, 0)); dec(ctor_get(entry, 1));
            ctor_set(entry, 0, key); ctor_set(entry, 1, value);
            entry
        } else {
            let (old_key, old_value) = (ctor_get(entry, 0), ctor_get(entry, 1));
            inc(old_key); inc(old_value);
            dec(entry);
            let (ks, vs) = (alloc_array(2, 4), alloc_array(2, 4));
            *array_data(ks) = old_key; *array_data(ks).add(1) = key;
            *array_data(vs) = old_value; *array_data(vs).add(1) = value;
            let collision = alloc_ctor(1, 2, 0);
            ctor_set(collision, 0, ks); ctor_set(collision, 1, vs);
            let entry = alloc_ctor(1, 1, 0);
            ctor_set(entry, 0, collision);
            entry
        };
        *array_data(entries).add(i) = entry;
        Ok(node)
    }
}

/// A borrowed entry along Lean's five-bit hash path, with collision keys compared in array order.
pub fn phm_find<'a, K, V, E>(mut node: Ref<'a, PhmNode<K, V>>, mut hash: u64, mut equal: impl FnMut(Ref<'a, K>) -> Result<bool, E>) -> Result<Option<(Ref<'a, K>, Ref<'a, V>)>, E> {
    loop {
        match node.view() {
            PhmNodeView::Entries(n) => {
                let entries = n.es();
                let entry = entries.get((hash & 31) as usize).expect("a node of 32 entries");
                match entry.view() {
                    PhmEntryView::Null => return Ok(None),
                    PhmEntryView::Entry(e) => {
                        let key = e.key();
                        return Ok(if equal(key)? { Some((key, e.val())) } else { None });
                    }
                    PhmEntryView::Ref(r) => node = r.node(),
                }
                hash >>= 5;
            }
            PhmNodeView::Collision(n) => {
                for (key, value) in n.ks().iter().zip(n.vs().iter()) {
                    if equal(key)? { return Ok(Some((key, value))); }
                }
                return Ok(None);
            }
        }
    }
}

/// Lookup in a map keyed by a metavariable or free variable ID (a one-field name wrapper).
pub(super) fn id_value(map: O, id: O) -> lean_rt::interp::R<Option<O>> {
    unsafe {
        let hash = lean_rt::name::mix_hash(0, lean_rt::name::name_hash(Ref::from_raw(id)));
        let id = Ref::from_raw(id);
        phm_find::<Any, Any, _>(Ref::from_raw(map).cast(), hash, |other| Ok(lean_rt::name::name_eq(id, other)))
            .map(|entry| entry.map(|(_, decl)| decl.raw()))
    }
}

/// Lean's `eraseAux`, consuming the map and borrowing the key. A unary child is promoted into its
/// parent's entry; collision arrays retain the order of their remaining keys and values.
pub unsafe fn phm_erase<K: Keys>(keys: &mut K, node: O, hash: u64, key: O) -> Result<O, K::Error> {
    unsafe {
        if tag(node) == 1 {
            let ks = ctor_get(node, 0);
            let mut found = None;
            for i in 0..array_size(ks) {
                if keys.equal(key, array_get(ks, i))? { found = Some(i); break; }
            }
            let Some(index) = found else { return Ok(node); };
            let node = unique(node);
            for field in 0..2 {
                let array = lean_rt::prims::array::exclusive(ctor_get(node, field), 0);
                ctor_set(node, field, array);
                let n = array_size(array);
                dec(array_get(array, index));
                std::ptr::copy(array_data(array).add(index + 1), array_data(array).add(index), n - index - 1);
                set_array_size(array, n - 1);
            }
            return Ok(node);
        }
        let index = (hash & 31) as usize;
        let entry = array_get(ctor_get(node, 0), index);
        if is_scalar(entry) { return Ok(node); }
        if tag(entry) == 0 && !keys.equal(key, ctor_get(entry, 0))? { return Ok(node); }
        let node = unique(node);
        let array = lean_rt::prims::array::exclusive(ctor_get(node, 0), 0);
        ctor_set(node, 0, array);
        let entry = array_get(array, index);
        *array_data(array).add(index) = bx(2);
        if tag(entry) == 0 { dec(entry); return Ok(node); }
        let child = ctor_get(entry, 0);
        inc(child); dec(entry);
        let child = phm_erase(keys, child, hash >> 5, key)?;
        let mut unary = None;
        if tag(child) == 1 {
            if array_size(ctor_get(child, 0)) == 1 {
                unary = Some((array_get(ctor_get(child, 0), 0), array_get(ctor_get(child, 1), 0)));
            }
        } else {
            for i in 0..array_size(ctor_get(child, 0)) {
                let e = array_get(ctor_get(child, 0), i);
                if is_scalar(e) { continue; }
                if tag(e) == 1 || unary.is_some() { unary = None; break; }
                unary = Some((ctor_get(e, 0), ctor_get(e, 1)));
            }
        }
        let entry = if let Some((k, v)) = unary {
            inc(k); inc(v); dec(child);
            let e = alloc_ctor(0, 2, 0);
            ctor_set(e, 0, k); ctor_set(e, 1, v);
            e
        } else {
            let e = alloc_ctor(1, 1, 0);
            ctor_set(e, 0, child);
            e
        };
        *array_data(array).add(index) = entry;
        Ok(node)
    }
}

pub unsafe fn phm_empty(n: O) -> bool {
    let mut v = Vec::new();
    unsafe { phm_all(n, &mut v) };
    v.is_empty()
}

pub unsafe fn phm_all(n: O, out: &mut Vec<(O, O)>) {
    unsafe {
        if tag(n) == 0 {
            let es = ctor_get(n, 0);
            for i in 0..array_size(es) {
                let e = array_get(es, i);
                if is_scalar(e) {
                    continue;
                }
                if tag(e) == 0 {
                    out.push((ctor_get(e, 0), ctor_get(e, 1)));
                } else {
                    phm_all(ctor_get(e, 0), out);
                }
            }
        } else {
            let (ks, vs) = (ctor_get(n, 0), ctor_get(n, 1));
            for i in 0..array_size(ks) {
                out.push((array_get(ks, i), array_get(vs, i)));
            }
        }
    }
}

/// The entries of node `new` that node `old` lacks or maps to another value (`(key, new value, old value)`),
/// skipping subtrees the two share; `removed` when `old` has keys `new` lacks.
pub unsafe fn phm_diff(old: Option<O>, new: O, eq: &impl Fn(O, O) -> bool, out: &mut Vec<(O, O, Option<O>)>, removed: &mut bool) {
    unsafe {
        if old == Some(new) {
            return;
        }
        if let Some(o) = old
            && tag(o) == 0
            && tag(new) == 0
            && array_size(ctor_get(o, 0)) == array_size(ctor_get(new, 0))
        {
            let (eo, en) = (ctor_get(o, 0), ctor_get(new, 0));
            for i in 0..array_size(en) {
                let (a, b) = (array_get(eo, i), array_get(en, i));
                if a == b {
                    continue;
                }
                if !is_scalar(a) && !is_scalar(b) && tag(a) == 1 && tag(b) == 1 {
                    phm_diff(Some(ctor_get(a, 0)), ctor_get(b, 0), eq, out, removed);
                    continue;
                }
                let (mut xa, mut xb) = (Vec::new(), Vec::new());
                entry_all(a, &mut xa);
                entry_all(b, &mut xb);
                diff_lists(&xa, &xb, eq, out, removed);
            }
            return;
        }
        let (mut xa, mut xb) = (Vec::new(), Vec::new());
        if let Some(o) = old {
            phm_all(o, &mut xa);
        }
        phm_all(new, &mut xb);
        diff_lists(&xa, &xb, eq, out, removed);
    }
}

unsafe fn entry_all(e: O, out: &mut Vec<(O, O)>) {
    unsafe {
        if is_scalar(e) {
            return;
        }
        if tag(e) == 0 {
            out.push((ctor_get(e, 0), ctor_get(e, 1)));
        } else {
            phm_all(ctor_get(e, 0), out);
        }
    }
}

/// Whether `new` extends `old` with fewer than `limit` changed entries, accumulated in `changes`.
/// Stop at a removed key or once the candidate cannot improve the caller's best match.
pub unsafe fn phm_extension(old: O, new: O, eq: &impl Fn(O, O) -> bool, limit: usize,
    changes: &mut usize) -> bool {
    unsafe {
        if old == new { return true; }
        if tag(old) == 0 && tag(new) == 0
            && array_size(ctor_get(old, 0)) == array_size(ctor_get(new, 0)) {
            let (eo, en) = (ctor_get(old, 0), ctor_get(new, 0));
            for i in 0..array_size(en) {
                let (a, b) = (array_get(eo, i), array_get(en, i));
                if a == b { continue; }
                let kind = |entry| if is_scalar(entry) { 2 } else { tag(entry) };
                match (kind(a), kind(b)) {
                    (0, 2) => return false,
                    (1, 1) => {
                        if !phm_extension(ctor_get(a, 0), ctor_get(b, 0), eq, limit, changes) {
                            return false;
                        }
                    }
                    (0, 0) | (2, 0) => {
                        if !is_scalar(a) {
                            if !eq(ctor_get(a, 0), ctor_get(b, 0)) { return false; }
                            if ctor_get(a, 1) == ctor_get(b, 1) { continue; }
                        }
                        *changes += 1;
                        if *changes >= limit { return false; }
                    }
                    _ => {
                        let (mut old, mut new) = (Vec::new(), Vec::new());
                        entry_all(a, &mut old);
                        entry_all(b, &mut new);
                        if !extension_lists(&old, &new, eq, limit, changes) { return false; }
                    }
                }
            }
            true
        } else {
            let (mut a, mut b) = (Vec::new(), Vec::new());
            phm_all(old, &mut a);
            phm_all(new, &mut b);
            extension_lists(&a, &b, eq, limit, changes)
        }
    }
}

fn extension_lists(a: &[(O, O)], b: &[(O, O)], eq: &impl Fn(O, O) -> bool, limit: usize, changes: &mut usize) -> bool {
    if a.len() > b.len() || a.iter().any(|(k, _)| !b.iter().any(|(k2, _)| eq(*k2, *k))) { return false; }
    for &(k, v) in b {
        if a.iter().find(|&&(old, _)| eq(old, k)).is_some_and(|&(_, value)| value == v) { continue; }
        *changes += 1;
        if *changes >= limit { return false; }
    }
    true
}

fn diff_lists(a: &[(O, O)], b: &[(O, O)], eq: &impl Fn(O, O) -> bool, out: &mut Vec<(O, O, Option<O>)>, removed: &mut bool) {
    for &(k, v) in b {
        match a.iter().find(|(k2, _)| eq(*k2, k)) {
            Some(&(_, w)) if w == v => {}
            Some(&(_, w)) => out.push((k, v, Some(w))),
            None => out.push((k, v, None)),
        }
    }
    if a.iter().any(|(k, _)| !b.iter().any(|(k2, _)| eq(*k2, *k))) {
        *removed = true;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct ScalarKeys;
    impl Keys for ScalarKeys {
        type Error = std::convert::Infallible;
        fn hash(&mut self, key: O) -> Result<u64, Self::Error> { Ok((unbx(key) % 5) as u64) }
        fn equal(&mut self, a: O, b: O) -> Result<bool, Self::Error> { Ok(a == b) }
    }

    #[test]
    fn bounded_extensions_match_complete_differences_across_collisions_and_shared_branches() {
        unsafe {
            let empty = alloc_ctor(0, 1, 0);
            ctor_set(empty, 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
            let mut maps = vec![empty];
            for mask in 1..32 {
                inc(empty);
                let mut root = empty;
                for i in 0..25 {
                    if mask & (1 << (i % 5)) != 0 {
                        root = phm_insert(&mut ScalarKeys, root, (i % 5) as u64, 1, bx(i), bx(i + 1)).unwrap();
                    }
                }
                maps.push(root);
                inc(root);
                maps.push(phm_insert(&mut ScalarKeys, root, 0, 1, bx(0), bx(mask + 100)).unwrap());
            }
            // Erasing can leave a reference to an empty node behind.
            let empty_ref = alloc_ctor(1, 1, 0);
            inc(empty);
            ctor_set(empty_ref, 0, empty);
            let mut entries = [bx(2); 32];
            entries[0] = empty_ref;
            let empty_branch = alloc_ctor(0, 1, 0);
            ctor_set(empty_branch, 0, lean_rt::prims::array::mk_array(&entries));
            maps.push(empty_branch);

            for &old in &maps {
                for &new in &maps {
                    let mut full = Vec::new();
                    let mut removed = false;
                    phm_diff(Some(old), new, &|a, b| a == b, &mut full, &mut removed);
                    for limit in [1, 2, 10, usize::MAX] {
                        let mut bounded = 0;
                        let fits = phm_extension(old, new, &|a, b| a == b, limit, &mut bounded);
                        assert_eq!(fits, !removed && full.len() < limit);
                        if fits { assert_eq!(bounded, full.len()); }
                    }
                }
            }
            for root in maps { dec(root); }
        }
    }
}

