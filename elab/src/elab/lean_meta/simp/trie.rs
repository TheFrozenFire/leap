//! Lean's discrimination-trie insertion on runtime objects. Child keys retain Lean's order and each
//! value replaces the first equal value, as `DiscrTree.insertVal` does.
use super::H;
use super::super::owned;
use crate::core::Core;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;
use lean_rt::name::name_quick_cmp;

pub(in crate::elab::lean_meta) mod map;

const INSTANCE_INSERT: &str = "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.insertAux._at_.Lean.Meta.DiscrTree.insertKeyValue._at_.Lean.Meta.addInstanceEntry.spec_0.spec_0";

const INSERT: &str = "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.insertAux._at_.Lean.Meta.DiscrTree.insertKeyValue._at_.Lean.Meta.SimpTheorems.addSimpTheorem.spec_0.spec_0";

trait Value {
    fn eq<C: Core>(rt: &mut Rt<H<C>>, a: O, b: O) -> R<bool>;
}

struct SimpTheorem;
struct Simproc;
struct InstanceEntry;

impl Value for SimpTheorem {
    fn eq<C: Core>(rt: &mut Rt<H<C>>, a: O, b: O) -> R<bool> {
        unsafe { super::super::terms::eq(rt, unsafe { Ref::from_raw(ctor_get(a, 2)).cast() }, unsafe { Ref::from_raw(ctor_get(b, 2)).cast() }, false) }
    }
}

impl Value for Simproc {
    fn eq<C: Core>(_: &mut Rt<H<C>>, a: O, b: O) -> R<bool> {
        unsafe { Ok(lean_rt::name::name_eq(Ref::from_raw(ctor_get(ctor_get(a, 0), 0)), Ref::from_raw(ctor_get(ctor_get(b, 0), 0)))) }
    }
}

impl Value for InstanceEntry {
    fn eq<C: Core>(rt: &mut Rt<H<C>>, a: O, b: O) -> R<bool> {
        unsafe { super::super::terms::eq(rt, unsafe { Ref::from_raw(ctor_get(a, 1)).cast() }, unsafe { Ref::from_raw(ctor_get(b, 1)).cast() }, false) }
    }
}

fn nat_cmp(a: O, b: O) -> std::cmp::Ordering {
    unsafe {
        if is_scalar(a) && is_scalar(b) { return unbx(a).cmp(&unbx(b)); }
        let value = |o| if is_scalar(o) { num_bigint::BigInt::from(unbx(o)) } else { mpz_value(o) };
        value(a).cmp(&value(b))
    }
}

/// Lean's `DiscrTree.Key.lt`, including the name hash order and literal/arity tie breakers.
pub(in crate::elab::lean_meta) fn key_lt(a: O, b: O) -> bool {
    use std::cmp::Ordering::Equal;
    unsafe {
        let kind = |o| if is_scalar(o) { unbx(o) } else { tag(o) as usize };
        let (ta, tb) = (kind(a), kind(b));
        if ta != tb { return ta < tb; }
        match ta {
            2 => {
                let (a, b) = (ctor_get(a, 0), ctor_get(b, 0));
                if tag(a) != tag(b) { return tag(a) < tag(b); }
                let (x, y) = (ctor_get(a, 0), ctor_get(b, 0));
                if tag(a) == 0 { nat_cmp(x, y).is_lt() } else { str_bytes(x) < str_bytes(y) }
            }
            3 | 4 | 6 => {
                let cmp = name_quick_cmp(Ref::from_raw(ctor_get(a, 0)), Ref::from_raw(ctor_get(b, 0)));
                if cmp != Equal { return cmp.is_lt(); }
                let cmp = nat_cmp(ctor_get(a, 1), ctor_get(b, 1));
                if cmp != Equal || ta != 6 { return cmp.is_lt(); }
                nat_cmp(ctor_get(a, 2), ctor_get(b, 2)).is_lt()
            }
            _ => false,
        }
    }
}

pub(in crate::elab::lean_meta) fn key_lt_typed(a: Ref<lean_rt::views::DiscrKey>, b: Ref<lean_rt::views::DiscrKey>) -> bool {
    key_lt(a.raw(), b.raw())
}

lean_rt::prim! {
    /// `Array.binSearchAux` over a trie node's children `(as) (k) (lo) (hi)`.
    fn find_key[C: Core](rt: H<C>, children: Ref, k: Ref, lo: Obj, hi: Obj) -> Obj {
        owned(find_key_in(rt, &[children.raw() as u64, k.raw() as u64, lo.borrow().raw() as u64, hi.borrow().raw() as u64]))
    }
}

fn find_key_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if !is_scalar(a[2] as O) || !is_scalar(a[3] as O) { return rt.fallback(a); }
    unsafe {
        let key = ctor_get(a[1] as O, 0);
        let found = lean_rt::prims::array::bin_search(a[0] as O, unbx(a[2] as O), unbx(a[3] as O), |entry| {
            let other = ctor_get(entry, 0);
            if key_lt(other, key) { std::cmp::Ordering::Less }
            else if key_lt(key, other) { std::cmp::Ordering::Greater }
            else { std::cmp::Ordering::Equal }
        });
        match found {
            None => Ok(bx(0) as u64),
            Some(entry) => {
                inc(entry);
                let some = alloc_ctor(1, 1, 0);
                ctor_set(some, 0, entry);
                Ok(some as u64)
            }
        }
    }
}

/// Consume a two-field constructor, retaining its cell when exclusive.
unsafe fn split(o: O) -> (O, O, O) {
    unsafe {
        let (a, b) = (ctor_get(o, 0), ctor_get(o, 1));
        if is_exclusive(o) {
            ctor_set(o, 0, bx(0));
            ctor_set(o, 1, bx(0));
            (o, a, b)
        } else {
            inc(a);
            inc(b);
            dec(o);
            (bx(0), a, b)
        }
    }
}

unsafe fn join(cell: O, a: O, b: O) -> O {
    unsafe {
        let o = if is_scalar(cell) { alloc_ctor(0, 2, 0) } else { cell };
        ctor_set(o, 0, a);
        ctor_set(o, 1, b);
        o
    }
}

/// Single-value trie paths for immutable imported entries. A saved path is shared by the
/// discrimination trees of independent import folds. All updates retain Lean's copy-on-write behaviour.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct ImportedPaths {
    roots: rustc_hash::FxHashMap<(usize, usize), (usize, super::super::env::State)>,
}

impl ImportedPaths {
    pub(in crate::elab::lean_meta) fn release_unused(&mut self) {
        self.roots.retain(|_, (first, root)| {
            while unsafe { is_exclusive(root.0) } {
                // Other folds may still own a suffix, directly or through a shared child array or pair.
                // Release this prefix before testing whether the suffix has another reader.
                let children = unsafe { ctor_get(root.0, 1) };
                if unsafe { array_size(children) } == 0 { return false; }
                let child = unsafe { ctor_get(array_get(children, 0), 1) };
                *root = super::super::env::State::retain(child);
                *first += 1;
            }
            true
        });
    }

    fn create(&mut self, keys: O, value: O, start: usize) -> O {
        let end = unsafe { array_size(keys) };
        let start = start.min(end);
        let (first, root) = self.roots.entry((keys as usize, value as usize)).or_insert_with(|| {
            (end, super::super::env::State(leaf(value)))
        });
        if start < *first {
            inc(root.0);
            *root = super::super::env::State(prepend(keys, start, *first, root.0));
            *first = start;
        }
        let mut child = root.0;
        for _ in *first..start {
            // A cached path contains exactly one child at each level before the value.
            unsafe { child = ctor_get(array_get(ctor_get(child, 1), 0), 1); }
        }
        inc(child);
        child
    }
}

fn leaf(value: O) -> O {
    inc(value);
    unsafe { join(bx(0), lean_rt::prims::array::mk_array(&[value]), empty_array_literal()) }
}

/// Wrap an owned trie in the keys at `start..end` as Lean's `DiscrTree.createNodes` does.
fn prepend(keys: O, start: usize, end: usize, mut child: O) -> O {
    unsafe {
        for i in (start..end).rev() {
            let key = array_get(keys, i);
            inc(key);
            let pair = join(bx(0), key, child);
            child = join(bx(0), empty_array_literal(), lean_rt::prims::array::mk_array(&[pair]));
        }
    }
    child
}

fn create<C: Core>(rt: &mut Rt<H<C>>, keys: O, value: O, start: usize) -> O {
    if let Some(paths) = &mut rt.host.exts.imported_paths
        && unsafe { is_persistent(keys) && (is_scalar(value) || is_persistent(value)) }
    {
        return paths.create(keys, value, start);
    }
    prepend(keys, start, unsafe { array_size(keys) }, leaf(value))
}

fn insert<C: Core, V: Value>(rt: &mut Rt<H<C>>, keys: O, value: O, i: usize, node: O) -> R<O> {
    unsafe {
        let (cell, mut values, mut children) = split(node);
        if i >= array_size(keys) {
            let mut found = None;
            for j in 0..array_size(values) {
                let equal = V::eq(rt, value, array_get(values, j))?;
                if equal {
                    found = Some(j);
                    break;
                }
            }
            inc(value);
            values = lean_rt::prims::array::exclusive(values, usize::from(found.is_none()));
            if let Some(j) = found {
                dec(array_get(values, j));
                *array_data(values).add(j) = value;
            } else {
                let n = array_size(values);
                *array_data(values).add(n) = value;
                set_array_size(values, n + 1);
            }
        } else {
            let key = array_get(keys, i);
            let (mut lo, mut hi) = (0, array_size(children));
            let mut found = None;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let other = ctor_get(array_get(children, mid), 0);
                if key_lt(other, key) {
                    lo = mid + 1;
                } else if key_lt(key, other) {
                    hi = mid;
                } else {
                    found = Some(mid);
                    break;
                }
            }
            children = lean_rt::prims::array::exclusive(children, usize::from(found.is_none()));
            inc(key);
            if let Some(j) = found {
                let pair = array_get(children, j);
                *array_data(children).add(j) = bx(0);
                let (pair_cell, old_key, child) = split(pair);
                dec(old_key);
                let child = insert::<C, V>(rt, keys, value, i + 1, child)?;
                *array_data(children).add(j) = join(pair_cell, key, child);
            } else {
                let pair = join(bx(0), key, create(rt, keys, value, i + 1));
                let n = array_size(children);
                let data = array_data(children);
                std::ptr::copy(data.add(lo), data.add(lo + 1), n - lo);
                *data.add(lo) = pair;
                set_array_size(children, n + 1);
            }
        }
        Ok(join(cell, values, children))
    }
}

lean_rt::prim! {
    /// `insertAux (keys) (v) (i) (node)`, specialized to one value type.
    fn insert_aux[C: Core, V: Value](rt: H<C>, keys: Ref, value: Obj, i: Ref, node: Obj) -> Obj {
        let i = if i.is_scalar() { i.unbox() } else { usize::MAX };
        insert::<C, V>(rt, keys.raw(), value.borrow().raw(), i, node.into_raw()).map(|o| unsafe { Obj::from_raw(o) })
    }
}

lean_rt::prim! {
    fn key_lt_prim[C: Core](rt: H<C>, a: Ref, b: Ref) -> bool {
        Ok(key_lt(a.raw(), b.raw()))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed(INSTANCE_INSERT, insert_aux::<C, InstanceEntry>());
    rt.over_typed(INSERT, insert_aux::<C, SimpTheorem>());
    rt.over_typed("_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.insertAux._at_.Lean.Meta.DiscrTree.insertKeyValue._at_.Lean.Meta.Simp.Simprocs.addCore.spec_0.spec_0", insert_aux::<C, Simproc>());
    rt.over_typed("Array.binSearchAux._at_._private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchLoop.spec_0._redArg", find_key::<C>());
    rt.over_typed("Lean.Meta.DiscrTree.Key.lt", key_lt_prim::<C>());
    map::register(rt);
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::images::mk_name;

    pub(super) fn test_key(j: usize) -> O {
        unsafe {
            let t = j % 7;
            if matches!(t, 0 | 1 | 5) { return bx(t); }
            let key = alloc_ctor(t as u8, if t == 2 { 1 } else if t == 6 { 3 } else { 2 }, 0);
            if t == 2 {
                let literal = alloc_ctor((j % 2) as u8, 1, 0);
                ctor_set(literal, 0, if j % 2 == 0 { bx(j) } else { mk_string(&format!("lit{j}")) });
                ctor_set(key, 0, literal);
            } else {
                ctor_set(key, 0, mk_name(&format!("TrieTest.k{}", j % 5)));
                ctor_set(key, 1, bx(j % 3));
                if t == 6 { ctor_set(key, 2, bx(j % 4)); }
            }
            key
        }
    }

    pub(super) unsafe fn same(a: O, b: O) {
        unsafe {
            let (av, bv, ac, bc) = (ctor_get(a, 0), ctor_get(b, 0), ctor_get(a, 1), ctor_get(b, 1));
            assert_eq!(array_size(av), array_size(bv));
            for j in 0..array_size(av) { assert_eq!(array_get(av, j), array_get(bv, j)); }
            assert_eq!(array_size(ac), array_size(bc));
            for j in 0..array_size(ac) {
                let (a, b) = (array_get(ac, j), array_get(bc, j));
                assert_eq!(ctor_get(a, 0), ctor_get(b, 0));
                same(ctor_get(a, 1), ctor_get(b, 1));
            }
        }
    }

    #[test]
    fn imported_singleton_paths_share_suffixes_and_release_their_last_root() {
        use super::super::super::env::State;
        let keys = State(lean_rt::prims::array::mk_array(&[bx(1), bx(5), bx(0)]));
        let mut paths = ImportedPaths::default();
        let suffix = State(paths.create(keys.0, bx(7), 2));
        let whole = State(paths.create(keys.0, bx(7), 0));
        let leaf = State(paths.create(keys.0, bx(7), 3));
        let separate = State(paths.create(keys.0, bx(8), 0));
        unsafe {
            let only_child = |node| ctor_get(array_get(ctor_get(node, 1), 0), 1);
            assert_eq!(only_child(only_child(whole.0)), suffix.0);
            assert_eq!(only_child(suffix.0), leaf.0);
            assert_eq!(array_get(ctor_get(leaf.0, 0), 0), bx(7));
            assert_ne!(separate.0, whole.0);
        }
        drop(separate);
        paths.release_unused();
        assert_eq!(paths.roots.len(), 1);
        let pair = State::retain(unsafe { array_get(ctor_get(whole.0, 1), 0) });
        drop(whole);
        paths.release_unused();
        assert_eq!(paths.roots[&(keys.0 as usize, bx(7) as usize)].0, 1);
        let rebuilt = State(paths.create(keys.0, bx(7), 0));
        assert_eq!(unsafe { ctor_get(array_get(ctor_get(rebuilt.0, 1), 0), 1) }, unsafe { ctor_get(pair.0, 1) });
        drop((pair, rebuilt));
        paths.release_unused();
        assert_eq!(State(paths.create(keys.0, bx(7), 2)).0, suffix.0);
        drop(suffix);
        paths.release_unused();
        assert_eq!(State(paths.create(keys.0, bx(7), 3)).0, leaf.0);
        drop(leaf);
        paths.release_unused();
        assert!(paths.roots.is_empty());
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn simp_trie_insertion_equals_lean_including_replacement_and_shared_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut e = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut e);
            let rt = &mut layer.rt;
            let f = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == INSERT).expect("simp trie insertion") as u32;
            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[f as usize].host = false;
            let mut versions = Vec::new();
            let cmp = rt.find(mk_name("Lean.Meta.DiscrTree.Key.lt")).unwrap();
            rt.fns[cmp as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[cmp as usize].host = false;
            let name_lt = rt.find(mk_name("Lean.Name.quickLt")).unwrap();
            rt.fns[name_lt as usize].kind = lean_rt::interp::Kind::Ir;
            rt.fns[name_lt as usize].host = false;
            unsafe {
                let mut cases: Vec<_> = (0..35).map(test_key).collect();
                let big = alloc_ctor(2, 1, 0);
                let literal = alloc_ctor(0, 1, 0);
                ctor_set(literal, 0, alloc_mpz(num_bigint::BigInt::from(1u64) << 100));
                ctor_set(big, 0, literal);
                cases.push(big);
                for name in ["Order.a", "Order.b", "Order.a.x", "Order.b.x"] {
                    let key = alloc_ctor(4, 2, 0);
                    let name = mk_name(name);
                    // Exercise the structural tie breaker without relying on a natural hash collision.
                    *(ctor_scalar(name, 2, 0) as *mut u64) = 42;
                    ctor_set(key, 0, name);
                    ctor_set(key, 1, bx(0));
                    cases.push(key);
                }
                for &a in &cases {
                    for &b in &cases {
                        let expected = rt.call_borrowing(cmp, &[a as u64, b as u64]).unwrap() != 0;
                        assert_eq!(key_lt(a, b), expected);
                    }
                }
                let search = rt.fns.iter().position(|f| lean_rt::name::name_string(f.name) == "Array.binSearchAux._at_._private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.getMatchLoop.spec_0._redArg").unwrap() as u32;
                rt.fns[search as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[search as usize].host = false;
                cases.sort_by(|&a, &b| if key_lt(a, b) { std::cmp::Ordering::Less } else if key_lt(b, a) { std::cmp::Ordering::Greater } else { std::cmp::Ordering::Equal });
                let mut entries = Vec::new();
                for (i, &key) in cases.iter().enumerate() {
                    for j in 0..2 {
                        let entry = alloc_ctor(0, 2, 0);
                        inc(key); ctor_set(entry, 0, key); ctor_set(entry, 1, bx(i * 2 + j));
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
                            let actual = (find_key::<_>().imp)(rt, &args).unwrap() as O;
                            assert_eq!(is_scalar(actual), is_scalar(expected));
                            if !is_scalar(actual) { assert_eq!(ctor_get(actual, 0), ctor_get(expected, 0)); }
                            dec(actual); dec(expected);
                        }
                    }
                }
                dec(array);
                for entry in entries { dec(entry); }
                for k in cases { dec(k); }

                let mut expected = join(bx(0), lean_rt::prims::array::mk_array(&[]), lean_rt::prims::array::mk_array(&[]));
                let mut actual = join(bx(0), lean_rt::prims::array::mk_array(&[]), lean_rt::prims::array::mk_array(&[]));
                let mut keys = Vec::new();
                let mut values = Vec::new();
                for j in 0..35 {
                    let k = test_key(j);
                    keys.push(lean_rt::prims::array::mk_array(&[k, bx(if j % 2 == 0 { 0 } else { 5 })]));
                    let proof = alloc_ctor(4, 2, 8);
                    ctor_set(proof, 0, mk_name(&format!("TrieTest.p{}", j % 7)));
                    ctor_set(proof, 1, bx(0));
                    *(ctor_scalar(proof, 2, 0) as *mut u64) = 0;
                    let v = alloc_ctor(0, 5, 6);
                    for (k, x) in [bx(0), bx(0), proof, bx(j), bx(0)].into_iter().enumerate() { ctor_set(v, k, x); }
                    std::ptr::write_bytes(ctor_scalar(v, 5, 0), 0, 6);
                    values.push(v);
                }
                for j in 0..120 {
                    // Revisit keys with equal proofs and fresh theorem records: insertion must replace in place.
                    let key = keys[j % keys.len()];
                    let v = values[j % values.len()];
                    let value = alloc_ctor(0, 5, 6);
                    std::ptr::copy_nonoverlapping((v as *const u8).add(8), (value as *mut u8).add(8), 46);
                    for k in 0..5 { inc(ctor_get(value, k)); }
                    ctor_set(value, 3, bx(j));
                    inc(value);
                    expected = rt.call(f, &[key as u64, value as u64, bx(0) as u64, expected as u64]).unwrap() as O;
                    actual = (insert_aux::<_, SimpTheorem>().imp)(rt, &[key as u64, value as u64, bx(0) as u64, actual as u64]).unwrap() as O;
                    same(actual, expected);
                    if j % 7 == 0 {
                        inc(actual);
                        inc(expected);
                        versions.push((actual, expected));
                    }
                }
                // `BEq SimpTheorem` uses alpha equivalence of proofs, ignoring binder names and annotations.
                for (name, bi) in [("x", 0), ("y", 1)] {
                    let proof = alloc_ctor(6, 3, 9);
                    let body = ctor_get(values[0], 2);
                    inc(body);
                    inc(body);
                    ctor_set(proof, 0, mk_name(name));
                    ctor_set(proof, 1, body);
                    ctor_set(proof, 2, body);
                    *(ctor_scalar(proof, 3, 0) as *mut u64) = 0;
                    *ctor_scalar(proof, 3, 8) = bi;
                    let value = copy_ctor(values[0]);
                    dec(ctor_get(value, 2));
                    ctor_set(value, 2, proof);
                    inc(value);
                    expected = rt.call(f, &[keys[0] as u64, value as u64, bx(0) as u64, expected as u64]).unwrap() as O;
                    actual = (insert_aux::<_, SimpTheorem>().imp)(rt, &[keys[0] as u64, value as u64, bx(0) as u64, actual as u64]).unwrap() as O;
                    same(actual, expected);
                }
                for (a, b) in versions { same(a, b); dec(a); dec(b); }
                for k in keys { dec(k); }
                for v in values { dec(v); }
                dec(actual);
                dec(expected);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
