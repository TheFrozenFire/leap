//! Grind's persistent origin maps. Origin equality and hashing use its name, across all four constructors.
use super::*;
use super::super::phm::{self, Keys};

const INSERT: [&str; 2] = [
    "Lean.PersistentHashMap.insertAux._at_.Lean.PersistentHashMap.insert._at_.Lean.Meta.Grind.Theorems.insert._at_.Lean.Meta.Grind.ExtensionState.addEntry.spec_0.spec_1.spec_2._redArg",
    "Lean.PersistentHashMap.insertAux._at_.Lean.PersistentHashMap.insert._at_.Lean.Meta.Grind.Theorems.insert._at_.Lean.Meta.Grind.TheoremsArray.insert._at_._private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.activateTheoremPatterns.spec_0.spec_0.spec_2.spec_5._redArg",
];

const THEOREMS_INSERT: [&str; 2] = [
    "Lean.Meta.Grind.Theorems.insert._at_.Lean.Meta.Grind.ExtensionState.addEntry.spec_0",
    "Lean.Meta.Grind.Theorems.insert._at_.Lean.Meta.Grind.TheoremsArray.insert._at_._private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.activateTheoremPatterns.spec_0.spec_0",
];

struct Origins;
impl Keys for Origins {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: O) -> Result<u64, Self::Error> {
        Ok(unsafe { lean_rt::name::name_hash(ctor_get(key, 0)) })
    }
    fn equal(&mut self, key: O, other: O) -> Result<bool, Self::Error> {
        Ok(unsafe { lean_rt::name::name_eq(ctor_get(key, 0), ctor_get(other, 0)) })
    }
}

fn insert<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let result = unsafe { phm::phm_insert(&mut Origins, a[0] as O, a[1], a[2], a[3] as O, a[4] as O) };
    Ok(result.unwrap() as u64)
}

struct Names;
impl Keys for Names {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: O) -> Result<u64, Self::Error> { Ok(unsafe { lean_rt::name::name_hash(key) }) }
    fn equal(&mut self, key: O, other: O) -> Result<bool, Self::Error> {
        Ok(unsafe { lean_rt::name::name_eq(key, other) })
    }
}

/// `Theorems.insert` for Lean's E-matching theorem instance: consume its first symbol, restore its
/// origin, and prepend it to both indexes. Map shapes and list order follow the persistent-map API.
fn theorem_insert<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if a.len() != 2 { return rt.fallback(a); }
    unsafe {
        let (state, theorem) = (a[0] as O, a[1] as O);
        let symbols = ctor_get(theorem, 4);
        if is_scalar(symbols) { return rt.fallback(a); }
        let symbol = ctor_get(symbols, 0);
        if is_scalar(symbol) || tag(symbol) != 2 { return rt.fallback(a); }
        let name = ctor_get(symbol, 0);
        let theorem = copy_ctor(theorem);
        dec(ctor_get(theorem, 4));
        let tail = ctor_get(symbols, 1); inc(tail); ctor_set(theorem, 4, tail);
        let origin = ctor_get(theorem, 5);
        let [smap, origins, erased, omap] = std::array::from_fn(|i| ctor_get(state, i));
        let hash = Names.hash(name).unwrap();
        let origin_hash = Origins.hash(origin).unwrap();
        let old = phm::phm_find(smap, hash, |k| Names.equal(name, k)).unwrap().map_or(bx(0), |(_, v)| v);
        let old_origin = phm::phm_find(omap, origin_hash, |k| Origins.equal(origin, k)).unwrap().map_or(bx(0), |(_, v)| v);
        let cons = |list| {
            inc(theorem); inc(list);
            let next = alloc_ctor(1, 2, 0);
            ctor_set(next, 0, theorem); ctor_set(next, 1, list);
            next
        };
        for o in [smap, origins, erased, omap] { inc(o); }
        inc(origin);
        let origins = phm::phm_insert(&mut Origins, origins, origin_hash, 1, origin, bx(0)).unwrap();
        let erased = phm::phm_erase(&mut Origins, erased, origin_hash, origin).unwrap();
        inc(name);
        let smap = phm::phm_insert(&mut Names, smap, hash, 1, name, cons(old)).unwrap();
        inc(origin);
        let omap = phm::phm_insert(&mut Origins, omap, origin_hash, 1, origin, cons(old_origin)).unwrap();
        dec(theorem);
        let result = alloc_ctor(0, 4, 0);
        for (i, o) in [smap, origins, erased, omap].into_iter().enumerate() { ctor_set(result, i, o); }
        Ok(result as u64)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    for name in INSERT { rt.over(name, insert, Own::Decl); }
    for name in THEOREMS_INSERT { rt.over(name, theorem_insert, Own::Borrow); }
}

#[cfg(test)]
mod tests {
    use super::*;

    unsafe fn same(a: O, b: O) -> bool {
        unsafe {
            if a == b { return true; }
            if is_scalar(a) || is_scalar(b) || tag(a) != tag(b) { return false; }
            if tag(a) == ARRAY {
                array_size(a) == array_size(b) && (0..array_size(a)).all(|i| same(array_get(a, i), array_get(b, i)))
            } else {
                assert!(tag(a) <= MAX_CTOR_TAG);
                ctor_num_objs(a) == ctor_num_objs(b) && (0..ctor_num_objs(a)).all(|i| same(ctor_get(a, i), ctor_get(b, i)))
            }
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn origin_maps_preserve_lean_shape_replacement_and_shared_branches() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let fs = INSERT.map(|name| super::super::super::fun(rt, name));
            for f in fs { rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir; rt.fns[f as usize].host = false; }
            for f in fs {
                let empty = || unsafe {
                    let o = alloc_ctor(0, 1, 0);
                    ctor_set(o, 0, lean_rt::prims::array::mk_array(&[bx(2); 32]));
                    o
                };
                let (mut expected, mut actual) = (empty(), empty());
                let mut saved = Vec::new();
                for i in 0..640 {
                    let kind = (i % 4) as u8;
                    let name = lean_rt::images::mk_name(&format!("origin.key{}", (i * 23) % 193));
                    let key = unsafe {
                        let o = alloc_ctor(kind, if kind == 2 { 2 } else { 1 }, 0);
                        ctor_set(o, 0, name);
                        if kind == 2 { ctor_set(o, 1, bx(0)); }
                        o
                    };
                    let hash = Origins.hash(key).unwrap();
                    inc(key);
                    expected = rt.call_ir(f, &[expected as u64, hash, 1, key as u64, bx(i) as u64]).unwrap() as O;
                    actual = insert(rt, &[actual as u64, hash, 1, key as u64, bx(i) as u64]).unwrap() as O;
                    unsafe { assert!(same(expected, actual), "insertion {i}"); }
                    if i % 19 == 0 { inc(expected); inc(actual); saved.push((expected, actual)); }
                    for &(e, a) in &saved { unsafe { assert!(same(e, a)); } }
                }
                for (e, a) in saved { dec(e); dec(a); }
                dec(expected); dec(actual);
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn theorem_indexes_match_lean_with_erased_origins_reactivation_and_shared_branches() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let empty = || unsafe {
                let o = alloc_ctor(0, 1, 0);
                ctor_set(o, 0, lean_rt::prims::array::mk_array(&[bx(2); 32])); o
            };
            let origin = |i: usize| unsafe {
                let kind = (i % 4) as u8;
                let o = alloc_ctor(kind, if kind == 2 { 2 } else { 1 }, 0);
                ctor_set(o, 0, lean_rt::images::mk_name(&format!("theorem.key{}", i % 193)));
                if kind == 2 { ctor_set(o, 1, bx(0)); } o
            };
            for name in THEOREMS_INSERT {
                let f = super::super::super::fun(rt, name);
                assert_eq!(rt.arity(f), Some(2));
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
                let mut erased = empty();
                for i in 0..193 {
                    let k = origin(i);
                    erased = unsafe { phm::phm_insert(&mut Origins, erased, Origins.hash(k).unwrap(), 1, k, bx(0)) }.unwrap();
                }
                let initial = unsafe {
                    let s = alloc_ctor(0, 4, 0);
                    for (i, value) in [empty(), empty(), erased, empty()].into_iter().enumerate() { ctor_set(s, i, value); } s
                };
                inc(initial);
                let (mut expected, mut actual) = (initial, initial);
                let mut saved = Vec::new();
                for i in 0..386 {
                    let theorem = unsafe {
                        let head = alloc_ctor(2, 1, 0);
                        ctor_set(head, 0, lean_rt::images::mk_name(&format!("symbol.key{}", i % 37)));
                        let symbols = alloc_ctor(1, 2, 0);
                        ctor_set(symbols, 0, head); ctor_set(symbols, 1, bx(0));
                        let thm = alloc_ctor(0, 8, 1);
                        for j in 0..8 { ctor_set(thm, j, bx(0)); }
                        ctor_set(thm, 0, lean_rt::prims::array::mk_array(&[]));
                        ctor_set(thm, 4, symbols); ctor_set(thm, 5, origin(i));
                        *ctor_scalar(thm, 8, 0) = 0; thm
                    };
                    let before = expected;
                    expected = rt.call_borrowing(f, &[before as u64, theorem as u64]).unwrap() as O;
                    dec(before);
                    let before = actual;
                    actual = theorem_insert(rt, &[before as u64, theorem as u64]).unwrap() as O;
                    dec(before); dec(theorem);
                    unsafe { assert!(same(expected, actual), "{name}, insertion {i}"); }
                    if i % 23 == 0 { inc(expected); inc(actual); saved.push((expected, actual)); }
                    for &(a, b) in &saved { unsafe { assert!(same(a, b)); } }
                }
                for (a, b) in saved { dec(a); dec(b); }
                dec(expected); dec(actual);
            }
        }).unwrap().join().unwrap();
    }
}
