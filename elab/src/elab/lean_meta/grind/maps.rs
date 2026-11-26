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
impl Keys<Any> for Origins {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref) -> Result<u64, Self::Error> {
        Ok(lean_rt::name::name_hash(key.field(0)))
    }
    fn equal(&mut self, key: Ref, other: Ref) -> Result<bool, Self::Error> {
        Ok(lean_rt::name::name_eq(key.field(0), other.field(0)))
    }
}

lean_rt::prim! {
    fn insert[C: Core](rt: H<C>, node: Obj, hash: usize, depth: usize, key: Obj, value: Obj) -> Obj {
        let Ok(result) = phm::phm_insert::<Any, Any, _>(&mut Origins, unsafe { node.cast() }, hash as u64, depth as u64, key, value);
        Ok(result.erase())
    }
}

struct Names;
impl Keys<Any> for Names {
    type Error = std::convert::Infallible;
    fn hash(&mut self, key: Ref) -> Result<u64, Self::Error> { Ok(lean_rt::name::name_hash(key)) }
    fn equal(&mut self, key: Ref, other: Ref) -> Result<bool, Self::Error> {
        Ok(lean_rt::name::name_eq(key, other))
    }
}

lean_rt::prim! {
    /// `Theorems.insert` for Lean's E-matching theorem instance: consume its first symbol, restore its
    /// origin, and prepend it to both indexes. Map shapes and list order follow the persistent-map API.
    fn theorem_insert[C: Core](rt: H<C>, state: Obj, theorem: Obj) -> Obj {
        theorem_insert_in(rt, state.borrow().raw(), theorem.borrow().raw()).map(|o| unsafe { Obj::from_raw(o) })
    }
}

fn theorem_insert_in<C: Core>(rt: &mut Rt<H<C>>, state: O, theorem: O) -> R<O> {
    let a = &[state as u64, theorem as u64];
    unsafe {
        let symbols = ctor_get(theorem, 4);
        if is_scalar(symbols) { return rt.fallback(a).map(|o| o as O); }
        let symbol = ctor_get(symbols, 0);
        if is_scalar(symbol) || tag(symbol) != 2 { return rt.fallback(a).map(|o| o as O); }
        let name = ctor_get(symbol, 0);
        let theorem = copy_ctor(theorem);
        dec(ctor_get(theorem, 4));
        let tail = ctor_get(symbols, 1); inc(tail); ctor_set(theorem, 4, tail);
        let origin = ctor_get(theorem, 5);
        let [smap, origins, erased, omap] = std::array::from_fn(|i| ctor_get(state, i));
        let hash = Names.hash(Ref::from_raw(name)).unwrap();
        let origin_hash = Origins.hash(Ref::from_raw(origin)).unwrap();
        let old = phm::phm_find::<Any, Any, _>(unsafe { Ref::from_raw(smap).cast() }, hash, |k| Names.equal(Ref::from_raw(name), k.erase())).unwrap().map_or(bx(0), |(_, v)| v.raw());
        let old_origin = phm::phm_find::<Any, Any, _>(unsafe { Ref::from_raw(omap).cast() }, origin_hash, |k| Origins.equal(Ref::from_raw(origin), k.erase())).unwrap().map_or(bx(0), |(_, v)| v.raw());
        let cons = |list| {
            inc(theorem); inc(list);
            let next = alloc_ctor(1, 2, 0);
            ctor_set(next, 0, theorem); ctor_set(next, 1, list);
            next
        };
        for o in [smap, origins, erased, omap] { inc(o); }
        inc(origin);
        let origins = phm::phm_insert::<Any, Any, _>(&mut Origins, Obj::from_raw(origins).cast(), origin_hash, 1, Obj::from_raw(origin), Obj::from_raw(bx(0))).map(Obj::into_raw).unwrap();
        let erased = phm::phm_erase::<Any, Any, _>(&mut Origins, Obj::from_raw(erased).cast(), origin_hash, Ref::from_raw(origin)).map(Obj::into_raw).unwrap();
        inc(name);
        let smap = phm::phm_insert::<Any, Any, _>(&mut Names, Obj::from_raw(smap).cast(), hash, 1, Obj::from_raw(name), Obj::from_raw(cons(old))).map(Obj::into_raw).unwrap();
        inc(origin);
        let omap = phm::phm_insert::<Any, Any, _>(&mut Origins, Obj::from_raw(omap).cast(), origin_hash, 1, Obj::from_raw(origin), Obj::from_raw(cons(old_origin))).map(Obj::into_raw).unwrap();
        dec(theorem);
        let result = alloc_ctor(0, 4, 0);
        for (i, o) in [smap, origins, erased, omap].into_iter().enumerate() { ctor_set(result, i, o); }
        Ok(result)
    }
}

/// Imported theorem arrays are scanned in import order, including later entries shadowed by a
/// partially activated theorem reinserted into the first element.
fn retrieve<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    unsafe {
        let (states, name) = (a[a.len() - 2] as O, a[a.len() - 1] as O);
        let hash = Names.hash(Ref::from_raw(name)).unwrap();
        let mut result = Vec::new();
        let mut updated = states;
        inc(updated);
        for i in 0..array_size(states) {
            let state = array_get(states, i);
            let smap = ctor_get(state, 0);
            if let Some((_, list)) = phm::phm_find::<Any, Any, _>(unsafe { Ref::from_raw(smap).cast() }, hash, |key| Names.equal(Ref::from_raw(name), key.erase())).unwrap() {
                let mut list = list.raw();
                while !is_scalar(list) {
                    let thm = ctor_get(list, 0); inc(thm); result.push(thm);
                    list = ctor_get(list, 1);
                }
                inc(smap);
                let smap = phm::phm_erase::<Any, Any, _>(&mut Names, Obj::from_raw(smap).cast(), hash, Ref::from_raw(name)).map(Obj::into_raw).unwrap();
                let state = copy_ctor(state);
                dec(ctor_get(state, 0)); ctor_set(state, 0, smap);
                updated = lean_rt::prims::array::exclusive(updated, 0);
                dec(array_get(updated, i)); *array_data(updated).add(i) = state;
            }
        }
        if result.is_empty() { dec(updated); return Ok(bx(0) as u64); }
        let mut list = bx(0);
        for thm in result.into_iter().rev() {
            let cons = alloc_ctor(1, 2, 0);
            ctor_set(cons, 0, thm); ctor_set(cons, 1, list); list = cons;
        }
        let pair = alloc_ctor(0, 2, 0);
        ctor_set(pair, 0, list); ctor_set(pair, 1, updated);
        let some = alloc_ctor(1, 1, 0); ctor_set(some, 0, pair);
        Ok(some as u64)
    }
}

fn is_erased<C: Core, const BOXED: bool>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    unsafe {
        let (states, origin) = (a[a.len() - 2] as O, a[a.len() - 1] as O);
        let hash = Origins.hash(Ref::from_raw(origin)).unwrap();
        let found = (0..array_size(states)).any(|i| {
            phm::phm_find::<Any, Any, _>(unsafe { Ref::from_raw(ctor_get(array_get(states, i), 2)).cast() }, hash, |key| Origins.equal(Ref::from_raw(origin), key.erase())).unwrap().is_some()
        });
        Ok(if BOXED { bx(found as usize) as u64 } else { found as u64 })
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    for name in INSERT { rt.over_typed(name, insert::<C>()); }
    for name in THEOREMS_INSERT { rt.over_typed(name, theorem_insert::<C>()); }
    for suffix in ["", "._redArg"] {
        rt.over(&format!("Lean.Meta.Grind.TheoremsArray.retrieve?{suffix}"), retrieve, Own::Borrow);
        rt.over(&format!("Lean.Meta.Grind.TheoremsArray.isErased{suffix}"), is_erased::<C, false>, Own::Borrow);
        rt.over(&format!("Lean.Meta.Grind.TheoremsArray.isErased{suffix}._boxed"), is_erased::<C, true>, Own::Borrow);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn imported_theorem_arrays_match_lean_with_shadowing_erasure_and_shared_states() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let retrieve_fn = super::super::super::fun(rt, "Lean.Meta.Grind.TheoremsArray.retrieve?");
            let erased_fn = super::super::super::fun(rt, "Lean.Meta.Grind.TheoremsArray.isErased");
            for name in ["retrieve?", "isErased"] {
                for suffix in ["", "._redArg"] {
                    let f = super::super::super::fun(rt, &format!("Lean.Meta.Grind.TheoremsArray.{name}{suffix}"));
                    rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                    rt.fns[f as usize].host = false;
                }
            }
            unsafe {
                let empty = || {
                    let o = alloc_ctor(0, 1, 0);
                    ctor_set(o, 0, lean_rt::prims::array::mk_array(&[bx(2); 32])); o
                };
                let names: Vec<_> = (0..64).map(|i| lean_rt::images::mk_name(&format!("symbols.k{i}"))).collect();
                let origins: Vec<_> = names.iter().enumerate().map(|(i, &name)| {
                    let o = alloc_ctor((i % 4) as u8, if i % 4 == 2 { 2 } else { 1 }, 0);
                    inc(name); ctor_set(o, 0, name);
                    if i % 4 == 2 { ctor_set(o, 1, bx(0)); } o
                }).collect();
                let states: Vec<_> = (0..5).map(|branch| {
                    let (mut smap, mut erased) = (empty(), empty());
                    for (i, &name) in names.iter().enumerate().take(48) {
                        if i % 3 == branch % 3 { continue; }
                        let mut list = bx(0);
                        for value in [i, i + 64 * branch].into_iter().rev() {
                            let cons = alloc_ctor(1, 2, 0);
                            ctor_set(cons, 0, bx(value)); ctor_set(cons, 1, list); list = cons;
                        }
                        inc(name);
                        smap = phm::phm_insert::<Any, Any, _>(&mut Names, Obj::from_raw(smap).cast(), Names.hash(Ref::from_raw(name)).unwrap(), 1, Obj::from_raw(name), Obj::from_raw(list)).map(Obj::into_raw).unwrap();
                        if i % 5 == branch {
                            let origin = origins[i]; inc(origin);
                            erased = phm::phm_insert::<Any, Any, _>(&mut Origins, Obj::from_raw(erased).cast(), Origins.hash(Ref::from_raw(origin)).unwrap(), 1, Obj::from_raw(origin), Obj::from_raw(bx(0))).map(Obj::into_raw).unwrap();
                        }
                    }
                    let state = alloc_ctor(0, 4, 0);
                    for (i, field) in [smap, empty(), erased, empty()].into_iter().enumerate() { ctor_set(state, i, field); }
                    state
                }).collect();
                let states = lean_rt::prims::array::mk_array(&states);
                for (i, &name) in names.iter().enumerate() {
                    let args = [bx(0) as u64, states as u64, name as u64];
                    let expected = rt.call_borrowing(retrieve_fn, &args).unwrap() as O;
                    let actual = retrieve(rt, &args).unwrap() as O;
                    assert!(same(expected, actual), "retrieval {i}");
                    if !is_scalar(actual) {
                        let updated = ctor_get(ctor_get(actual, 0), 1);
                        let again = retrieve(rt, &[updated as u64, name as u64]).unwrap() as O;
                        assert_eq!(again, bx(0));
                    }
                    dec(expected); dec(actual);
                    let args = [bx(0) as u64, states as u64, origins[i] as u64];
                    let expected = rt.call_borrowing(erased_fn, &args).unwrap();
                    assert_eq!(is_erased::<_, false>(rt, &args).unwrap(), expected, "erasure {i}");
                    assert_eq!(is_erased::<_, true>(rt, &args).unwrap(), bx(expected as usize) as u64);
                }
                dec(states);
                for o in origins.into_iter().chain(names) { dec(o); }
            }
        }).unwrap().join().unwrap();
    }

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
                    let hash = Origins.hash(unsafe { Ref::from_raw(key) }).unwrap();
                    inc(key);
                    expected = rt.call_ir(f, &[expected as u64, hash, 1, key as u64, bx(i) as u64]).unwrap() as O;
                    actual = (insert::<Native>().imp)(rt, &[actual as u64, hash, 1, key as u64, bx(i) as u64]).unwrap() as O;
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
                    erased = unsafe { phm::phm_insert::<Any, Any, _>(&mut Origins, Obj::from_raw(erased).cast(), Origins.hash(Ref::from_raw(k)).unwrap(), 1, Obj::from_raw(k), Obj::from_raw(bx(0))).map(Obj::into_raw) }.unwrap();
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
                    actual = (theorem_insert::<Native>().imp)(rt, &[before as u64, theorem as u64]).unwrap() as O;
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
