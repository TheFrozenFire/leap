//! Grind's persistent origin maps. Origin equality and hashing use its name, across all four constructors.
use super::*;
use super::super::phm::{self, Keys};

const INSERT: [&str; 2] = [
    "Lean.PersistentHashMap.insertAux._at_.Lean.PersistentHashMap.insert._at_.Lean.Meta.Grind.Theorems.insert._at_.Lean.Meta.Grind.ExtensionState.addEntry.spec_0.spec_1.spec_2._redArg",
    "Lean.PersistentHashMap.insertAux._at_.Lean.PersistentHashMap.insert._at_.Lean.Meta.Grind.Theorems.insert._at_.Lean.Meta.Grind.TheoremsArray.insert._at_._private.Lean.Meta.Tactic.Grind.Internalize.0.Lean.Meta.Grind.activateTheoremPatterns.spec_0.spec_0.spec_2.spec_5._redArg",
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

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    for name in INSERT { rt.over(name, insert, Own::Decl); }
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
}
