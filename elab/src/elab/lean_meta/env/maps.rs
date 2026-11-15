//! Name-keyed staged maps: imported hash buckets and a persistent map of local entries.
use super::*;
use lean_rt::name::{name_eq, name_hash};

const CONTAINS: &str = "Lean.SMap.contains._at_.Lean.isClass.spec_0";
const FIND: [&str; 2] = [
    "Lean.SMap.find?._at_.Lean.ScopedEnvExtension.ScopedEntries.insert.spec_0",
    "Lean.SMap.find?._at_.Lean.Compiler.LCNF.Simp.ConstantFold.applyFolders.spec_0",
];

unsafe fn imported(map: O, key: O, hash: u64) -> Option<O> {
    unsafe {
        let buckets = ctor_get(map, 1);
        let fold = hash ^ (hash >> 32);
        let index = ((fold ^ (fold >> 16)) as usize) & (array_size(buckets) - 1);
        let mut list = array_get(buckets, index);
        while !is_scalar(list) {
            if name_eq(ctor_get(list, 0), key) { return Some(ctor_get(list, 1)); }
            list = ctor_get(list, 2);
        }
        None
    }
}

unsafe fn local(map: O, key: O, hash: u64) -> Option<O> {
    unsafe {
        super::super::phm::phm_find(map, hash, |other| Ok::<_, std::convert::Infallible>(name_eq(key, other)))
            .unwrap().map(|(_, value)| value)
    }
}

fn find<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    unsafe {
        let (map, key) = (a[a.len() - 2] as O, a[a.len() - 1] as O);
        let hash = name_hash(key);
        let value = if *ctor_scalar(map, 2, 0) != 0 {
            imported(ctor_get(map, 0), key, hash)
        } else {
            local(ctor_get(map, 1), key, hash).or_else(|| imported(ctor_get(map, 0), key, hash))
        };
        Ok(value.map_or(bx(0), |value| { inc(value); some(value) }) as u64)
    }
}

fn contains<C: Core, const BOXED: bool>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    unsafe {
        let (map, key) = (a[a.len() - 2] as O, a[a.len() - 1] as O);
        let hash = name_hash(key);
        let found = imported(ctor_get(map, 0), key, hash).is_some()
            || (*ctor_scalar(map, 2, 0) == 0 && local(ctor_get(map, 1), key, hash).is_some());
        Ok(if BOXED { bx(found as usize) as u64 } else { found as u64 })
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    for suffix in ["", "._redArg"] {
        for name in FIND { rt.over(&format!("{name}{suffix}"), find, Own::Borrow); }
        rt.over(&format!("{CONTAINS}{suffix}"), contains::<C, false>, Own::Borrow);
        for name in FIND { rt.over(&format!("{name}{suffix}._boxed"), find, Own::Borrow); }
        rt.over(&format!("{CONTAINS}{suffix}._boxed"), contains::<C, true>, Own::Borrow);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super::phm::{Keys, phm_insert};

    struct Names;
    impl Keys for Names {
        type Error = std::convert::Infallible;
        fn hash(&mut self, key: O) -> Result<u64, Self::Error> { Ok(unsafe { name_hash(key) }) }
        fn equal(&mut self, a: O, b: O) -> Result<bool, Self::Error> { Ok(unsafe { name_eq(a, b) }) }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn staged_name_maps_match_lean_with_shadowing_collisions_and_both_stages() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let names: Vec<_> = (0..128).map(|i| lean_rt::images::mk_name(&format!("keys.κ{i}"))).collect();
            unsafe {
                let mut buckets = vec![bx(0); 16];
                for (i, &key) in names.iter().enumerate().take(96) {
                    let hash = name_hash(key);
                    let fold = hash ^ (hash >> 32);
                    let index = ((fold ^ (fold >> 16)) as usize) & 15;
                    inc(key);
                    buckets[index] = mk(1, &[key, bx(i), buckets[index]], 0);
                }
                let imported = mk(0, &[bx(96), lean_rt::prims::array::mk_array(&buckets)], 0);
                let mut local = mk(0, &[lean_rt::prims::array::mk_array(&[bx(2); 32])], 0);
                for (i, &key) in names.iter().enumerate().take(112).skip(64) {
                    inc(key);
                    local = phm_insert(&mut Names, local, name_hash(key), 1, key, bx(i + 200)).unwrap();
                }
                for stage in [false, true] {
                    inc(imported); inc(local);
                    let map = mk(0, &[imported, local], 1);
                    *ctor_scalar(map, 2, 0) = stage as u8;
                    for suffix in ["", "._redArg", "._boxed", "._redArg._boxed"] {
                        for (name, contains_) in FIND.into_iter().map(|n| (n, false)).chain([(CONTAINS, true)]) {
                            let f = super::super::super::fun(rt, &format!("{name}{suffix}"));
                            rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                            rt.fns[f as usize].host = false;
                            for &key in &names {
                                let mut args = vec![map as u64, key as u64];
                                if !suffix.starts_with("._redArg") { args.insert(0, bx(0) as u64); }
                                // Calling the IR directly consumes the boxed wrappers' arguments.
                                for (p, &arg) in rt.fns[f as usize].head.as_ref().unwrap().params.iter().zip(&args) {
                                    if p.ty.is_obj() && !p.borrow { inc(arg as O); }
                                }
                                let expected = rt.call_ir(f, &args).unwrap() as O;
                                let actual = if contains_ {
                                    if suffix.ends_with("._boxed") { contains::<Native, true>(rt, &args) }
                                    else { contains::<Native, false>(rt, &args) }
                                } else { find(rt, &args) }.unwrap() as O;
                                if contains_ || is_scalar(expected) { assert_eq!(actual, expected); }
                                else { assert!(!is_scalar(actual)); assert_eq!(ctor_get(actual, 0), ctor_get(expected, 0)); }
                                if !contains_ || suffix.ends_with("._boxed") { dec(expected); dec(actual); }
                            }
                        }
                    }
                    dec(map);
                }
                dec(imported); dec(local);
            }
            for key in names { dec(key); }
        }).unwrap().join().unwrap();
    }
}
