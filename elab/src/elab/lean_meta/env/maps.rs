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

unsafe fn lookup(map: O, key: O) -> Option<O> {
    unsafe {
        let hash = name_hash(key);
        if *ctor_scalar(map, 2, 0) != 0 {
            imported(ctor_get(map, 0), key, hash)
        } else {
            local(ctor_get(map, 1), key, hash).or_else(|| imported(ctor_get(map, 0), key, hash))
        }
    }
}

/// Lean's class queries read the state of this environment, including local extension versions.
fn class_query<C: Core, const QUERY: u8, const BOXED: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let p = if let Some(p) = rt.host.exts.class_extension { p } else {
        let f = rt.find_str("Lean.classExtension").expect("class extension");
        let p = rt.call(f, &[])? as O;
        rt.host.exts.class_extension = Some(p);
        p
    };
    let mode = unsafe { ctor_get(ctor_get(p, 0), 2) };
    let s = State(super::simple_state(rt, &[bx(0) as u64, p as u64, a[0], mode as u64, bx(0) as u64])? as O);
    let map = unsafe { ctor_get(s.0, usize::from(QUERY == 2)) };
    let value = unsafe { lookup(map, a[1] as O) };
    if QUERY == 1 || QUERY == 2 {
        return Ok(value.map_or(bx(0), |value| { inc(value); some(value) }) as u64);
    }
    let result = value.is_some_and(|value| QUERY == 0 || unsafe { array_size(value) != 0 });
    Ok(if BOXED { bx(result as usize) as u64 } else { result as u64 })
}

fn find<C: Core>(_: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    unsafe {
        let (map, key) = (a[a.len() - 2] as O, a[a.len() - 1] as O);
        let value = lookup(map, key);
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

fn get_aliases<C: Core, const BOXED: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let skip_protected = if BOXED { unbx(a[2] as O) != 0 } else { (a[2] & 1) != 0 };
    let key = super::native_name(&mut rt.host, a[1] as O);
    let targets: Vec<crate::name::Name> = {
        let info = rt.host.elab().m.info();
        match info.aliases.get(&key) {
            Some(es) => es
                .iter()
                .copied()
                .filter(|t| !skip_protected || !info.protected.contains(t))
                .collect(),
            None => Vec::new(),
        }
    };
    let mut list = bx(0);
    for t in targets.into_iter().rev() {
        let head = super::super::syntax::lean_name(&mut rt.host, t);
        let cell = unsafe { alloc_ctor(1, 2, 0) };
        unsafe {
            ctor_set(cell, 0, head);
            ctor_set(cell, 1, list);
        }
        list = cell;
    }
    Ok(list as u64)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("Lean.isClass", class_query::<C, 0, false>, Own::Borrow);
    rt.over("Lean.isClass._boxed", class_query::<C, 0, true>, Own::Borrow);
    rt.over("Lean.getOutParamPositions?", class_query::<C, 1, false>, Own::Borrow);
    rt.over("Lean.getOutLevelParamPositions?", class_query::<C, 2, false>, Own::Borrow);
    rt.over("Lean.hasOutParams", class_query::<C, 3, false>, Own::Borrow);
    rt.over("Lean.hasOutParams._boxed", class_query::<C, 3, true>, Own::Borrow);
    rt.over("Lean.getAliases", get_aliases::<C, false>, Own::Borrow);
    rt.over("Lean.getAliases._boxed", get_aliases::<C, true>, Own::Borrow);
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
    fn class_queries_follow_saved_extension_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let initial_root = super::super::environment(rt, Name::ANON).unwrap();
            let initial = initial_root.0;
            let extension = rt.find_str("Lean.classExtension").unwrap();
            let p = rt.call(extension, &[]).unwrap() as O;
            let ext = unsafe { ctor_get(p, 0) };
            let base = super::super::state(rt, ext, 0).unwrap();
            let payload = unsafe { ctor_get(base.0, 1) };
            let add = super::super::super::fun(rt, "Lean.ClassState.addEntry");
            let name = lean_rt::images::mk_name("ClassTest.C");
            let mut branches = Vec::new();
            for out_params in [vec![], vec![bx(0), bx(2)]] {
                inc(name);
                let entry = mk(0, &[name, lean_rt::prims::array::mk_array(&out_params), lean_rt::prims::array::mk_array(&[bx(1)])], 0);
                let value = rt.call_borrowing(add, &[unsafe { ctor_get(payload, 1) } as u64, entry as u64]).unwrap() as O;
                dec(entry);
                let (imported, entries) = unsafe { (ctor_get(base.0, 0), ctor_get(payload, 0)) };
                inc(imported); inc(entries);
                let updated = State(mk(0, &[imported, mk(0, &[entries, value], 0)], 0));
                let mut states = im::HashMap::new();
                states.insert(super::super::ext_idx(ext), updated);
                let version = rt.host.exts.push_version(states, 0);
                unsafe {
                    let kernel = copy_ctor(ctor_get(ctor_get(initial, 0), 0));
                    dec(ctor_get(kernel, 3)); ctor_set(kernel, 3, version);
                    inc(kernel); inc(kernel);
                    let env = copy_ctor(initial);
                    dec(ctor_get(env, 0)); ctor_set(env, 0, mk(0, &[kernel, kernel], 0));
                    dec(ctor_get(env, 2)); ctor_set(env, 2, alloc_cell(TASK, kernel, bx(0)));
                    branches.push(env);
                }
            }
            let queries: [(&str, Prim<H<Native>>); 6] = [
                ("Lean.isClass", class_query::<Native, 0, false>),
                ("Lean.isClass._boxed", class_query::<Native, 0, true>),
                ("Lean.getOutParamPositions?", class_query::<Native, 1, false>),
                ("Lean.getOutLevelParamPositions?", class_query::<Native, 2, false>),
                ("Lean.hasOutParams", class_query::<Native, 3, false>),
                ("Lean.hasOutParams._boxed", class_query::<Native, 3, true>),
            ];
            let names = [name, lean_rt::images::mk_name("Inhabited"), lean_rt::images::mk_name("ClassTest.absent")];
            for (query, native) in queries {
                let f = super::super::super::fun(rt, query);
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
                for source in [initial, branches[0], branches[1], branches[0], initial] {
                    for n in names {
                        let args = [source as u64, n as u64];
                        let expected = rt.call_borrowing(f, &args).unwrap();
                        let actual = native(rt, &args).unwrap();
                        if query.ends_with('?') {
                            assert_eq!(is_scalar(actual as O), is_scalar(expected as O), "{query}");
                            if is_scalar(expected as O) { assert_eq!(actual, expected); } else { unsafe {
                                let (a, e) = (ctor_get(actual as O, 0), ctor_get(expected as O, 0));
                                assert_eq!(array_size(a), array_size(e));
                                for i in 0..array_size(a) { assert_eq!(array_get(a, i), array_get(e, i)); }
                            }}
                            dec(actual as O); dec(expected as O);
                        } else { assert_eq!(actual, expected, "{query}"); }
                    }
                }
            }
            for branch in branches { dec(branch); }
            for name in names { dec(name); }
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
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
