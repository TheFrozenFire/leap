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
            if name_eq(Ref::from_raw(ctor_get(list, 0)), Ref::from_raw(key)) { return Some(ctor_get(list, 1)); }
            list = ctor_get(list, 2);
        }
        None
    }
}

unsafe fn local(map: O, key: O, hash: u64) -> Option<O> {
    unsafe {
        let key = Ref::from_raw(key);
        super::super::phm::phm_find::<Any, Any, _>(unsafe { Ref::from_raw(map).cast() }, hash, |other| Ok::<_, std::convert::Infallible>(name_eq(key, other)))
            .unwrap().map(|(_, value)| value.raw())
    }
}

unsafe fn lookup(map: O, key: O) -> Option<O> {
    unsafe {
        let hash = name_hash(Ref::from_raw(key));
        if *ctor_scalar(map, 2, 0) != 0 {
            imported(ctor_get(map, 0), key, hash)
        } else {
            local(ctor_get(map, 1), key, hash).or_else(|| imported(ctor_get(map, 0), key, hash))
        }
    }
}

/// Lean's class queries read the state of this environment, including local extension versions: `f` of the entry for
/// `name` in map `map` (0: classes, 1: out-level parameters) of the class extension's state in `env` (both borrowed).
fn class_entry<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O, map: usize, f: impl FnOnce(Option<O>) -> u64) -> R<u64> {
    let checked = super::Env::of(crate::elab::lean_meta::boundary::lent(env))?;
    if !checked.engine() {
        return rt.fallback(&[env as u64, name as u64]);
    }
    let p = if let Some(p) = rt.host.exts.class_extension { p } else {
        let f = rt.find_str("Lean.classExtension").expect("class extension");
        let p = rt.call(f, &[])? as O;
        rt.host.exts.class_extension = Some(p);
        p
    };
    let mode = unsafe { ctor_get(ctor_get(p, 0), 2) };
    let lent = crate::elab::lean_meta::boundary::lent;
    let s = State::from(super::simple_state_of(rt, lent(p), super::Env::of(lent(env))?, lent(mode))?);
    let value = unsafe { lookup(ctor_get(s.0, map), name) };
    Ok(f(value))
}

/// An entry's positions, an `Option`.
fn positions(value: Option<O>) -> u64 {
    value.map_or(bx(0), |value| { inc(value); some(value) }) as u64
}

/// Whether an entry has out-parameters.
fn has_out(value: Option<O>) -> bool {
    value.is_some_and(|value| unsafe { array_size(value) != 0 })
}

lean_rt::prim! {
    /// `isClass (env) (n : @&)`.
    fn is_class[C: Core](rt: H<C>, env: Obj, name: Ref) -> bool {
        Ok(class_entry(rt, env.borrow().raw(), name.raw(), 0, |v| v.is_some() as u64)? != 0)
    }
}
lean_rt::prim! {
    fn is_class_boxed[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        owned(class_entry(rt, env.borrow().raw(), name.borrow().raw(), 0, |v| bx(v.is_some() as usize) as u64))
    }
}
lean_rt::prim! {
    /// `getOutParamPositions? (env) (n : @&)`.
    fn out_params[C: Core](rt: H<C>, env: Obj, name: Ref) -> Obj {
        owned(class_entry(rt, env.borrow().raw(), name.raw(), 0, positions))
    }
}
lean_rt::prim! {
    /// `getOutLevelParamPositions? (env) (n : @&)`.
    fn out_level_params[C: Core](rt: H<C>, env: Obj, name: Ref) -> Obj {
        owned(class_entry(rt, env.borrow().raw(), name.raw(), 1, positions))
    }
}
lean_rt::prim! {
    /// `hasOutParams (env) (n : @&)`.
    fn has_out_params[C: Core](rt: H<C>, env: Obj, name: Ref) -> bool {
        Ok(class_entry(rt, env.borrow().raw(), name.raw(), 0, |v| has_out(v) as u64)? != 0)
    }
}
lean_rt::prim! {
    fn has_out_params_boxed[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        owned(class_entry(rt, env.borrow().raw(), name.borrow().raw(), 0, |v| bx(has_out(v) as usize) as u64))
    }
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
        let hash = name_hash(Ref::from_raw(key));
        let found = imported(ctor_get(map, 0), key, hash).is_some()
            || (*ctor_scalar(map, 2, 0) == 0 && local(ctor_get(map, 1), key, hash).is_some());
        Ok(if BOXED { bx(found as usize) as u64 } else { found as u64 })
    }
}

lean_rt::prim! {
    /// `getAliases (env) (a : @&) (skipProtected)`.
    fn get_aliases[C: Core](rt: H<C>, _env: Obj, name: Ref, skip_protected: u8) -> Obj {
        Ok(aliases(rt, name.raw(), skip_protected & 1 != 0))
    }
}
lean_rt::prim! {
    fn get_aliases_boxed[C: Core](rt: H<C>, _env: Obj, name: Obj, skip_protected: Obj) -> Obj {
        Ok(aliases(rt, name.borrow().raw(), skip_protected.borrow().unbox() != 0))
    }
}

/// The aliases of `name` (borrowed), a `List Name`.
fn aliases<C: Core>(rt: &mut Rt<H<C>>, name: O, skip_protected: bool) -> Obj {
    let key = super::native_name(&mut rt.host, name);
    let targets: Vec<crate::name::Name> = {
        let info = rt.elab().m.info();
        info.alias_targets(key).into_iter().filter(|t| !skip_protected || !info.protected.contains(t)).collect()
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
    unsafe { Obj::from_raw(list) }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Lean.isClass", is_class::<C>());
    rt.over_typed("Lean.isClass._boxed", is_class_boxed::<C>());
    rt.over_typed("Lean.getOutParamPositions?", out_params::<C>());
    rt.over_typed("Lean.getOutLevelParamPositions?", out_level_params::<C>());
    rt.over_typed("Lean.hasOutParams", has_out_params::<C>());
    rt.over_typed("Lean.hasOutParams._boxed", has_out_params_boxed::<C>());
    rt.over_typed("Lean.getAliases", get_aliases::<C>());
    rt.over_typed("Lean.getAliases._boxed", get_aliases_boxed::<C>());
    // `find` and `contains` serve each variant's arity.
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
    impl Keys<Any> for Names {
        type Error = std::convert::Infallible;
        fn hash(&mut self, key: Ref) -> Result<u64, Self::Error> { Ok(name_hash(key)) }
        fn equal(&mut self, a: Ref, b: Ref) -> Result<bool, Self::Error> { Ok(name_eq(a, b)) }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn class_queries_follow_saved_extension_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let initial_root = super::super::environment(rt, Name::ANON).unwrap();
            let initial = initial_root.0;
            let extension = rt.find_str("Lean.classExtension").unwrap();
            let p = rt.call(extension, &[]).unwrap() as O;
            let ext = unsafe { ctor_get(p, 0) };
            let base = super::super::state(rt, crate::elab::lean_meta::boundary::lent(ext), 0).unwrap();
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
                let mut states = ExtensionStates::default();
                states.insert(super::super::ext_idx(crate::elab::lean_meta::boundary::lent(ext)), updated);
                let version = rt.host.exts.push_version(states, 0);
                unsafe {
                    let kernel = copy_ctor(ctor_get(ctor_get(initial, 0), 0));
                    dec(ctor_get(kernel, 3)); ctor_set(kernel, 3, version.into_raw());
                    inc(kernel); inc(kernel);
                    let env = copy_ctor(initial);
                    dec(ctor_get(env, 0)); ctor_set(env, 0, mk(0, &[kernel, kernel], 0));
                    dec(ctor_get(env, 2)); ctor_set(env, 2, completed_task(kernel, rt.tasks.owner_id()));
                    branches.push(env);
                }
            }
            let queries: [(&str, lean_rt::typed::Typed<H<Native>>); 6] = [
                ("Lean.isClass", is_class::<Native>()),
                ("Lean.isClass._boxed", is_class_boxed::<Native>()),
                ("Lean.getOutParamPositions?", out_params::<Native>()),
                ("Lean.getOutLevelParamPositions?", out_level_params::<Native>()),
                ("Lean.hasOutParams", has_out_params::<Native>()),
                ("Lean.hasOutParams._boxed", has_out_params_boxed::<Native>()),
            ];
            let names = [name, lean_rt::images::mk_name("Inhabited"), lean_rt::images::mk_name("ClassTest.absent")];
            for (query, native) in queries {
                let f = super::super::super::fun(rt, query);
                rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                rt.fns[f as usize].host = false;
                for source in [initial, branches[0], branches[1], branches[0], initial] {
                    for n in names {
                        let args = [source as u64, n as u64];
                        rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                        rt.fns[f as usize].host = false;
                        let expected = rt.call_borrowing(f, &args).unwrap();
                        rt.fns[f as usize].kind = lean_rt::interp::Kind::Prim(native.imp, Own::Typed(native.sig));
                        rt.fns[f as usize].host = true;
                        let actual = rt.call_borrowing(f, &args).unwrap();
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
            rt.host.set_test_elab(std::ptr::null_mut());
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
                    let hash = name_hash(Ref::from_raw(key));
                    let fold = hash ^ (hash >> 32);
                    let index = ((fold ^ (fold >> 16)) as usize) & 15;
                    inc(key);
                    buckets[index] = mk(1, &[key, bx(i), buckets[index]], 0);
                }
                let imported = mk(0, &[bx(96), lean_rt::prims::array::mk_array(&buckets)], 0);
                let mut local = mk(0, &[lean_rt::prims::array::mk_array(&[bx(2); 32])], 0);
                for (i, &key) in names.iter().enumerate().take(112).skip(64) {
                    inc(key);
                    local = phm_insert::<Any, Any, _>(&mut Names, Obj::from_raw(local).cast(), name_hash(Ref::from_raw(key)), 1, Obj::from_raw(key), Obj::scalar(i + 200)).map(Obj::into_raw).unwrap();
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
