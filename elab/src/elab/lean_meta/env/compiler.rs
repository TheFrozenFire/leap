//! LCNF declaration/signature lookup, in `findExtEntry?`'s IR, exported, local order.
use super::*;

struct Index {
    array: O,
    names: FxHashMap<NameKey, O>,
}

impl Drop for Index {
    fn drop(&mut self) { dec(self.array); }
}

/// Imported entry arrays are immutable. Retaining them also makes their addresses stable cache keys.
#[derive(Default)]
pub(super) struct Entries(FxHashMap<(usize, bool), Index>);

impl Entries {
    fn find(&mut self, array: O, name: O, signature: bool) -> Option<O> {
        if unsafe { array_size(array) } == 0 { return None; }
        let index = self.0.entry((array as usize, signature)).or_insert_with(|| {
            let mut names = FxHashMap::default();
            unsafe {
                for i in 0..array_size(array) {
                    let entry = array_get(array, i);
                    let sig = if signature { entry } else { ctor_get(entry, 0) };
                    names.insert(NameKey(ctor_get(sig, 0)), entry);
                }
            }
            inc(array);
            Index { array, names }
        });
        index.names.get(&NameKey(name)).copied()
    }
}

fn module_entry<C: Core>(rt: &mut Rt<H<C>>, state: O, module: usize, name: O, sig: bool) -> Option<O> {
    let modules = unsafe { ctor_get(state, 0) };
    if module >= unsafe { array_size(modules) } { return None; }
    rt.host.exts.compiler_entries.find(unsafe { array_get(modules, module) }, name, sig)
}

fn lookup<C: Core>(rt: &mut Rt<H<C>>, a: &[u64], sig: bool) -> R<u64> {
    let _meter = super::super::meters::enter(super::super::meters::Kind::Environment);
    let original = a;
    let a = &a[a.len() - 3..];
    let (env, ext, name) = (a[0] as O, a[1] as O, a[2] as O);
    if !engine_environment(crate::elab::lean_meta::boundary::lent(env)) { return rt.fallback(original); }
    check_env(crate::elab::lean_meta::boundary::lent(env))?;
    let kind = 5 + sig as u8;
    let env_ext = unsafe { ctor_get(ext, 0) };
    // Imported entries belong to the base of the environment and are ready even when its checked
    // branch has work pending.
    let imported_entry = |rt: &mut Rt<H<C>>| -> R<u64> {
        if let Some(module) = lean_module_idx(rt, crate::elab::lean_meta::boundary::lent(name))? {
            let current = rt.elab().module;
            let found = if let Some((ir_arr, exp_arr)) = single_module_imported_entries(rt, current, env_ext, module)? {
                ir_arr
                    .and_then(|arr| rt.host.exts.compiler_entries.find(arr, name, sig))
                    .or_else(|| exp_arr.and_then(|arr| rt.host.exts.compiler_entries.find(arr, name, sig)))
            } else {
                let ir = ir_state(rt, current, crate::elab::lean_meta::boundary::lent(env_ext))?;
                match module_entry(rt, ir, module, name, sig) {
                    Some(entry) => Some(entry),
                    None => {
                        let exported = exts_version(env_exts(crate::elab::lean_meta::boundary::lent(env))?)?;
                        let imported = state(rt, crate::elab::lean_meta::boundary::lent(env_ext), exported)?;
                        module_entry(rt, imported.0, module, name, sig)
                    }
                }
            };
            if let Some(entry) = found {
                inc(entry);
                return Ok(some(entry) as u64);
            }
        }
        Ok(bx(0) as u64)
    };
    let imported = kept_query(rt, crate::elab::lean_meta::boundary::lent(env), kind, crate::elab::lean_meta::boundary::lent(ext), crate::elab::lean_meta::boundary::lent(name), 0, 0, true, |rt| imported_entry(rt).map(Some), imported_entry)?;
    if !is_scalar(imported as O) { return Ok(imported); }

    let mode = unsafe { ctor_get(env_ext, 2) };
    if !is_scalar(mode) { return realize::with_environment(rt, crate::elab::lean_meta::boundary::lent(env), |rt| rt.fallback(original)); }
    let sync = unbx(mode) == 0;
    let checked = if sync { exts_version(checked_exts(rt, crate::elab::lean_meta::boundary::lent(env))?.borrow())? } else { 0 };
    kept_query(rt, crate::elab::lean_meta::boundary::lent(env), kind, crate::elab::lean_meta::boundary::lent(ext), crate::elab::lean_meta::boundary::lent(name), 1, checked, true, |_| Ok(None), |rt| {
        let version = if sync { checked } else { exts_version(env_exts(crate::elab::lean_meta::boundary::lent(env))?)? };
        if !may_have_local_ext_state(rt, crate::elab::lean_meta::boundary::lent(env_ext), version)? {
            return Ok(bx(0) as u64);
        }
        let state = state(rt, crate::elab::lean_meta::boundary::lent(env_ext), version)?;
        let local = unsafe { ctor_get(state.0, 1) };
        let name = unsafe { Ref::from_raw(name) };
        let entry = super::super::phm::phm_find::<Any, Any, _>(unsafe { Ref::from_raw(local).cast() }, lean_rt::name::name_hash(name), |other| {
            Ok::<_, lean_rt::interp::Trap>(lean_rt::name::name_eq(name, other))
        })?;
        Ok(match entry {
            Some((_, value)) => some(value.to_owned().into_raw()),
            None => bx(0),
        } as u64)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn a_second_runtime_uses_the_same_imports_and_extension_indices() {
        use std::thread::Builder;

        Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            type Layer = super::super::super::Meta<Native>;

            let path = std::env::var("LEAP_LEAN_PATH").unwrap();
            let imports = super::super::super::load_images(&path, vec!["Batteries".into()]);
            let mut main = Layer::from_images(&path, imports.clone());
            let expected = extension_names(&mut main.rt).unwrap();
            let registry = main.rt.call(main.rt.host.fns.pexts_ref, &[]).unwrap() as usize;
            let ignore = "Batteries.Linter.UnreachableTactic.ignoreTacticKindsRef";
            let ignore_fn = main.rt.find_str(ignore).unwrap();
            let ignore_ref = main.rt.call(ignore_fn, &[]).unwrap() as usize;
            let ignore_value = State::reference_value(ignore_ref as O).0 as usize;
            assert!(!expected.is_empty());
            let modules = imports.modules().as_ptr() as usize;
            let worker = super::super::super::compiler_worker::CompilerWorker::start(&mut main.rt).unwrap();
            let (started, running) = std::sync::mpsc::channel();
            let (finish, release) = std::sync::mpsc::channel();
            let task = worker.submit(&mut main.rt, move |rt| {
                assert_eq!(rt.host.im.modules().as_ptr() as usize, modules);
                assert_eq!(rt.call(rt.host.fns.pexts_ref, &[]).unwrap() as usize, registry);
                let ignore_fn = rt.find_str(ignore).unwrap();
                assert_eq!(rt.call(ignore_fn, &[]).unwrap() as usize, ignore_ref);
                assert_eq!(State::reference_value(ignore_ref as O).0 as usize, ignore_value);
                started.send(()).unwrap();
                release.recv().unwrap();
                extension_names(rt)
            }, move |_, actual| {
                assert_eq!(actual, expected);
                Ok(Obj::scalar(actual.len()))
            }).unwrap();
            running.recv_timeout(std::time::Duration::from_secs(30)).unwrap();
            finish.send(()).unwrap();
            let get = main.rt.find_str("Task.get").unwrap();
            let count = main.rt.call_borrowing(get, &[bx(0) as u64, task.borrow().raw() as u64]).unwrap();
            assert_ne!(count as O, bx(0));
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn never_extract_matches_lean_for_internal_prefixes_and_local_tags() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let env = environment(rt, Name::ANON).unwrap();
            let attribute = State(rt.call(rt.host.fns.never_extract_attr, &[]).unwrap() as O);
            let ext = unsafe { ctor_get(ctor_get(attribute.0, 1), 0) };
            let s = state(rt, crate::elab::lean_meta::boundary::lent(ext), exts_version(env_exts(env.ref_handle()).unwrap()).unwrap()).unwrap();
            let tagged = State(lean_rt::images::mk_name("NeverExtractFixture.tagged"));
            let mut set = unsafe { ctor_get(s.0, 1) };
            inc(set); inc(tagged.0);
            let insert = super::super::super::fun(rt, "Lean.NameSet.insert");
            set = rt.call(insert, &[set as u64, tagged.0 as u64]).unwrap() as O;
            let imported = unsafe { ctor_get(s.0, 0) }; inc(imported);
            let next = mk(0, &[imported, set], 0);
            let version = set_version(rt, env_exts(env.ref_handle()).unwrap(), crate::elab::lean_meta::boundary::lent(ext), State(next).into_obj()).unwrap();
            let branch = State(unsafe {
                let kernel = copy_ctor(ctor_get(ctor_get(env.0, 0), 0));
                dec(ctor_get(kernel, 3)); ctor_set(kernel, 3, version.into_raw());
                inc(kernel);
                let checked = completed_task(kernel, rt.tasks.owner_id());
                let base = copy_ctor(ctor_get(env.0, 0));
                dec(ctor_get(base, 0)); ctor_set(base, 0, kernel);
                let branch = copy_ctor(env.0);
                dec(ctor_get(branch, 0)); ctor_set(branch, 0, base);
                dec(ctor_get(branch, 2)); ctor_set(branch, 2, checked);
                branch
            });
            let visit = super::super::super::fun(rt, "_private.Lean.Compiler.NeverExtractAttr.0.Lean.hasNeverExtractAttribute.visit");
            for (text, inherits) in [
                ("NeverExtractFixture.tagged", true),
                ("NeverExtractFixture.tagged._aux", true),
                ("NeverExtractFixture.tagged._aux.child.17", true),
                ("NeverExtractFixture.tagged.child", false),
                ("NeverExtractFixture.tagged.child._aux", false),
                ("NeverExtractFixture._private.tagged._aux", false),
                ("_private.NeverExtractFixture.tagged", false),
                ("NeverExtractFixture", false),
                ("", false),
            ] {
                let name = State(lean_rt::images::mk_name(text));
                for (env, tagged) in [(env.0, false), (branch.0, true)] {
                    let args = [env as u64, name.0 as u64];
                    for (p, &arg) in rt.fns[visit as usize].head.as_ref().unwrap().params.iter().zip(&args) {
                        if p.ty.is_obj() && !p.borrow { inc(arg as O); }
                    }
                    let expected = rt.call_ir(visit, &args).unwrap();
                    let actual = has_never_extract(rt, env, name.0).unwrap() as u64;
                    assert_eq!(actual, expected, "{text}");
                    assert_eq!(actual != 0, tagged && inherits, "{text}");
                }
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn compiled_lookups_match_lean_imported_local_and_environment_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let env_root = environment(rt, Name::ANON).unwrap();
            let env = env_root.0;
            let sources = imported(rt, Name::ANON).unwrap().srcs.clone();
            for (ext_name, sig) in [("baseExt", false), ("monoExt", false), ("impureSigExt", true)] {
                let init = super::super::super::fun(rt, &format!("Lean.Compiler.LCNF.{ext_name}"));
                let ext = rt.call(init, &[]).unwrap() as O;
                let envext = unsafe { ctor_get(ext, 0) };
                let ir = { let module = rt.elab().module; ir_state(rt, module, crate::elab::lean_meta::boundary::lent(envext)).unwrap() };
                let exported = state(rt, crate::elab::lean_meta::boundary::lent(envext), exts_version(env_exts(crate::elab::lean_meta::boundary::lent(env)).unwrap()).unwrap()).unwrap();
                let mut names = Vec::new();
                for s in [ir, exported.0] {
                    let modules = unsafe { ctor_get(s, 0) };
                    for (i, (src, _)) in sources.iter().enumerate() {
                        let Src::Image(image) = src else { continue };
                        let entries = unsafe { array_get(modules, i) };
                        if unsafe { array_size(entries) } == 0 { continue; }
                        let entry = unsafe { array_get(entries, 0) };
                        let signature = if sig { entry } else { unsafe { ctor_get(entry, 0) } };
                        let name = unsafe { ctor_get(signature, 0) };
                        rt.host.exts.extra_owners.insert(NameKey(name), *image as usize);
                        names.push((name, Some(entry)));
                        if names.len() >= 40 { break; }
                    }
                }
                assert!(!names.is_empty(), "{ext_name}");
                let local = lean_rt::images::mk_name("CompilerLookup.local");
                let absent = lean_rt::images::mk_name("CompilerLookup.absent");
                names.extend([(local, None), (absent, None)]);
                let f = super::super::super::fun(rt, if sig { "Lean.Compiler.LCNF.getSigCore?._redArg" }
                    else { "Lean.Compiler.LCNF.getDeclCore?._redArg" });
                let check = |rt: &mut Rt<H<Native>>, env: O, name: O| {
                    let args = [env as u64, ext as u64, name as u64];
                    rt.fns[f as usize].kind = lean_rt::interp::Kind::Ir;
                    rt.fns[f as usize].host = false;
                    let expected = rt.call_borrowing(f, &args).unwrap() as O;
                    let actual = lookup(rt, &args, sig).unwrap() as O;
                    assert_eq!(is_scalar(actual), is_scalar(expected), "{ext_name}: {}", lean_rt::name::name_string(name));
                    if !is_scalar(actual) { assert_eq!(unsafe { ctor_get(actual, 0) }, unsafe { ctor_get(expected, 0) }); }
                    dec(actual); dec(expected);
                };
                for &(name, _) in &names { check(rt, env, name); }
                // A successful imported lookup does not need the checked task to be resolved.
                let pending = lean_rt::tasks::new_promise(rt);
                let with_pending = unsafe {
                    let task = pending.borrow().task().to_owned().into_raw();
                    let branch = copy_ctor(env);
                    dec(ctor_get(branch, 2)); ctor_set(branch, 2, task);
                    State(branch)
                };
                let ready = lookup(rt, &[with_pending.0 as u64, ext as u64, names[0].0 as u64], sig).unwrap() as O;
                assert!(!is_scalar(ready));
                assert!(!pending.borrow().is_resolved());
                dec(ready);
                drop(with_pending);
                // Add a local entry into a new environment branch; the original stays absent.
                let entry = names[0].1.unwrap();
                // The payload is a PHashMap. Build the local binding directly using Lean's insertion.
                let local_state = unsafe { ctor_get(exported.0, 1) };
                struct Names;
                impl super::super::super::phm::Keys<Any> for Names {
                    type Error = lean_rt::interp::Trap;
                    fn hash(&mut self, n: Ref) -> R<u64> { Ok(lean_rt::name::name_hash(n)) }
                    fn equal(&mut self, a: Ref, b: Ref) -> R<bool> { Ok(lean_rt::name::name_eq(a, b)) }
                }
                inc(local_state); inc(local); inc(entry);
                let map = unsafe { super::super::super::phm::phm_insert::<Any, Any, _>(&mut Names, Obj::from_raw(local_state).cast(), lean_rt::name::name_hash(Ref::from_raw(local)), 1, Obj::from_raw(local), Obj::from_raw(entry)).map(Obj::into_raw) }.unwrap();
                let modules = unsafe { ctor_get(exported.0, 0) }; inc(modules);
                let next = mk(0, &[modules, map], 0);
                let version = set_version(rt, env_exts(crate::elab::lean_meta::boundary::lent(env)).unwrap(), crate::elab::lean_meta::boundary::lent(envext), State(next).into_obj()).unwrap();
                let branch = unsafe {
                    let kernel = copy_ctor(ctor_get(ctor_get(env, 0), 0));
                    dec(ctor_get(kernel, 3)); ctor_set(kernel, 3, version.into_raw());
                    inc(kernel);
                    let checked = completed_task(kernel, rt.tasks.owner_id());
                    let base = copy_ctor(ctor_get(env, 0));
                    dec(ctor_get(base, 0)); ctor_set(base, 0, kernel);
                    let branch = copy_ctor(env);
                    dec(ctor_get(branch, 0)); ctor_set(branch, 0, base);
                    dec(ctor_get(branch, 2)); ctor_set(branch, 2, checked);
                    branch
                };
                check(rt, branch, local); check(rt, env, local);
                let present = lookup(rt, &[branch as u64, ext as u64, local as u64], sig).unwrap() as O;
                assert!(!is_scalar(present)); dec(present);
                // Live environment branches keep their states when the importing module releases its
                // lookup caches. Rebuilding those tables preserves imported and branch-local entries.
                rt.host.exts.imported_states.clear();
                rt.host.exts.ir_states.clear();
                for &(name, _) in &names { check(rt, env, name); }
                check(rt, branch, local);
                let present = lookup(rt, &[branch as u64, ext as u64, local as u64], sig).unwrap() as O;
                assert!(!is_scalar(present)); dec(present);
                dec(branch); dec(local); dec(absent); dec(ext);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}

fn declaration<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { lookup(rt, a, false) }
fn signature<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> { lookup(rt, a, true) }

lean_rt::prim! {
    /// `hasNeverExtractAttribute (env) (n)`, and its `visit`.
    fn never_extract[C: Core](rt: H<C>, env: Obj, name: Obj) -> bool {
        has_never_extract(rt, env.borrow().raw(), name.borrow().raw())
    }
}

/// `hasNeverExtractAttribute` of `env` and `name` (both borrowed) checks the name, then its prefixes while the name
/// is internal. The first internal component bounds that walk, including its parent as the last candidate.
fn has_never_extract<C: Core>(rt: &mut Rt<H<C>>, env: O, mut name: O) -> R<bool> {
    let mut stop = name;
    let mut prefix = name;
    unsafe {
        while !is_scalar(prefix) {
            let parent = ctor_get(prefix, 0);
            if tag(prefix) == 1 && str_bytes(ctor_get(prefix, 1)).first() == Some(&b'_') { stop = parent; }
            prefix = parent;
        }
    }
    let (attribute, has_tag) = (rt.host.fns.never_extract_attr, rt.host.fns.has_tag);
    let attribute = State(rt.call(attribute, &[])? as O);
    loop {
        if rt.call_borrowing(has_tag, &[attribute.0 as u64, env as u64, name as u64])? != 0 { return Ok(true); }
        if name == stop { return Ok(false); }
        name = unsafe { ctor_get(name, 0) };
    }
}

/// The optional result preserves Lean's original per-step tracing when requested.
fn run_worklist<C: Core>(rt: &mut Rt<H<C>>, args: &[u64], entry: &str) -> R<u64> {
    let f = super::super::fun(rt, entry);
    let out = State(rt.call_borrowing(f, args)? as O);
    if unsafe { tag(out.0) } != 0 { return Ok(out.into_object() as u64); }
    let result = unsafe { ctor_get(out.0, 0) };
    if is_scalar(result) { return rt.fallback(args); }
    let value = State::retain(unsafe { ctor_get(result, 0) });
    Ok(lean_rt::prims::sys::io_ok(value.into_object()) as u64)
}

fn borrow_worklist<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    run_worklist(rt, args, "_private.LeapMeta.CompilerWorklists.0.Leap.solveBorrowConstraints")
}

fn branch_worklist<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    run_worklist(rt, args, "Leap.solveBranchAssignments")
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over("_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.infer", borrow_worklist, Own::Borrow);
    rt.over("Lean.Compiler.LCNF.UnreachableBranches.inferMain", branch_worklist, Own::Borrow);
    rt.over_typed("Lean.hasNeverExtractAttribute", never_extract::<C>());
    rt.over_typed("_private.Lean.Compiler.NeverExtractAttr.0.Lean.hasNeverExtractAttribute.visit", never_extract::<C>());
    // `declaration` and `signature` serve the full and the reduced arity.
    for (name, f) in [("Lean.Compiler.LCNF.getDeclCore?", declaration as Prim<H<C>>),
        ("Lean.Compiler.LCNF.getSigCore?", signature)] {
        rt.over(name, f, Own::Borrow);
        rt.over(&format!("{name}._redArg"), f, Own::Borrow);
    }
}
