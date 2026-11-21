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
    if !engine_environment(env) { return rt.fallback(original); }
    realize::with_environment(rt, env, |rt| {
        check_env(env)?;
        let ext = unsafe { ctor_get(ext, 0) };
        let exported = exts_version(env_exts(env)?)?;
        if let Some(module) = lean_module_idx(rt, name)? {
            let ir = ir_state(rt, ext)?;
            if let Some(entry) = module_entry(rt, ir, module, name, sig) {
                inc(entry); return Ok(some(entry) as u64);
            }
            let imported = state(rt, ext, exported)?;
            let imported = refresh_imported_entries(rt, ext, env_exts(env)?, imported)?;
            if let Some(entry) = module_entry(rt, imported.0, module, name, sig) {
                inc(entry); return Ok(some(entry) as u64);
            }
        }
        // `getState` uses the extension's async mode, unlike `getModuleEntries`.
        let mode = unsafe { ctor_get(ext, 2) };
        if !is_scalar(mode) { return rt.fallback(original); }
        let version = if unbx(mode) == 0 {
            let checked = checked_exts(rt, env)?;
            let version = exts_version(checked)?;
            dec(checked);
            version
        } else { exported };
        let state = state(rt, ext, version)?;
        let local = unsafe { ctor_get(state.0, 1) };
        let entry = unsafe { super::super::phm::phm_find(local, lean_rt::name::name_hash(name), |other| {
            Ok::<_, lean_rt::interp::Trap>(lean_rt::name::name_eq(name, other))
        })? };
        Ok(match entry {
            Some((_, value)) => { inc(value); some(value) },
            None => bx(0),
        } as u64)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn never_extract_matches_lean_for_internal_prefixes_and_local_tags() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let env = environment(rt, Name::ANON).unwrap();
            let attribute = State(rt.call(rt.host.fns.never_extract_attr, &[]).unwrap() as O);
            let ext = unsafe { ctor_get(ctor_get(attribute.0, 1), 0) };
            let s = state(rt, ext, exts_version(env_exts(env.0).unwrap()).unwrap()).unwrap();
            let tagged = State(lean_rt::images::mk_name("NeverExtractFixture.tagged"));
            let mut set = unsafe { ctor_get(s.0, 1) };
            inc(set); inc(tagged.0);
            let insert = super::super::super::fun(rt, "Lean.NameSet.insert");
            set = rt.call(insert, &[set as u64, tagged.0 as u64]).unwrap() as O;
            let imported = unsafe { ctor_get(s.0, 0) }; inc(imported);
            let next = mk(0, &[imported, set], 0);
            let version = set_version(rt, env_exts(env.0).unwrap(), ext, next).unwrap();
            let branch = State(unsafe {
                let kernel = copy_ctor(ctor_get(ctor_get(env.0, 0), 0));
                dec(ctor_get(kernel, 3)); ctor_set(kernel, 3, version);
                inc(kernel);
                let checked = alloc_cell(TASK, kernel, bx(0));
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
            rt.host.elab = std::ptr::null_mut();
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
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let env_root = environment(rt, Name::ANON).unwrap();
            let env = env_root.0;
            let sources = imported(rt, Name::ANON).unwrap().srcs.clone();
            for (ext_name, sig) in [("baseExt", false), ("monoExt", false), ("impureSigExt", true)] {
                let init = super::super::super::fun(rt, &format!("Lean.Compiler.LCNF.{ext_name}"));
                let ext = rt.call(init, &[]).unwrap() as O;
                let envext = unsafe { ctor_get(ext, 0) };
                let ir = ir_state(rt, envext).unwrap();
                let exported = state(rt, envext, exts_version(env_exts(env).unwrap()).unwrap()).unwrap();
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
                // Add a local entry into a new environment branch; the original stays absent.
                let entry = names[0].1.unwrap();
                // The payload is a PHashMap. Build the local binding directly using Lean's insertion.
                let local_state = unsafe { ctor_get(exported.0, 1) };
                struct Names;
                impl super::super::super::phm::Keys for Names {
                    type Error = lean_rt::interp::Trap;
                    fn hash(&mut self, n: O) -> R<u64> { Ok(unsafe { lean_rt::name::name_hash(n) }) }
                    fn equal(&mut self, a: O, b: O) -> R<bool> { Ok(unsafe { lean_rt::name::name_eq(a, b) }) }
                }
                inc(local_state); inc(local); inc(entry);
                let map = unsafe { super::super::super::phm::phm_insert(&mut Names, local_state,
                    lean_rt::name::name_hash(local), 1, local, entry) }.unwrap();
                let modules = unsafe { ctor_get(exported.0, 0) }; inc(modules);
                let next = mk(0, &[modules, map], 0);
                let version = set_version(rt, env_exts(env).unwrap(), envext, next).unwrap();
                let branch = unsafe {
                    let kernel = copy_ctor(ctor_get(ctor_get(env, 0), 0));
                    dec(ctor_get(kernel, 3)); ctor_set(kernel, 3, version);
                    inc(kernel);
                    let checked = alloc_cell(TASK, kernel, bx(0));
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
            rt.host.elab = std::ptr::null_mut();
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
    if std::env::var_os("LEAP_AB_STOCK_ANALYSIS").is_some() { return rt.fallback(args); }
    let f = rt.find_str(entry).expect("compiler worklist");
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
    rt.over("Lean.Compiler.LCNF.resumeCompilation", resume_compilation, Own::Borrow);
    rt.over("_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.infer", borrow_worklist, Own::Borrow);
    rt.over("Lean.Compiler.LCNF.UnreachableBranches.inferMain",
        branch_worklist, Own::Borrow);
    rt.over("Lean.hasCompileError", has_compile_error, Own::Borrow);
    rt.over_typed("Lean.hasNeverExtractAttribute", never_extract::<C>());
    rt.over_typed("_private.Lean.Compiler.NeverExtractAttr.0.Lean.hasNeverExtractAttribute.visit", never_extract::<C>());
    // `declaration` and `signature` serve the full and the reduced arity.
    for (name, f) in [("Lean.Compiler.LCNF.getDeclCore?", declaration as Prim<H<C>>),
        ("Lean.Compiler.LCNF.getSigCore?", signature)] {
        rt.over(name, f, Own::Borrow);
        rt.over(&format!("{name}._redArg"), f, Own::Borrow);
    }
}

/// The producer's checked environment and last published entries. The pending names
/// avoid opening its environment for dependencies whose code is already available.
#[derive(Clone)]
pub(super) struct Producer {
    env: Option<State>,
    root: State,
    path: std::path::PathBuf,
    pending: std::rc::Rc<FxHashSet<NameKey>>,
}

pub(super) fn pending_names(groups: Option<O>) -> FxHashSet<NameKey> {
    let Some(groups) = groups else { return FxHashSet::default() };
    let mut names = FxHashSet::default();
    for i in 0..unsafe { array_size(groups) } {
        let group = unsafe { ctor_get(array_get(groups, i), 0) };
        for j in 0..unsafe { array_size(group) } {
            names.insert(NameKey(unsafe { array_get(group, j) }));
        }
    }
    names
}

pub(super) fn pending(root: O) -> FxHashSet<NameKey> {
    let private = unsafe { ctor_get(root, 2) };
    pending_names(Images::index_entries(private).get(POSTPONED).copied())
}

pub(in crate::elab::lean_meta) fn remember<C: Core>(rt: &mut Rt<H<C>>, path: &std::path::Path, root: O) -> R<()> {
    let pending = pending(root);
    if pending.is_empty() { return Ok(()); }
    let module = rt.host.elab().module;
    let env = environment(rt, module)?;
    let env = State(realize::freeze(rt, env.0, false)?);
    rt.host.exts.producers.insert(module, Producer {
        env: Some(env), root: State::retain(root), path: path.to_owned(), pending: pending.into(),
    });
    Ok(())
}

/// Read the current imported compiler entries when a finished producer emitted more
/// code. The local state still comes from the caller's environment version.
pub(super) fn refresh_imported_entries<C: Core>(rt: &mut Rt<H<C>>, ext: O, exts: O, state: State) -> R<State> {
    let i = ext_idx(ext);
    if !rt.host.exts.revised_compiler_extensions.contains(&i)
        || unsafe { matches!(external_kind(exts), K_IR_EXTS | K_SERVER_EXTS) }
    {
        return Ok(state);
    }
    let scope = realize::extension_scope(rt, exts_version(exts)?);
    realize::with_scope(rt, scope, |rt| refresh_local_imports(rt, i, state))
}

fn refresh_local_imports<C: Core>(rt: &mut Rt<H<C>>, i: usize, state: State) -> R<State> {
    let module = rt.host.elab().module;
    let key = (module.0, i, EntrySource::Declarations);
    let ordered = if let Some(entries) = rt.host.exts.ordered_entries.get(&key) {
        entries.array.clone()
    } else {
        let p = persistent_ext(rt, i)?.expect("a published persistent extension");
        let name = lean_rt::name::name_string(unsafe { ctor_get(p, 1) });
        let mut build = FxHashMap::default();
        for (m, private) in imported_project(rt) {
            let es = module_entries(rt, m, private, &name);
            build.insert(rt.host.exts.module_name(m).to_string(), es);
        }
        let image_table = image_entry_table(rt, i, &name)?;
        State(lean_entries(rt, module, i, EntrySource::Declarations, &name,
            |rt, m| Ok(visible_image_entries(rt, m, &image_table)), &build)?)
    };
    let imported = unsafe { ctor_get(state.0, 0) };
    if ordered.0 == imported { return Ok(state); }
    let local = unsafe { ctor_get(state.0, 1) };
    inc(local);
    Ok(State(mk(0, &[ordered.into_object(), local], 0)))
}

fn revised_entries<C: Core>(rt: &mut Rt<H<C>>, original: O, env0: O, env: O) -> R<(State, Vec<usize>)> {
    let changed = changed_extensions(rt, env0, env)?;
    let mut parts = [Vec::new(), Vec::new(), Vec::new()];
    for (level, entries) in parts.iter_mut().enumerate() {
        let old = unsafe { ctor_get(original, level) };
        for i in 0..unsafe { array_size(old) } {
            let row = unsafe { array_get(old, i) };
            let n = unsafe { ctor_get(row, 0) };
            if !changed.iter().any(|(_, name, _)| unsafe { lean_rt::name::name_eq(n, *name) }) {
                entries.push(State::retain(row));
            }
        }
    }
    let export = rt.find_str("Leap.exportEntriesUnsafe").expect("extension export");
    for &(_, name, i) in &changed {
        let ext = persistent_ext(rt, i)?.expect("a changed persistent extension");
        let out = State(rt.call_borrowing(export, &[env as u64, ext as u64])? as O);
        for (level, entries) in parts.iter_mut().enumerate() {
            let payload = unsafe { ctor_get(out.0, level) };
            if unsafe { array_size(payload) } > 0 {
                inc(name);
                inc(payload);
                entries.push(State(mk(0, &[name, payload], 0)));
            }
        }
    }
    let [exported, server, private] = parts.map(|rows| {
        let rows: Vec<_> = rows.into_iter().map(State::into_object).collect();
        lean_rt::prims::array::mk_array(&rows)
    });
    let export_ir = rt.host.fns.export_ir_entries;
    let ir = rt.call_borrowing(export_ir, &[env as u64])? as O;
    Ok((State(mk(0, &[exported, server, private, ir], 0)), changed.into_iter().map(|(_, _, i)| i).collect()))
}

fn pending_producer<C: Core>(rt: &mut Rt<H<C>>, name: O) -> Option<(Name, Producer)> {
    if rt.host.exts.producers.is_empty() { return None; }
    let native = native_name(&mut rt.host, name);
    let owner = rt.host.elab().m.module_of(native)?;
    let producer = rt.host.exts.producers.get(&owner)?;
    producer.pending.contains(&NameKey(name)).then(|| (owner, producer.clone()))
}

fn has_pending_group<C: Core>(rt: &mut Rt<H<C>>, env: O, name: O) -> R<bool> {
    let f = super::super::fun(rt, "Leap.pendingCompilation");
    let found = State(rt.call_borrowing(f, &[env as u64, name as u64])? as O);
    Ok(!is_scalar(found.0))
}

fn has_compile_error<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let (env, name) = (args[0] as O, args[1] as O);
    let stock = super::super::fun(rt, "_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.hasCompileError");
    let failed = rt.call_borrowing(stock, args)?;
    // Missing local IR only means failure after the compiler consumed its pending group.
    if failed != 0 && super::super::file_build() && !rt.host.elab.is_null() && engine_environment(env)
        && has_pending_group(rt, env, name)?
    {
        return Ok(0);
    }
    Ok(failed)
}

/// Identity of a source declaration whose code was requested in a temporary
/// environment. A rollback can reuse the name, but each installation has its own slot.
#[derive(Hash, PartialEq, Eq)]
pub(super) struct Demand {
    module: Name,
    slot: usize,
}

fn local_demand<C: Core>(rt: &mut Rt<H<C>>, name: O) -> Option<Demand> {
    let name = native_name(&mut rt.host, name);
    let e = rt.host.elab();
    if e.m.module_of(name).is_some() { return None; }
    let slot = e.m.env().index_of(name)?;
    Some(Demand { module: e.module, slot })
}

/// Resume requested groups still present at the producer's end. Temporary
/// declarations that the command discarded are absent from that environment.
pub(in crate::elab::lean_meta) fn demanded_names<C: Core>(rt: &mut Rt<H<C>>) -> R<O> {
    let demands = std::mem::take(&mut rt.host.exts.demanded_compilations);
    let mut names = Vec::new();
    if !demands.is_empty() {
        let module = rt.host.elab().module;
        let env = environment(rt, module)?;
        let f = super::super::fun(rt, "Leap.pendingCompilations");
        let pending = State(rt.call_borrowing(f, &[env.0 as u64])? as O);
        for i in 0..unsafe { array_size(pending.0) } {
            let group = unsafe { array_get(pending.0, i) };
            let decls = unsafe { ctor_get(group, 0) };
            if (0..unsafe { array_size(decls) }).any(|k| {
                let name = unsafe { array_get(decls, k) };
                local_demand(rt, name).is_some_and(|key| demands.contains(&key))
            }) {
                names.push(State::retain(unsafe { array_get(decls, 0) }).into_object());
            }
        }
    }
    Ok(lean_rt::prims::array::mk_array(&names))
}

/// Resolve a code request against the exact environment from which it was made.
pub(super) fn demand_runtime<C: Core>(rt: &mut Rt<H<C>>, env: O, opts: O, name: O)
    -> R<Result<State, State>>
{
    if rt.host.elab.is_null() || !engine_environment(env) || !super::super::file_build() {
        return Ok(Ok(State::retain(env)));
    }
    let module = rt.host.elab().module;
    realize::with_environment(rt, env, |rt| {
        let local = local_demand(rt, name).filter(|demand| demand.module == module);
        let native = native_name(&mut rt.host, name);
        let pending = if rt.host.elab().m.module_of(native).is_none() {
            has_pending_group(rt, env, name)?
        } else {
            pending_producer(rt, name).is_some()
        };
        if !pending {
            if let Some(demand) = local { rt.host.exts.demanded_compilations.insert(demand); }
            return Ok(Ok(State::retain(env)));
        }
        let resume = super::super::fun(rt, "Leap.resumeRuntimeCompilation");
        let args = [env as u64, name as u64, opts as u64, bx(0) as u64];
        let result = rt.call_borrowing(resume, &args)? as O;
        let result = State(est_value(rt, result, "demanded compilation")?);
        let payload = State::retain(unsafe { ctor_get(result.0, 0) });
        if unsafe { tag(result.0) } == 0 { return Ok(Err(payload)); }
        if let Some(demand) = local { rt.host.exts.demanded_compilations.insert(demand); }
        Ok(Ok(payload))
    })
}

fn resume_compilation<C: Core>(rt: &mut Rt<H<C>>, args: &[u64]) -> R<u64> {
    let name = args[0] as O;
    let get_env = || unsafe { ctor_get(*cell_val(args[3] as O), 0) };
    let env = get_env();
    if !engine_environment(env) { return rt.fallback(args); }
    let Some((owner, producer)) = pending_producer(rt, name) else {
        if !super::super::file_build() || rt.host.exts.realizations.active() != 0 {
            return rt.fallback(args);
        }
        let env = State::retain(env);
        let result = State(rt.fallback(args)? as O);
        if unsafe { tag(result.0) } == 0 && env.0 != get_env()
            && let Some(demand) = local_demand(rt, name)
        {
            rt.host.exts.demanded_compilations.insert(demand);
        }
        return Ok(result.into_object() as u64);
    };
    let start = producer.env.as_ref().expect("a pending producer").0;
    let result = realize::with_environment(rt, start, |rt| {
        let f = rt.find_str("Leap.resumeProducerCompilation").expect("producer compiler");
        let result = State(rt.call_borrowing(f, &[start as u64, args[0], args[1], args[2], bx(0) as u64])? as O);
        if unsafe { tag(result.0) } != 0 { return Ok(State(realize::owned(rt, result.0)?)); }
        let pair = unsafe { ctor_get(result.0, 0) };
        let output = unsafe { ctor_get(pair, 0) };
        let diagnostics = State(realize::owned(rt, unsafe { ctor_get(pair, 1) })?);
        if !is_scalar(output) {
            let env = unsafe { ctor_get(output, 0) };
            let (root, changed) = revised_entries(rt, producer.root.0, start, env)?;
            let root = State(realize::updated_state(rt, root.0, producer.root.0)?.0);
            let pending = pending(root.0);
            let env = if pending.is_empty() { None } else { Some(State(realize::freeze(rt, env, false)?)) };
            let module = rt.host.elab().m.st_ref().names.display(owner).to_string();
            index_module_entries(rt, &module, root.0);
            rt.host.exts.build_data.retain(|&(n, _), _| n != owner.0);
            rt.host.exts.revised_producers.insert(owner, module);
            rt.host.exts.revised_compiler_extensions.extend(changed.iter().copied());
            rt.host.exts.ordered_entries.retain(|(_, i, _), _| !changed.contains(i));
            rt.host.exts.ir_states.retain(|(_, i), _| !changed.contains(i));
            rt.host.exts.server_states.retain(|(_, i, _), _| !changed.contains(i));
            rt.host.exts.producers.insert(owner, Producer { env, root, path: producer.path, pending: pending.into() });
        }
        Ok(State(lean_rt::prims::sys::io_ok(diagnostics.into_object())))
    })?;
    if unsafe { tag(result.0) } != 0 { return Ok(result.into_object() as u64); }
    let diagnostics = unsafe { ctor_get(result.0, 0) };
    if !is_scalar(diagnostics) {
        let merge = rt.find_str("Leap.mergeProducerDiagnostics").expect("compiler diagnostics");
        let diagnostics = unsafe { ctor_get(diagnostics, 0) };
        return rt.call_borrowing(merge, &[diagnostics as u64, args[2], args[3], bx(0) as u64]);
    }
    Ok(lean_rt::prims::sys::io_ok(bx(0)) as u64)
}


/// Each producer is compacted once more at the end of a build, after all its
/// importers' demands are known. Importers use the same roots in memory.
pub(in crate::elab::lean_meta) fn flush<C: Core>(rt: &mut Rt<H<C>>) -> Result<FxHashSet<String>, String> {
    let mut revised: Vec<_> = std::mem::take(&mut rt.host.exts.revised_producers).into_iter().collect();
    revised.sort_unstable_by(|a, b| a.1.cmp(&b.1));
    let mut modules = FxHashSet::default();
    for (owner, module) in revised {
        let producer = rt.host.exts.producers[&owner].clone();
        super::super::compact_entries(rt, &module, &producer.path, producer.root.0)?;
        modules.insert(module);
    }
    Ok(modules)
}
