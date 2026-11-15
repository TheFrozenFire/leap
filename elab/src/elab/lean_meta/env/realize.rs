//! Declaration-time environments for Lean's generic realization cache.
use super::*;
use std::rc::{Rc, Weak};

pub(super) const K_MODULES: usize = 15;
const SCOPE_BITS: usize = 32;
const EPOCH_MASK: usize = (1 << SCOPE_BITS) - 1;
const FROZEN: usize = 1 << 63;

#[derive(Default)]
pub(super) struct Scopes {
    contexts: Vec<Weak<Context>>,
    imported: FxHashMap<u32, State>,
    active: usize,
    invocation: usize,
    next_invocation: usize,
    objects: super::super::handles::Objects,
    native_options: Option<NativeOptions>,
}

#[derive(Clone)]
pub(super) struct Lease { _context: Rc<Context> }

struct ModuleScope { id: usize, _lease: Lease }

unsafe fn drop_module_scope(data: usize) {
    drop(unsafe { Box::from_raw(data as *mut ModuleScope) });
}

fn module_scope<C: Core>(rt: &Rt<H<C>>, id: usize) -> O {
    match rt.host.exts.realizations.lease(id) {
        None => unsafe { alloc_external(K_MODULES, 0) },
        Some(lease) => unsafe { alloc_external_owned(K_MODULES, Box::into_raw(Box::new(ModuleScope { id, _lease: lease })) as usize, drop_module_scope) },
    }
}

fn module_scope_id(o: O) -> usize {
    let data = unsafe { external_data(o) };
    if data == 0 { 0 } else { unsafe { (*(data as *const ModuleScope)).id } }
}

struct NativeOptions {
    source: O,
    value: crate::meta::Opts,
}

impl Drop for NativeOptions {
    fn drop(&mut self) { dec(self.source); }
}

struct Context {
    module: Name,
    module_file: bool,
    native: crate::meta::realize::Environment,
    records: super::super::Records,
    view: View,
    template: State,
    id: usize,
    epoch: usize,
}

#[derive(Default)]
struct View {
    base: FxHashMap<usize, O>,
    envs: FxHashMap<u32, State>,
    epoch: usize,
    added_at: im::HashMap<u32, usize, rustc_hash::FxBuildHasher>,
    consts: FxHashMap<u32, O>,
    dependency_layer: usize,
    import_layer: usize,
    layers_ready: bool,
    layer_records: crate::shared::Shared<Vec<super::super::RecordKey>>,
    order: crate::shared::Shared<Vec<(String, bool)>>,
    scoped_dependency_layer: usize,
    scoped_import_layer: usize,
    scoped_entries_layer: usize,
    initial: rustc_hash::FxHashSet<usize>,
    replay_local: rustc_hash::FxHashSet<usize>,
    record_module: Option<(Name, String)>,
    visible: Option<crate::shared::Shared<FxHashMap<usize, bool>>>,
    module_error: Option<String>,
    project: crate::shared::Shared<Vec<(String, bool)>>,
    carried: rustc_hash::FxHashSet<usize>,
    entries_layer: usize,
    applied: FxHashMap<usize, (O, usize)>,
    found: rustc_hash::FxHashSet<usize>,
    checked_env: usize,
}

impl Clone for View {
    fn clone(&self) -> Self {
        for &o in self.base.values().chain(self.consts.values()) { inc(o); }
        for &(o, _) in self.applied.values() { inc(o); }
        Self {
            base: self.base.clone(), envs: self.envs.clone(), epoch: self.epoch,
            added_at: self.added_at.clone(), consts: self.consts.clone(),
            dependency_layer: self.dependency_layer, import_layer: self.import_layer,
            layers_ready: self.layers_ready, layer_records: self.layer_records.clone(),
            order: self.order.clone(), scoped_dependency_layer: self.scoped_dependency_layer,
            scoped_import_layer: self.scoped_import_layer, scoped_entries_layer: self.scoped_entries_layer,
            initial: self.initial.clone(), replay_local: self.replay_local.clone(),
            record_module: self.record_module.clone(), visible: self.visible.clone(),
            module_error: self.module_error.clone(), project: self.project.clone(),
            carried: self.carried.clone(), entries_layer: self.entries_layer,
            applied: self.applied.clone(), found: self.found.clone(), checked_env: self.checked_env,
        }
    }
}

impl Drop for View {
    fn drop(&mut self) {
        for o in self.base.drain().map(|(_, o)| o).chain(self.consts.drain().map(|(_, o)| o)) { dec(o); }
        for (_, (o, _)) in self.applied.drain() { dec(o); }
    }
}

impl View {
    fn take(exts: &mut Exts) -> Self {
        let mut view = Self::default();
        view.swap(exts);
        view
    }
    fn swap(&mut self, exts: &mut Exts) {
        macro_rules! fields { ($($f:ident),* $(,)?) => { $(std::mem::swap(&mut self.$f, &mut exts.$f);)* } }
        fields!(base, envs, epoch, added_at, consts, dependency_layer, import_layer, layers_ready,
            layer_records, order, scoped_dependency_layer, scoped_import_layer, scoped_entries_layer, initial,
            replay_local, record_module, visible, module_error, project, carried,
            entries_layer, applied, found, checked_env);
    }
    fn capture(exts: &mut Exts) -> Self {
        let mut view = Self::take(exts);
        // Derived lookups start empty in an isolated realization; the caller keeps its warmed caches.
        let envs = std::mem::take(&mut view.envs);
        let consts = std::mem::take(&mut view.consts);
        let found = std::mem::take(&mut view.found);
        let mut out = view.clone();
        out.checked_env = 0;
        view.envs = envs;
        view.consts = consts;
        view.found = found;
        view.swap(exts);
        out
    }
}

pub(in crate::elab::lean_meta) fn owned<C: Core>(rt: &mut Rt<H<C>>, o: O) -> R<O> {
    let mut objects = std::mem::take(&mut rt.host.exts.realizations.objects);
    let r = objects.copy(rt, o);
    rt.host.exts.realizations.objects = objects;
    r
}

impl Scopes {
    pub(super) fn retained_contexts(&self) -> usize { self.contexts.iter().filter(|c| c.strong_count() > 0).count() }
    fn context(&self, id: usize) -> Rc<Context> {
        self.contexts[id - 1].upgrade().expect("a live realization environment")
    }
    pub(super) fn lease(&self, id: usize) -> Option<Lease> { (id != 0).then(|| Lease { _context: self.context(id) }) }
    pub(super) fn end_declaration(&mut self) { self.objects.end_declaration(); }
    pub(super) fn active(&self) -> usize { self.active }
    pub(super) fn finish_initializers(&mut self, module: Name) { self.imported.remove(&module.0); }
    pub(super) fn forget_environments(&mut self) { self.imported.clear(); }
}

pub(in crate::elab::lean_meta) fn cell_context<C: Core>(rt: &Rt<H<C>>) -> usize { rt.host.exts.realizations.invocation }

pub(super) fn with_epoch_data(env: O, epoch: usize) -> usize { scope(env) << SCOPE_BITS | epoch }

pub(super) fn epoch(data: usize) -> usize { data & EPOCH_MASK }
fn scope(env: O) -> usize {
    unsafe {
        let kernel = if ctor_num_objs(env) == 6 { env } else { ctor_get(ctor_get(env, 0), 0) };
        constants_data(ctor_get(kernel, 0)) >> SCOPE_BITS
    }
}

pub(super) fn extension_scope<C: Core>(rt: &Rt<H<C>>, version: usize) -> usize {
    if version & FROZEN != 0 { version & !FROZEN }
    else if version == 0 { 0 }
    else { rt.host.exts.version_scopes[version - 1] }
}

pub(super) fn version_state<C: Core>(rt: &Rt<H<C>>, v: usize, i: usize) -> Option<O> {
    if v == 0 { return None; }
    if v & FROZEN != 0 {
        let id = v & !FROZEN;
        if rt.host.exts.realizations.active == id { rt.host.exts.base.get(&i).copied() }
        else { rt.host.exts.realizations.context(id).view.base.get(&i).copied() }
    } else {
        rt.host.exts.versions[v - 1].get(&i).map(|s| s.0)
    }
}

pub(super) fn version_states<C: Core>(rt: &Rt<H<C>>, v: usize) -> im::HashMap<usize, State> {
    if v == 0 { im::HashMap::new() }
    else if v & FROZEN != 0 {
        let id = v & !FROZEN;
        let context;
        let base = if rt.host.exts.realizations.active == id { &rt.host.exts.base }
            else { context = rt.host.exts.realizations.context(id); &context.view.base };
        base.iter().map(|(&i, &s)| { inc(s); (i, State(s)) }).collect()
    } else { rt.host.exts.versions[v - 1].clone() }
}

/// Copy an environment's native-backed fields into a declaration-time branch owned by its readers.
fn freeze<C: Core>(rt: &mut Rt<H<C>>, env: O, imported: bool) -> R<O> {
    let module = rt.host.elab().module;
    let native = rt.host.elab().m.realization_environment(imported);
    let module_file = rt.host.elab().module_file;
    let mut view = View::capture(&mut rt.host.exts);
    let version = exts_version(env_exts(env)?)?;
    if version > 0 && version & FROZEN == 0 {
        for (&i, s) in &rt.host.exts.versions[version - 1] {
            inc(s.0);
            if let Some(old) = view.base.insert(i, s.0) { dec(old); }
        }
    }
    let checked = checked_exts(rt, env)?;
    let checked_version = exts_version(checked)?;
    dec(checked);
    for (i, s) in version_states(rt, checked_version) {
        if rt.host.exts.checked_extensions.contains(&i) {
            inc(s.0);
            if let Some(old) = view.base.insert(i, s.0) { dec(old); }
        }
    }
    let mut records = super::super::RECORDS.with(|r| r.borrow().clone());
    if imported {
        let current = rt.host.elab().m.st_ref().names.display(module);
        if let Some(&image) = rt.host.exts.module_indices.get(&current) {
            if let Some(visible) = &mut view.visible { visible.remove(&image); }
        }
        view.project.retain(|(m, _)| m != &current);
        view.order.retain(|(m, _)| m != &current);
        records.remove(&current);
        for (_, state) in view.base.drain() { dec(state); }
        view.initial.clear();
        view.replay_local.clear();
        for (_, (extension, _)) in view.applied.drain() { dec(extension); }
        view.carried.clear();
        view.layers_ready = false;
        view.swap(&mut rt.host.exts);
        let outer_records = super::super::RECORDS.with(|r| r.replace(records.clone()));
        ensure_import_layers(rt);
        super::super::RECORDS.with(|r| r.replace(outer_records));
        view.swap(&mut rt.host.exts);
    }
    for s in view.base.values_mut() {
        let value = owned(rt, *s)?;
        dec(*s);
        *s = value;
    }
    let id = rt.host.exts.realizations.contexts.len() + 1;
    let epoch = env_epoch(env);
    assert!(epoch <= EPOCH_MASK && id < 1 << 31);
    // The template owns only earlier contexts. Its scoped fields are installed in returned environments,
    // whose leases own this context without a reference back from the context to itself.
    let template = State(scoped_environment(rt, env, epoch, 0));
    let context = Rc::new(Context { module, module_file, native, records, view, template, id, epoch });
    rt.host.exts.realizations.contexts.push(Rc::downgrade(&context));
    Ok(scoped_environment(rt, context.template.0, epoch, id))
}

fn scoped_environment<C: Core>(rt: &Rt<H<C>>, env: O, epoch: usize, id: usize) -> O {
    unsafe {
        let kenv = ctor_get(ctor_get(env, 0), 0);
        let kcopy = copy_ctor(kenv);
        dec(ctor_get(kcopy, 0));
        ctor_set(kcopy, 0, constants_object(rt, id << SCOPE_BITS | epoch));
        dec(ctor_get(kcopy, 2));
        ctor_set(kcopy, 2, module_scope(rt, id));
        dec(ctor_get(kcopy, 3));
        let exts = rt.host.exts.version_object(if id == 0 { 0 } else { FROZEN | id });
        ctor_set(kcopy, 3, exts);
        inc(kcopy);
        inc(kcopy);
        let base = mk(0, &[kcopy, kcopy], 0);
        let copy = copy_ctor(env);
        dec(ctor_get(copy, 0)); ctor_set(copy, 0, base);
        dec(ctor_get(copy, 1)); inc(exts); ctor_set(copy, 1, exts);
        dec(ctor_get(copy, 2)); ctor_set(copy, 2, alloc_cell(TASK, kcopy, bx(0)));
        copy
    }
}

pub(super) fn with_scope<C: Core, T>(rt: &mut Rt<H<C>>, id: usize, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    if id == 0 || rt.host.exts.realizations.active == id { return f(rt); }
    isolated_scope(rt, id, f)
}

fn isolated_scope<C: Core, T>(rt: &mut Rt<H<C>>, id: usize, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let ctx = rt.host.exts.realizations.context(id);
    let core = rt.host.elab().m.fork_realization(&ctx.native);
    let mut elab = crate::elab::Elab::new(core);
    elab.module = ctx.module;
    elab.module_file = ctx.module_file;
    let outer = std::mem::replace(&mut rt.host.elab, &mut elab);
    let mut view = ctx.view.clone();
    let env = State(scoped_environment(rt, ctx.template.0, ctx.epoch, ctx.id));
    view.envs.insert(ctx.module.0, env);
    view.swap(&mut rt.host.exts);
    let records = super::super::RECORDS.with(|r| r.replace(ctx.records.clone()));
    let active = std::mem::replace(&mut rt.host.exts.realizations.active, id);
    let scopes = &mut rt.host.exts.realizations;
    scopes.next_invocation = scopes.next_invocation.checked_add(1).expect("realization context identities");
    assert_ne!(scopes.next_invocation, ESCAPED_CONTEXT);
    let invocation = std::mem::replace(&mut scopes.invocation, scopes.next_invocation);
    let mut names = super::super::handles::Handles::default();
    rt.host.hs.swap_context(&mut names);
    let fns = rt.host.sync.f;
    let sync = std::mem::replace(&mut rt.host.sync, super::super::state::Sync::new(fns));
    let reducibility = std::mem::take(&mut rt.host.reducibility);
    let grind = std::mem::take(&mut rt.host.grind_simprocs);
    let command = std::mem::replace(&mut rt.host.command, false);
    let core_state = rt.host.core_state.take();
    let realizing = std::mem::take(&mut rt.host.realizing);
    let adds_native = rt.host.adds_native.take();
    let off = std::mem::take(&mut rt.host.realizations_off);
    let result = super::super::state::initial(rt, &[]).and_then(|initial| {
        dec(initial);
        f(rt)
    });
    rt.host.realizations_off = off;
    rt.host.adds_native = adds_native;
    rt.host.realizing = realizing;
    rt.host.core_state = core_state;
    rt.host.command = command;
    rt.host.grind_simprocs = grind;
    rt.host.reducibility = reducibility;
    rt.host.sync.end_declaration();
    rt.host.sync = sync;
    rt.host.hs.swap_context(&mut names);
    names.end_declaration();
    rt.host.exts.realizations.active = active;
    rt.host.exts.realizations.invocation = invocation;
    super::super::RECORDS.with(|r| r.replace(records));
    rt.host.exts.forget_terms();
    for (_, s) in rt.host.exts.base.drain() { dec(s); }
    for (_, (p, _)) in rt.host.exts.applied.drain() { dec(p); }
    view.swap(&mut rt.host.exts);
    rt.host.elab = outer;
    rt.host.elab().m.restore_realization(elab.m);
    result
}

pub(super) fn with_constants<C: Core, T>(rt: &mut Rt<H<C>>, consts: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    with_scope(rt, constants_data(consts) >> SCOPE_BITS, f)
}

pub(super) fn with_environment<C: Core, T>(rt: &mut Rt<H<C>>, env: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    with_scope(rt, scope(env), f)
}

/// A write to a saved environment creates a new branch, leaving its declaration-time context intact.
pub(super) fn with_core_environment<C: Core>(rt: &mut Rt<H<C>>, state: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<u64>) -> R<u64> {
    let env = unsafe { ctor_get(*cell_val(state), 0) };
    let id = scope(env);
    if id == 0 || rt.host.exts.realizations.active == id { return f(rt); }
    isolated_scope(rt, id, |rt| {
        let result = f(rt)?;
        let env = unsafe { ctor_get(*cell_val(state), 0) };
        let branch = freeze(rt, env, false)?;
        unsafe {
            let old = *cell_val(state);
            let copy = if is_exclusive(old) { old } else { copy_ctor(old) };
            if copy != old { dec(old); }
            dec(ctor_get(copy, 0));
            ctor_set(copy, 0, branch);
            *cell_val(state) = copy;
        }
        Ok(result)
    })
}

fn context_lookup<C: Core>(rt: &mut Rt<H<C>>, map: O, name: O) -> R<O> {
    let f = rt.host.fns.realization_helpers[0];
    inc(map); inc(name);
    helper(rt, f, &[map, name])
}

pub(super) fn initialize<C: Core>(rt: &mut Rt<H<C>>, module: Name, env: O) -> R<O> {
    let f = rt.host.fns.realization_helpers[1];
    let map = helper(rt, f, &[bx(0)])?;
    let env = unsafe { let copy = copy_ctor(env); dec(ctor_get(copy, 6)); ctor_set(copy, 6, map); copy };
    let _initial = State(env);
    // Imported contexts are shared by every branch of this module's environment.
    let context = if let Some(ctx) = rt.host.exts.realizations.imported.get(&module.0) { ctx.0 } else {
        let saved = freeze(rt, env, true)?;
        let opts = super::super::options::imported(rt)?;
        inc(map);
        let ref_ = unsafe { alloc_cell(REF, map, bx(0)) };
        let ctx = mk(0, &[saved, opts, ref_], 0);
        rt.host.exts.realizations.imported.insert(module.0, State(ctx));
        ctx
    };
    let copy = unsafe { let copy = copy_ctor(env); dec(ctor_get(copy, 5)); inc(context); ctor_set(copy, 5, some(context)); copy };
    Ok(copy)
}

pub(super) fn enabled<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (env, name) = (a[0] as O, a[1] as O);
    if with_environment(rt, env, |rt| lean_module_idx(rt, name))?.is_some() { return Ok(1); }
    let out = context_lookup(rt, unsafe { ctor_get(env, 6) }, name)?;
    let enabled = !is_scalar(out);
    dec(out);
    Ok(enabled as u64)
}

pub(super) fn enable<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (env, name) = (a[0] as O, a[2] as O);
    // Lean checks the declaration and async branch, and constructs the context and its map reference.
    let f = rt.host.fns.realization_helpers[2];
    for (p, &arg) in rt.fns[f as usize].head.as_ref().expect("realization signature").params.iter().zip(a) {
        if p.ty.is_obj() && !p.borrow { inc(arg as O); }
    }
    let result = rt.call_ir(f, a)? as O;
    let (before, after) = unsafe { (ctor_get(env, 6), ctor_get(result, 6)) };
    if before == after { return Ok(result as u64); }
    let out = context_lookup(rt, after, name)?;
    let context = unsafe { ctor_get(out, 0) };
    let saved = freeze(rt, env, false)?;
    let context = unsafe {
        let c = copy_ctor(context);
        dec(ctor_get(c, 0)); ctor_set(c, 0, saved);
        c
    };
    dec(out);
    let f = rt.host.fns.realization_helpers[3];
    for x in [after, name] { inc(x); }
    let map = helper(rt, f, &[after, name, context])?;
    let copy = unsafe { let c = copy_ctor(result); dec(ctor_get(c, 6)); ctor_set(c, 6, map); c };
    dec(result);
    Ok(copy as u64)
}

pub(super) fn modules_contains<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    if a.len() < 2 { return rt.fallback(a); }
    let (map, name) = (a[a.len() - 2] as O, a[a.len() - 1] as O);
    if is_scalar(map) || unsafe { tag(map) != EXTERNAL || external_kind(map) != K_MODULES } {
        return rt.fallback(a);
    }
    with_scope(rt, module_scope_id(map), |rt| Ok(lean_module_idx(rt, name)?.is_some() as u64))
}

pub(super) fn value<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    // Specialization can remove dictionaries; the environment, constant, key, action and world remain.
    // Closed values and internal lambdas share the specialization prefix, but are not cache calls.
    if a.len() < 5 { return rt.fallback(a); }
    let env = a[a.len() - 5] as O;
    let head = rt.fns[rt.current() as usize].head.as_ref().expect("a realization function");
    if !head.params[a.len() - 5].ty.is_obj() || is_scalar(env)
        || unsafe { tag(env) != 0 || ctor_num_objs(env) != 8 } { return rt.fallback(a); }
    let key_index = a.len() - 3;
    let action_index = a.len() - 2;
    let key = owned(rt, a[key_index] as O)?;
    let action = a[action_index] as O;
    let f = rt.host.fns.realization_helpers[4];
    let closure = unsafe { alloc_closure(f as usize, 4, 1) };
    inc(action);
    unsafe { *closure_args(closure) = action; }
    let mut args = a.to_vec();
    args[key_index] = key as u64;
    args[action_index] = closure as u64;
    // Lean selects the declaration-time context, owns the promise map, and resets the heartbeat count.
    let result = rt.fallback(&args);
    dec(key); dec(closure);
    result
}

pub(super) fn isolated<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let (env, opts) = (a[1] as O, a[2] as O);
    let id = scope(env);
    if id == 0 { return trap("a realization needs a declaration-time environment"); }
    // The cache retains the result, not the action. Copy captured local handles only on a miss, while
    // their caller's native name maps are still active.
    let action = owned(rt, a[0] as O)?;
    let result = isolated_scope(rt, id, |rt| {
        let hygiene = rt.host.elab().m.opts().hygiene;
        *rt.host.elab().m.opts_mut() = native_options(rt, opts)?;
        rt.host.elab().m.opts_mut().hygiene = hygiene;
        inc(opts);
        super::super::options::with_inherited(rt, opts, |rt| {
            inc(action); inc(env); inc(opts);
            let result = rt.apply(action, &[env, opts, a[3] as O])?;
            let result_owned = owned(rt, result);
            dec(result);
            result_owned.map(|x| x as u64)
        })
    });
    dec(action);
    result
}

/// Decode an immutable option snapshot once while it remains the last one used by a realization.
fn native_options<C: Core>(rt: &mut Rt<H<C>>, opts: O) -> R<crate::meta::Opts> {
    if let Some(cached) = &rt.host.exts.realizations.native_options && cached.source == opts {
        return Ok(cached.value);
    }
    let f = rt.host.fns.realization_helpers[5];
    let values = rt.call_borrowing(f, &[opts as u64])? as O;
    let mut value = crate::meta::Opts::default();
    for (i, key) in ["backward.isDefEq.respectTransparency", "backward.isDefEq.respectTransparency.types",
        "maxSynthPendingDepth", "autoImplicit", "relaxedAutoImplicit", "match.ignoreUnusedAlts", "Elab.async",
        "maxHeartbeats", "synthInstance.maxHeartbeats"].iter().enumerate() {
        value.set(key, unsafe { str_ref(array_get(values, i)) });
    }
    dec(values);
    inc(opts);
    rt.host.exts.realizations.native_options = Some(NativeOptions { source: opts, value });
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn realization_context_lives_with_its_environment_fields() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let rt = &mut layer.rt;
            rt.host.elab = &mut elab;
            let env = environment(rt, Name::ANON).unwrap();
            let frozen = State(freeze(rt, env.0, false).unwrap());
            let id = scope(frozen.0);
            let context = rt.host.exts.realizations.contexts[id - 1].clone();
            let kernel = unsafe { ctor_get(ctor_get(frozen.0, 0), 0) };
            let constants = State::retain(unsafe { ctor_get(kernel, 0) });
            let modules = State::retain(unsafe { ctor_get(kernel, 2) });
            let extensions = State::retain(env_exts(frozen.0).unwrap());
            drop(frozen);
            assert!(context.upgrade().is_some());
            with_scope(rt, id, |rt| {
                assert_eq!(rt.host.exts.realizations.active, id);
                check_env(environment(rt, Name::ANON)?.0)
            }).unwrap();
            drop(constants);
            drop(modules);
            assert!(context.upgrade().is_some());
            drop(extensions);
            rt.host.exts.forget_terms();
            assert!(context.upgrade().is_none());
        }).unwrap().join().unwrap();
    }

    #[test]
    fn captured_views_share_history_and_leave_derived_caches_with_the_caller() {
        let mut exts = Exts::default();
        exts.epoch = 7;
        exts.added_at.insert(10, 3);
        exts.envs.insert(1, State(bx(11)));
        exts.consts.insert(2, bx(12));
        exts.found.insert(13);
        exts.checked_env = 14;
        exts.order = vec![("Dependency".into(), true)].into();
        let captured = View::capture(&mut exts);
        assert_eq!(captured.epoch, 7);
        assert_eq!(captured.added_at.get(&10), Some(&3));
        assert!(captured.envs.is_empty());
        assert!(captured.consts.is_empty());
        assert!(captured.found.is_empty());
        assert_eq!(captured.checked_env, 0);
        assert_eq!(exts.envs[&1].0, bx(11));
        assert_eq!(exts.consts[&2], bx(12));
        assert!(exts.found.contains(&13));
        assert_eq!(exts.checked_env, 14);
        assert_eq!(captured.order.as_ptr(), exts.order.as_ptr());
        exts.order.push(("Project".into(), false));
        assert_eq!(captured.order.len(), 1);
        exts.added_at.insert(10, 8);
        exts.added_at.insert(20, 9);
        assert_eq!(captured.added_at.get(&10), Some(&3));
        assert!(!captured.added_at.contains_key(&20));
    }

    #[test]
    fn discarded_realization_records_have_distinct_cache_identities() {
        std::thread::spawn(|| {
            super::super::super::set_imports(&[]);
            let initial = super::super::super::RECORDS.with(|r| r.borrow().clone());
            let record = |value| super::super::super::take_record(|| "Source".into(), &serde_json::json!({"reducibility": value}));
            record("reducible");
            let first = record_key("Source");
            super::super::super::RECORDS.with(|r| r.replace(initial));
            record("irreducible");
            let second = record_key("Source");
            assert_eq!(first.count, second.count);
            assert_ne!(first, second);
            let mut layers = ImportLayers::default();
            let a = layers.extend(0, ImportSource::Project("Source".into(), true, first));
            let b = layers.extend(0, ImportSource::Project("Source".into(), true, second));
            assert_ne!(a, b);
        }).join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH and lake build RealizeTests"]
    fn generic_realizations_keep_their_context_and_discard_computation_state() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["RealizeTests".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("LEAP_LEAN_PATH");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(vec![]), crate::info::Info::default()));
            layer.rt.host.elab = &mut elab;
            let rt = &mut layer.rt;
            let opts = super::super::super::options::caller(rt).unwrap() as O;
            let profile = rt.profile.replace(lean_rt::interp::Profile::new(u64::MAX, || 0));
            let original = native_options(rt, opts).unwrap();
            let calls = rt.profile.as_ref().unwrap().calls;
            assert_eq!(native_options(rt, opts).unwrap().max_synth_pending_depth, original.max_synth_pending_depth);
            assert_eq!(rt.profile.as_ref().unwrap().calls, calls);
            rt.profile = profile;
            rt.host.elab().scope.options.push(("maxSynthPendingDepth".into(), "9".into()));
            let changed = super::super::super::options::caller(rt).unwrap() as O;
            rt.host.elab().scope.options.pop();
            assert_eq!(native_options(rt, changed).unwrap().max_synth_pending_depth, 9);
            assert_eq!(native_options(rt, opts).unwrap().max_synth_pending_depth, original.max_synth_pending_depth);
            dec(changed); dec(opts);
            let state = mk_string("retained extension state");
            inc(state);
            let mut states = im::HashMap::new();
            states.insert(0, State(state));
            let version = rt.host.exts.push_version(states, 0);
            let index = exts_version(version).unwrap();
            let root = mk(0, &[version], 0);
            let retained = owned(rt, root).unwrap();
            dec(root);
            rt.host.exts.realizations.end_declaration();
            rt.host.exts.collect_versions();
            assert_eq!(unsafe { (*state).rc }, 2);
            assert_eq!(rt.host.exts.versions[index - 1][&0].0, state);
            dec(retained);
            rt.host.exts.collect_versions();
            assert!(rt.host.exts.versions[index - 1].is_empty());
            assert_eq!(unsafe { (*state).rc }, 1);
            dec(state);
            let tasks = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.tasks")).unwrap();
            let out = rt.call_borrowing(tasks, &[bx(0) as u64]).unwrap();
            dec(est_value(rt, out as O, "promise semantics").unwrap());
            let n = rt.host.elab().m.n("realizationFixture");
            let ty = rt.host.elab().m.st().prop();
            let ty = rt.host.elab().m.st().persist(ty).unwrap();
            rt.host.elab().m.env.push(crate::env::Const { name: n, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
            let key = rt.host.elab().m.new_mvar(ty, crate::meta::MKind::Natural);
            let key = expr(&mut rt.host, key);
            let closed = expr(&mut rt.host, ty);
            let first = mk(0, &[closed], 0);
            super::super::super::handles::make_lasting(&mut rt.host, first, bx(0)).unwrap();
            dec(first);
            inc(key);
            let reused = mk(0, &[key], 0);
            assert_eq!(reused, first);
            assert!(super::super::super::handles::make_lasting(&mut rt.host, reused, bx(0)).is_err());
            dec(reused);
            // A local handle beside a reference back to its parent requires a copied cyclic graph.
            unsafe {
                let reference = alloc_cell(REF, bx(0), bx(0));
                inc(key);
                let graph = mk(0, &[reference, key], 0);
                inc(graph); *cell_val(reference) = graph;
                let copy = owned(rt, graph).unwrap();
                assert_ne!(copy, graph);
                assert_eq!(ctor_get(copy, 0), reference);
                assert_eq!(*cell_val(reference), copy);
                assert_ne!(ctor_get(copy, 1), key);
                let old = *cell_val(reference); *cell_val(reference) = bx(0); dec(old);
                dec(copy); dec(graph);
            }
            let env_root = environment(rt, Name::ANON).unwrap();
            let env = env_root.0;
            let auxiliary = rt.host.elab().m.n("isolatedAuxiliary");
            rt.host.elab().m.aux.push(crate::env::Const { name: auxiliary, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false });
            let cached_index = usize::MAX >> 2;
            let cached = mk_string("captured extension state");
            rt.host.exts.base.insert(cached_index, cached);
            let frozen = freeze(rt, env, false).unwrap();
            let ext = mk(0, &[bx(cached_index)], 0);
            let invocation = rt.host.exts.realizations.next_invocation;
            let version = exts_version(env_exts(frozen).unwrap()).unwrap();
            assert_eq!(super::super::state(rt, ext, version).unwrap().0, cached);
            assert_eq!(built_state(rt, ext, frozen).unwrap().unwrap().0, cached);
            assert_eq!(rt.host.exts.realizations.next_invocation, invocation);
            dec(ext);
            let auxiliary = lean_name(&mut rt.host, auxiliary);
            let constant = lookup_constant(rt, frozen, auxiliary).unwrap().unwrap();
            assert_eq!(unsafe { tag(constant.0) }, 0);
            assert_eq!(unsafe { (*constant.0).rc }, 1);
            let map = unsafe { ctor_get(ctor_get(ctor_get(frozen, 0), 0), 0) };
            let from_map = constants_find(rt, map, auxiliary).unwrap().unwrap();
            assert_eq!(unsafe { tag(from_map.0) }, 0);
            assert_eq!(unsafe { (*from_map.0).rc }, 1);
            drop(constant);
            drop(from_map);
            let temporary = mk_string("isolated constant cache");
            inc(temporary);
            with_scope(rt, scope(frozen), |rt| {
                assert!(rt.host.exts.consts.insert(u32::MAX, temporary).is_none());
                Ok(())
            }).unwrap();
            assert_eq!(unsafe { (*temporary).rc }, 1);
            dec(temporary);
            let state = mk_string("isolated extension state");
            let descriptor = mk_string("isolated extension descriptor");
            inc(state);
            inc(descriptor);
            let retained = with_scope(rt, scope(frozen), |rt| {
                assert!(rt.host.exts.base.insert(usize::MAX, state).is_none());
                assert!(rt.host.exts.applied.insert(usize::MAX, (descriptor, 0)).is_none());
                Ok(State::retain(state))
            }).unwrap();
            assert_eq!(unsafe { (*state).rc }, 2);
            assert_eq!(unsafe { (*descriptor).rc }, 1);
            drop(retained);
            assert_eq!(unsafe { (*state).rc }, 1);
            dec(state);
            dec(descriptor);
            let borrowed = mk_string("isolated built-state lookup");
            inc(borrowed);
            let index = usize::MAX >> 1;
            let ext = mk(0, &[bx(index)], 0);
            let retained = with_scope(rt, scope(frozen), |rt| {
                assert!(rt.host.exts.base.insert(index, borrowed).is_none());
                Ok(built_state(rt, ext, frozen)?.unwrap())
            }).unwrap();
            assert_eq!(unsafe { (*borrowed).rc }, 2);
            drop(retained);
            assert_eq!(unsafe { (*borrowed).rc }, 1);
            dec(borrowed);
            dec(ext);
            let discarded = mk_string("failed realization extension state");
            inc(discarded);
            let result: R<()> = with_scope(rt, scope(frozen), |rt| {
                assert!(rt.host.exts.base.insert(usize::MAX, discarded).is_none());
                trap("realization fixture failure")
            });
            assert!(result.is_err());
            assert_eq!(unsafe { (*discarded).rc }, 1);
            dec(discarded);
            let f = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.asyncExtensions")).unwrap();
            let branch = rt.call_borrowing(f, &[env as u64, bx(0) as u64]).unwrap() as O;
            let completed = completed_environment(rt, env, branch).unwrap();
            let indices = changed_plain_extensions(rt, env, completed.0).unwrap();
            assert_eq!(indices.len(), 2);
            carry(rt, completed.0, &indices).unwrap();
            let f = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.checkAsyncExtensions")).unwrap();
            let out = rt.call_borrowing(f, &[env as u64, bx(0) as u64]).unwrap();
            dec(est_value(rt, out as O, "completed command extensions").unwrap());
            dec(branch);
            drop(completed);
            rt.host.exts.base.clear();
            let name = lean_name(&mut rt.host, n);
            let first = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.first")).unwrap();
            let args = [env as u64, name as u64, key as u64, bx(0) as u64];
            let out = rt.call_borrowing(first, &args).unwrap_or_else(|e| panic!("{e:?}: {}", rt.trap_frames())) as O;
            let out = est_value(rt, out, "realization first phase").unwrap();
            let retained = owned(rt, out).unwrap();
            dec(out);
            rt.host.hs.end_declaration();
            rt.host.sync.end_declaration();
            rt.host.exts.end_declaration();
            rt.host.elab().m.reset();
            dec(super::super::super::state::initial(rt, &[]).unwrap());
            let (env, key, result, level) = unsafe {
                let tail = ctor_get(retained, 1);
                let result = ctor_get(tail, 1);
                (ctor_get(retained, 0), ctor_get(tail, 0), ctor_get(result, 0), ctor_get(result, 1))
            };
            let second = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.second")).unwrap();
            let args = [env as u64, name as u64, key as u64, result as u64, level as u64, bx(0) as u64];
            let out = rt.call_borrowing(second, &args).unwrap() as O;
            let out = est_value(rt, out, "realization second phase").unwrap();
            dec(out);
            rt.host.hs.end_declaration();
            rt.host.sync.end_declaration();
            rt.host.exts.end_declaration();
            rt.host.elab().m.reset();
            dec(super::super::super::state::initial(rt, &[]).unwrap());
            let third = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.third")).unwrap();
            let out = rt.call_borrowing(third, &[env as u64, name as u64, key as u64, bx(0) as u64]).unwrap() as O;
            dec(est_value(rt, out, "late mutable realization result").unwrap());
            dec(retained);
            let dir = std::env::temp_dir().join(format!("leap-realization-imports-{}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("modules.txt"), "RealizeTests\nSource\n").unwrap();
            std::fs::write(dir.join("imports.txt"), "\n0pa\n").unwrap();
            let records = [1, 1].map(|n| crate::env::ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, n] });
            std::fs::write(dir.join("modules.bin"), bytemuck::cast_slice(&records)).unwrap();
            std::fs::write(dir.join("dups.bin"), []).unwrap();
            std::fs::write(dir.join("visibility.jsonl"), "{\"module\":true}\n{\"module\":true}\n").unwrap();
            let e = rt.host.elab();
            e.m.modules = Some(crate::modules::Modules::load(&dir, &mut e.m.st.names, &e.m.env));
            e.m.modules.as_mut().unwrap().reserve_constants(e.m.env.len());
            e.module = e.m.n("Source");
            e.module_file = true;
            e.m.enter_module(e.module);
            e.project_options.push(("maxRecDepth".into(), "321".into()));
            let module = e.module;
            enter_module(rt, &[("RealizeTests".into(), true), ("Source".into(), true)], &[("RealizeTests".into(), true)]);
            let env_root = environment(rt, module).unwrap();
            let env = env_root.0;
            let f = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.imported")).unwrap();
            let out = rt.call_borrowing(f, &[env as u64, name as u64, bx(0) as u64])
                .unwrap_or_else(|e| panic!("{e:?}: {}", rt.trap_frames()));
            dec(est_value(rt, out as O, "imported realizations").unwrap());
            let f = rt.find(lean_rt::images::mk_name("Leap.RealizeTests.importedBranch")).unwrap();
            let out = rt.call_borrowing(f, &[env as u64, bx(0) as u64])
                .unwrap_or_else(|e| panic!("{e:?}: {}", rt.trap_frames()));
            dec(est_value(rt, out as O, "imported environment branches").unwrap());
            std::fs::remove_dir_all(dir).unwrap();
            rt.host.elab = std::ptr::null_mut();
        }).unwrap().join().unwrap();
    }
}
