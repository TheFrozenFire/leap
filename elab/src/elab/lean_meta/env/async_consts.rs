//! `Environment.asyncConstsMap`: the current module's constants as Lean's elaboration added them, in each visibility
//! level's collection (`AsyncConsts`), which `Environment.getLocalConstantInfos` walks.
//!
//! The engine's environments make the field a `VisibilityMap` of two views, external objects that stand for the
//! collections of the constants an environment's constants object sees ([`async_entries`]) and materialize them when
//! Lean code first reads one: `Leap.addAsyncConsts` adds them with Lean's `AsyncConsts.add`. A collection Lean code made
//! itself (`Environment.addDeclCore` adding to the one it read) is the base the view of the next constants object adds
//! what it lacks to. The view table keeps a reference to every view Lean code can reach, so that the IR's in-place
//! updates (`reset`) never take a view for a constructor of their own; a view only the table holds is released.

use super::*;

/// External objects standing for one level's collection of `asyncConstsMap` (`AsyncConsts`).
pub const K_ASYNC_CONSTS: usize = 17;

struct View {
    /// The constants object whose constants the collection has (owned).
    consts: O,
    public: bool,
    /// The collection Lean code made that the constants are added to (owned), or null.
    base: O,
    /// The materialized collection of a view with a base (owned), or null, with the revision of the native constant
    /// index it was made at; a view without one shares its constants object's (`Constants::async_consts`).
    materialized: std::cell::Cell<(usize, O)>,
    retired: std::rc::Rc<std::cell::RefCell<Vec<O>>>,
}

unsafe fn drop_view(data: usize) {
    let view = unsafe { Box::from_raw(data as *mut View) };
    let mut retired = view.retired.borrow_mut();
    for o in [view.consts, view.base, view.materialized.get().1] {
        if !o.is_null() { retired.push(o); }
    }
}

fn view_of(o: O) -> Option<&'static View> {
    (!is_scalar(o) && unsafe { tag(o) == EXTERNAL && external_kind(o) == K_ASYNC_CONSTS })
        .then(|| unsafe { &*(external_data(o) as *const View) })
}

/// The last collection materialized without a base at each level, with the constants it has: a later one that extends
/// them adds only the rest.
pub(super) struct Cached {
    module: u32,
    entries: Vec<EntryKey>,
    value: State,
}

/// A constant of the collection: its name and native index, with those of its branch's constants.
#[derive(PartialEq, Eq, Clone)]
pub(super) struct EntryKey {
    constant: (Name, Option<usize>),
    branch: Vec<(Name, Option<usize>)>,
}

/// `asyncConstsMap` (a `VisibilityMap AsyncConsts`, owned) of an environment with constants `consts` (borrowed) whose
/// collections were those of `previous` (borrowed), or none for a scalar.
pub(super) fn async_consts_map(exts: &mut Exts, consts: Ref<'_>, previous: Ref<'_>) -> Obj {
    let consts = consts.raw();
    let mut levels = [bx(0); 2];
    for (public, level) in levels.iter_mut().enumerate() {
        let base = base_of(if previous.is_scalar() { previous.raw() } else { previous.field(public).raw() });
        if !base.is_null() { inc(base); }
        inc(consts);
        let view = View { consts, public: public == 1, base, materialized: std::cell::Cell::new((0, std::ptr::null_mut())),
            retired: exts.retired_objects.clone() };
        let o = unsafe { alloc_external_owned(K_ASYNC_CONSTS, Box::into_raw(Box::new(view)) as usize, drop_view) };
        exts.async_views.push(State::retain(o));
        *level = o;
    }
    let [private, public] = levels.map(|o| State(o).into_obj());
    Obj::ctor(0, [private, public], 0)
}

/// The base a collection `level` (borrowed) of an environment's `asyncConstsMap` gives the collections that follow it
/// (borrowed): a view's base, the collection Lean code made, or null for none.
fn base_of(level: O) -> O {
    if is_scalar(level) { return std::ptr::null_mut(); }
    match view_of(level) {
        Some(view) => view.base,
        None => level,
    }
}

/// `asyncConstsMap` (borrowed) as an environment template keeps it, without the constants objects of its views.
pub(super) fn template_async_consts_map(map: Ref<'_>) -> Obj {
    let [private, public] = [0, 1].map(|i| {
        let base = base_of(map.field(i).raw());
        if base.is_null() { Obj::scalar(0) } else { State::retain(base).into_obj() }
    });
    Obj::ctor(0, [private, public], 0)
}

/// Whether the collection of `asyncConstsMap` environment `env` (borrowed) reads is one the engine makes, whose constants
/// report no extension states (`AsyncConst.exts?`) and are not realized on another branch (`isRealized`).
pub(super) fn reports_no_states(env: O) -> bool {
    let level = unsafe { ctor_num_objs(env) == 8 }.then(|| unsafe { ctor_get(ctor_get(env, 3), usize::from(exporting(crate::elab::lean_meta::boundary::lent(env)))) });
    level.and_then(view_of).is_some_and(|view| view.base.is_null())
}

/// Field `i` of the collection view `o` (borrowed; the field is borrowed from it).
pub(in crate::elab::lean_meta) fn view_field<C: Core>(rt: &mut Rt<H<C>>, o: O, i: usize) -> R<O> {
    let view = view_of(o).expect("a view of `asyncConstsMap`");
    let constants = unsafe { &*(external_data(view.consts) as *const Constants) };
    let cell = if view.base.is_null() { &constants.async_consts[view.public as usize] } else { &view.materialized };
    // The native elaborator adds constants the constants object sees without a new epoch.
    let made = super::realize::with_constants(rt, crate::elab::lean_meta::boundary::lent(view.consts), |rt| {
        let revision = rt.elab().m.env().revision();
        let (made_at, value) = cell.get();
        if !value.is_null() && made_at == revision { return Ok(None); }
        Ok(Some((revision, materialize(rt, view)?)))
    })?;
    if let Some(made) = made {
        let (_, old) = cell.replace(made);
        if !old.is_null() { view.retired.borrow_mut().push(old); }
    }
    Ok(unsafe { ctor_get(cell.get().1, i) })
}

/// The collection of `view` (owned).
fn materialize<C: Core>(rt: &mut Rt<H<C>>, view: &View) -> R<O> {
    let level = view.public as usize;
    let entries = async_entries(rt, view.consts, view.public);
    let mut keys = Vec::with_capacity(entries.len());
    for (n, branch) in &entries {
        let constant = key(rt, *n);
        keys.push(EntryKey { constant, branch: branch.iter().map(|&b| key(rt, b)).collect() });
    }
    let module = rt.elab().module.0;
    let (from, done) = if !view.base.is_null() {
        inc(view.base);
        (view.base, 0)
    } else {
        let cached = match &rt.host.exts.async_cache[level] {
            Some(c) if c.module == module && keys.starts_with(&c.entries) => Some((c.value.clone(), c.entries.len())),
            _ => None,
        };
        match cached {
            Some((value, done)) => (value.into_object(), done),
            None => {
                let f = super::super::fun(rt, "_private.LeapMeta.0.Leap.emptyAsyncConsts");
                (rt.call(f, &[])? as O, 0)
            }
        }
    };
    let mut items = Vec::with_capacity(entries.len() - done);
    for (n, branch) in &entries[done..] {
        let info = async_constant(rt, view.consts, *n, view.public).expect("a constant of the collection");
        inc(info);
        let branch: Vec<O> = branch.iter().map(|&b| {
            let o = async_constant(rt, view.consts, b, view.public).expect("a constant of the branch");
            inc(o);
            o
        }).collect();
        items.push(mk(0, &[info, lean_rt::prims::array::mk_array(&branch)], 0));
    }
    let items = State(lean_rt::prims::array::mk_array(&items));
    let f = super::super::fun(rt, "_private.LeapMeta.0.Leap.addAsyncConsts");
    let value = rt.call_borrowing(f, &[from as u64, items.0 as u64]);
    dec(from);
    let value = value? as O;
    if view.base.is_null() {
        rt.host.exts.async_cache[level] = Some(Cached { module, entries: keys, value: State::retain(value) });
    }
    Ok(value)
}

fn key<C: Core>(rt: &mut Rt<H<C>>, n: Name) -> (Name, Option<usize>) {
    (n, rt.elab().m.env().index_of(n))
}

/// The constant `n` (borrowed) as an environment with constants `consts` at the given level sees it.
fn async_constant<C: Core>(rt: &mut Rt<H<C>>, consts: O, n: Name, public: bool) -> Option<O> {
    if kernel_only_binding(rt, crate::elab::lean_meta::boundary::lent(consts), n) { return None; }
    if let Some(value) = retired_constant(rt, crate::elab::lean_meta::boundary::lent(consts), n, public) { return value; }
    if rt.host.exts.hidden_at(crate::elab::lean_meta::boundary::lent(consts), n) { return None; }
    if !public { return constant_info(&mut rt.host, n); }
    if rt.elab().private_realizations.contains(&n) { return None; }
    public_constant(&mut rt.host, n)
}

/// The current module's constants an environment with constants `consts` sees at a level, as its collection has them:
/// in the order the module added them, each with its branch's constants, the theorem a branch elaborated where its
/// branch began (Lean adds it with `addConstAsync` before elaborating its proof) and the branch's constants only with
/// it.
fn async_entries<C: Core>(rt: &mut Rt<H<C>>, consts: O, public: bool) -> Vec<(Name, Vec<Name>)> {
    let module = rt.elab().module;
    let mut names = rt.elab().m.module_constants(module, true);
    // Constants this snapshot of the command retains that the native index no longer has, in the order they were
    // bound.
    let indexed: FxHashSet<Name> = names.iter().copied().collect();
    let constants = unsafe { &*(external_data(consts) as *const Constants) };
    let mut retained: Vec<(usize, Name)> = constants.bindings.iter()
        .filter(|&(&n, b)| b.module == module && !indexed.contains(&Name(n)))
        .map(|(&n, b)| (b.epoch, Name(n))).collect();
    retained.sort_unstable();
    names.extend(retained.into_iter().map(|(_, n)| n));
    let names = declaration_order(rt, names);
    let branches = rt.elab().proof_branches.clone();
    let mut theorem_of: FxHashMap<Name, Name> = FxHashMap::default();
    for &n in &names {
        if let Some(branch) = branches.get(&n) {
            for &b in branch.iter() { theorem_of.insert(b, n); }
        }
    }
    let mut out = Vec::new();
    let mut placed = FxHashSet::default();
    for n in names {
        let top = theorem_of.get(&n).copied().unwrap_or(n);
        if placed.contains(&top) || async_constant(rt, consts, top, public).is_none() { continue; }
        if top == n && !branches.contains_key(&n) {
            placed.insert(n);
            out.push((n, Vec::new()));
            continue;
        }
        if top != n && async_constant(rt, consts, n, public).is_none() { continue; }
        placed.insert(top);
        let branch = branches[&top].iter().copied().filter(|&b| async_constant(rt, consts, b, public).is_some()).collect();
        out.push((top, branch));
    }
    out
}

/// `names` in the order Lean's `addDecl` adds them: an inductive block's constants as `Declaration.getNames` lists them,
/// each type followed by its recursor and its constructors.
fn declaration_order<C: Core>(rt: &mut Rt<H<C>>, names: Vec<Name>) -> Vec<Name> {
    let present: FxHashSet<Name> = names.iter().copied().collect();
    let mut placed = FxHashSet::default();
    let mut out = Vec::with_capacity(names.len());
    for n in names {
        if !placed.insert(n) { continue; }
        let m = &rt.elab().m;
        let types = match m.find(n).map(|c| &c.kind) {
            Some(Kind::Induct { all, .. }) => all.clone(),
            Some(Kind::Ctor { induct, .. }) => match m.find(*induct).map(|c| &c.kind) {
                Some(Kind::Induct { all, .. }) => all.clone(),
                _ => Vec::new(),
            },
            Some(Kind::Rec { all, .. }) if all.iter().any(|&t| m.st_ref().names.find_str(t, "rec") == Some(n)) => all.clone(),
            _ => Vec::new(),
        };
        if types.is_empty() {
            out.push(n);
            continue;
        }
        let mut block = Vec::new();
        for t in types {
            let Some(Kind::Induct { ctors, .. }) = m.find(t).map(|c| &c.kind) else { continue };
            let rec = m.st_ref().names.find_str(t, "rec");
            block.extend([Some(t), rec].into_iter().flatten().chain(ctors.iter().copied()));
        }
        for b in block {
            if present.contains(&b) && (b == n || placed.insert(b)) { out.push(b); }
        }
    }
    out
}
