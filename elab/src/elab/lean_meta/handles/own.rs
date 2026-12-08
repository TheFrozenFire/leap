//! Lean objects that can outlive a native context. Lasting native handles remain shared; handles for local
//! variables become ordinary Lean constructors, preserving their Lean names after the native context is gone.
#![forbid(unsafe_code)]
use super::*;
use super::super::env::State;
use std::hash::BuildHasher as _;

/// Address-keyed set of owned Lean objects backed by `hashbrown::HashTable<Obj>` (8 B/bucket, matching
/// `FxHashSet<State>` without `unsafe`).
#[derive(Default)]
struct ObjSet(hashbrown::HashTable<Obj>);

#[inline(always)]
fn addr_hash(addr: usize) -> u64 {
    rustc_hash::FxBuildHasher.hash_one(addr)
}

impl ObjSet {
    #[inline(always)]
    fn len(&self) -> usize { self.0.len() }
    #[inline(always)]
    fn is_empty(&self) -> bool { self.0.is_empty() }
    #[inline(always)]
    fn clear(&mut self) { self.0.clear(); }
    #[inline(always)]
    fn contains_hashed(&self, h: u64, addr: usize) -> bool {
        self.0.find(h, |o| o.borrow().addr() == addr).is_some()
    }
    #[inline(always)]
    fn contains_addr(&self, addr: usize) -> bool {
        self.contains_hashed(addr_hash(addr), addr)
    }
    #[inline(always)]
    fn get(&self, addr: usize) -> Option<&Obj> {
        self.0.find(addr_hash(addr), |o| o.borrow().addr() == addr)
    }
    #[inline(always)]
    fn insert(&mut self, o: Ref<'_>) {
        let addr = o.addr();
        let h = addr_hash(addr);
        if let hashbrown::hash_table::Entry::Vacant(e) = self.0.entry(
            h,
            |x| x.borrow().addr() == addr,
            |x| addr_hash(x.borrow().addr()),
        ) {
            e.insert(o.to_owned());
        }
    }
    #[inline(always)]
    fn remove_addr(&mut self, addr: usize) -> Option<Obj> {
        match self.0.find_entry(addr_hash(addr), |x| x.borrow().addr() == addr) {
            Ok(entry) => Some(entry.remove().0),
            Err(_) => None,
        }
    }
    #[inline(always)]
    fn retain(&mut self, f: impl FnMut(&mut Obj) -> bool) {
        self.0.retain(f);
    }
}

#[derive(Default)]
pub(crate) struct Objects {
    /// Converted inputs by address: the input and the converted result, one reference owned each.
    stable: FxHashMap<usize, (Obj, Obj)>,
    /// Converted immutable graphs made persistent by their owners; their addresses cannot be recycled.
    persistent: super::persistent::Persistent,
    published: Published,
    /// Indexed immutable subgraphs whose values contain no runtime-specific handle or closure, by address.
    handoff_pure: ObjSet,
    pub(crate) versions: rustc_hash::FxHashSet<usize>,
    /// The extension versions whose states the declaration has made lasting, and those states' addresses. Each entry
    /// holds its version's object: a version's states change in place only while that object is exclusive, and the
    /// version's map holds its states.
    pub(crate) owned_versions: FxHashMap<usize, State>,
    pub(crate) owned_states: rustc_hash::FxHashSet<usize>,
}

impl Drop for Objects {
    fn drop(&mut self) { self.clear_memo(); }
}

/// Immutable compound values reachable from published extension states, by address. Each indexed address has
/// an owning reference, preventing pointer recycling and exclusive updates while it is recognized.
#[derive(Default)]
struct Published {
    zygote_nodes: ObjSet,
    nodes: ObjSet,
    live_after_sweep: usize,
}

/// Whether `o` is a handle of the declaration's terms.
fn local_handle(o: Ref<'_>) -> bool {
    matches!(kind_of(o), Some((K_EXPR | K_LEVEL, HandleSlot::Local(_))))
}

/// Whether `o` is an environment's extensions object.
fn extensions(o: Ref<'_>) -> bool {
    o.external_word().is_some_and(|(k, _)| k == super::super::env::K_EXTS)
}

impl Published {
    fn layer_for_lane(&mut self) {
        assert!(self.zygote_nodes.is_empty(), "a lane forked from a lane");
        self.zygote_nodes = std::mem::take(&mut self.nodes);
        self.live_after_sweep = 0;
    }

    #[inline(always)]
    fn contains(&self, o: Ref<'_>) -> bool {
        let addr = o.addr();
        let h = addr_hash(addr);
        self.nodes.contains_hashed(h, addr)
            || (!self.zygote_nodes.is_empty() && self.zygote_nodes.contains_hashed(h, addr))
    }

    #[inline]
    fn get(&self, addr: usize) -> Option<Obj> {
        self.nodes.get(addr).or_else(|| self.zygote_nodes.get(addr)).cloned()
    }

    fn retain(&mut self, o: Ref<'_>) {
        if !self.contains(o) { self.nodes.insert(o); }
    }

    /// Certify the root and shared subtrees. A compound with only one owner is reached by only one
    /// edge, so it needs no path entry and its parent keeps it alive. A cycle reachable from the
    /// root has a node with an incoming edge from within and from outside the cycle.
    fn immutable<const DELTA: bool>(&mut self, root: Ref<'_>, previous: Ref<'_>, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        let mut pending: smallvec::SmallVec<[(Ref<'_>, Ref<'_>, bool); 32]> = smallvec::smallvec![(root, previous, false)];
        let mut path_vec: smallvec::SmallVec<[usize; 32]> = smallvec::SmallVec::new();
        let mut path_set: Option<rustc_hash::FxHashSet<usize>> = None;
        let mut open: smallvec::SmallVec<[bool; 16]> = smallvec::SmallVec::new();
        let mut root_ok = true;
        let mark_failed = |open: &mut smallvec::SmallVec<[bool; 16]>, root_ok: &mut bool| {
            if let Some(top) = open.last_mut() { *top = false; } else { *root_ok = false; }
        };
        while let Some((o, prior, visited)) = pending.pop() {
            if visited {
                let addr = o.addr();
                if let Some(set) = &mut path_set {
                    set.remove(&addr);
                } else {
                    let popped = path_vec.pop();
                    debug_assert_eq!(popped, Some(addr));
                }
                let ok = open.pop().expect("open immutability frame");
                if ok {
                    if o.is_persistent() {
                        persistent.insert(addr);
                    } else {
                        self.nodes.insert(o);
                    }
                } else {
                    mark_failed(&mut open, &mut root_ok);
                }
                continue;
            }
            // A retained, certified predecessor already owns every immutable edge below it.
            if DELTA && o.same(prior) { continue; }
            // Check immutable image ranges and already-certified persistent addresses BEFORE reading
            // the count, so unfaulted `Section::Entries` / `Section::Ir` pages are never faulted in.
            let addr = o.addr();
            if images.contains(addr) || persistent.contains(addr) { continue; }
            let rc = o.ref_count();
            // The index owns a reference to each node, so an indexed node is never exclusive: its count is above 1, or
            // negative for one shared between threads (as a value published through a shared reference is).
            if rc != 1 && self.contains(o) { continue; }
            // Only the certification walk reads these fields. The root owns every visited edge.
            let fields = match o.graph_node() {
                lean_rt::obj::GraphNode::Compound(fields) => fields,
                lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk if rc <= 0 => continue,
                lean_rt::obj::GraphNode::Promise | lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk => {
                    mark_failed(&mut open, &mut root_ok);
                    continue;
                }
                lean_rt::obj::GraphNode::Task => {
                    let state = o.task_state();
                    if !(state.completed && state.converted && state.stable) { mark_failed(&mut open, &mut root_ok); }
                    continue;
                }
                lean_rt::obj::GraphNode::External if extensions(o) || local_handle(o) => {
                    mark_failed(&mut open, &mut root_ok);
                    continue;
                }
                _ => continue,
            };
            if fields.is_empty() { continue; }
            if o.same(root) || rc != 1 {
                if let Some(set) = &mut path_set {
                    if !set.insert(addr) { return false; }
                } else if path_vec.contains(&addr) {
                    return false;
                } else if path_vec.len() == 32 {
                    let mut set: rustc_hash::FxHashSet<usize> = path_vec.drain(..).collect();
                    set.insert(addr);
                    path_set = Some(set);
                } else {
                    path_vec.push(addr);
                }
                pending.push((o, Ref::scalar(0), true));
                open.push(true);
            }
            let prior_fields = if DELTA { prior.children_slice() } else { &[] };
            for (index, &field) in fields.iter().enumerate().rev() {
                if !field.is_scalar() {
                    let old = prior_fields.get(index).copied().unwrap_or(Ref::scalar(0));
                    pending.push((field, old, false));
                }
            }
        }
        root_ok
    }

    /// [`Self::collect`] once the index has doubled since the last one, which bounds the cost of sweeping within a
    /// module by the index's growth.
    fn collect_grown(&mut self, persistent: &mut super::persistent::Persistent) {
        if self.nodes.len() < self.live_after_sweep.saturating_mul(2).max(4096) { return; }
        self.collect(persistent);
    }

    /// Release the indexed nodes only the index still owns, and then those they alone kept. One pass over the index
    /// reads each node's header once.
    fn collect(&mut self, persistent: &mut super::persistent::Persistent) {
        let mut dead = Vec::new();
        self.nodes.retain(|node| {
            let b = node.borrow();
            if b.is_persistent() {
                persistent.insert(b.addr());
                return false;
            }
            if b.is_sole_reference() { dead.push(b.addr()); }
            true
        });
        let mut children = Vec::new();
        while let Some(address) = dead.pop() {
            if let Some(root) = self.nodes.remove_addr(address) {
                // Only indexed children remain alive after the parent is dropped.
                children.clear();
                children.extend(root.borrow().children_slice().iter().filter(|c| !c.is_scalar()).map(|c| c.addr()).filter(|&a| self.nodes.contains_addr(a)));
                drop(root);
                dead.extend(children.iter().copied().filter(|&a| self.nodes.get(a).is_some_and(|n| n.borrow().is_sole_reference())));
            }
        }
        self.live_after_sweep = self.nodes.len();
    }
}

enum Shape {
    Plain,
    Native { function: u32, scalar: Option<u64> },
    Ctor,
    Array,
    Closure,
    /// A cell, with whether it has a value and a function.
    Cell { value: bool, fun: bool },
    Task { convert: bool },
    Promise,
    Extensions,
}

struct Node<'s> {
    shape: Shape,
    children: smallvec::SmallVec<[Ref<'s>; 4]>,
}

/// An object's conversion: in progress, in progress with the shell a cycle refers to, or done.
enum Out {
    Pending,
    Shell(lean_rt::obj::Shell),
    Done(Obj),
}

impl Objects {
    fn clear_memo(&mut self) {
        for (_, (_, output)) in self.stable.drain() {
            let output = output.borrow();
            if !output.is_scalar() && output.ref_count() == 0 {
                self.persistent.insert(output.addr());
            }
        }
    }

    pub(crate) fn layer_for_lane(&mut self) {
        self.published.layer_for_lane();
    }

    pub(crate) fn end_declaration(&mut self) {
        self.owned_states.clear();
        self.owned_versions.clear();
        self.clear_memo();
        if self.published.nodes.len() >= self.published.live_after_sweep.saturating_mul(2).max(4096) {
            self.handoff_pure.retain(|o| {
                let rc = o.borrow().ref_count();
                rc == 0 || !matches!(rc, 2 | -2)
            });
        }
        self.published.collect_grown(&mut self.persistent);
        crate::shared::clear_map(&mut self.stable);
    }

    /// After a module, whose extension states the next one no longer reads: release what only the index keeps.
    pub(crate) fn end_module(&mut self) {
        self.end_declaration();
        self.handoff_pure.clear();
        self.published.collect(&mut self.persistent);
    }

    pub(crate) fn handoff_is_pure(&self, o: Ref<'_>) -> bool { self.handoff_pure.contains_addr(o.addr()) }

    /// A published node's reference in the index certifies its lifetime and immutable edges.
    pub(crate) fn handoff_remember_pure(&mut self, o: Ref<'_>) {
        if o.ref_count() == 0 || self.published.contains(o) {
            self.handoff_pure.insert(o);
        }
    }

    /// [`Objects::copy_immutable`], indexing the immutable compound values it meets as published, so that a later
    /// conversion skips them: a value a module converts many times (a realization's action, reaching much of the
    /// environment) is certified once.
    pub(crate) fn copy_immutable_indexed<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, true>(rt, root, Ref::scalar(0))
    }

    /// [`Objects::copy_immutable`]'s value, of `root`'s type.
    pub(crate) fn copy<C: Core, T: lean_rt::verified::Shape>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, T>) -> R<Obj<T>> {
        self.copy_immutable(rt, root.erase())?.0.downcast().or_else(trap)
    }

    /// The converted value, and whether no mutable cell or extension version can introduce local handles.
    pub(crate) fn copy_immutable<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, false>(rt, root, Ref::scalar(0))
    }

    /// Convert a value that outlives the declaration (an extension state, a logged message), indexing its immutable
    /// compound values as published.
    pub(crate) fn copy_published<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<Obj> {
        self.copy_graph::<_, true>(rt, root, Ref::scalar(0)).map(|(value, _)| value)
    }

    /// Convert a changed extension state. The previous state has already escaped the declaration,
    /// so physically shared parts can be retained, including cells with the runtime's escape barrier.
    pub(crate) fn copy_delta<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, true>(rt, root, previous)
    }

    /// An earlier import fold may be usable as an immutable predecessor. Raw import
    /// caches also hold transient results, so use the predecessor only with a certificate.
    pub(crate) fn copy_import<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<Obj> {
        let previous = if self.published.contains(previous) { previous } else { Ref::scalar(0) };
        self.copy_delta(rt, root, previous).map(|(value, _)| value)
    }

    /// The value written into a cell that outlives its invocation, after the cell's `previous` value (by address; may
    /// have been freed unless certified). A value the cell kept without converting it (written before the cell escaped)
    /// can hold local handles, so the previous value is a predecessor only with a certificate.
    pub(crate) fn copy_cell<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: usize) -> R<Obj> {
        let previous = self.published.get(previous);
        self.copy_delta(rt, root, previous.as_ref().map_or_else(|| Ref::scalar(0), Obj::borrow)).map(|(value, _)| value)
    }

    fn copy_graph<C: Core, const PUBLISH: bool>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool)> {
        let _meter = super::super::meters::enter(super::super::meters::Kind::Terms);
        if root.is_scalar() { return Ok((root.to_owned(), true)); }
        // This memo owns both graphs. Its entries are only a conversion shortcut; live realization values
        // and extension states keep their own references independently of the memo.
        if self.stable.len() >= 65536 { self.clear_memo(); }
        rt.host.hs.images.update(&rt.host.im);
        let key = root.addr();
        if rt.host.hs.images.contains(key) || self.persistent.contains(key) || self.published.contains(root) {
            return Ok((root.to_owned(), true));
        }
        if let Some((_, output)) = self.stable.get(&key) {
            return Ok((output.clone(), true));
        }
        if PUBLISH {
            let images = &mut rt.host.hs.images;
            let known_prior = !previous.is_scalar() && self.published.contains(previous);
            let stable = if known_prior {
                self.published.immutable::<true>(root, previous, images, &mut self.persistent)
            } else {
                self.published.immutable::<false>(root, Ref::scalar(0), images, &mut self.persistent)
            };
            if stable {
                return Ok((root.to_owned(), true));
            }
        }
        // Replacing a cell or an extension state can drop its old graph during this walk. The holder keeps
        // values extracted from mutable cells/tasks/promises alive while their addresses identify the conversion.
        let holder = lean_rt::obj::Holder::default();
        let mut values: FxHashMap<usize, (Out, bool)> = FxHashMap::default();
        let mut pending: smallvec::SmallVec<[(usize, Node); 16]> = smallvec::SmallVec::new();
        let mut stack: smallvec::SmallVec<[(Ref, Ref, bool); 32]> = smallvec::smallvec![(root, previous, false)];
        let value = |o: Ref<'_>, values: &FxHashMap<usize, (Out, bool)>| -> (Obj, bool) {
            // Immutable image and persistent subgraphs need no temporary ownership or value-table entry.
            match values.get(&o.addr()) {
                Some((Out::Done(v), immutable)) => (v.clone(), *immutable),
                Some((Out::Shell(shell), immutable)) => (shell.object(), *immutable),
                _ => (o.to_owned(), true),
            }
        };
        let result = (|| {
            while let Some((o, prior, ready)) = stack.pop() {
                if o.is_scalar() { continue; }
                let key = o.addr();
                if !ready {
                    if let Some((out, _)) = values.get_mut(&key) {
                        // A pending conversion is an ancestor whose immutable shell a cycle needs.
                        if matches!(out, Out::Pending) { *out = Out::Shell(lean_rt::obj::Shell::of(o)); }
                        continue;
                    }
                    if rt.host.hs.images.contains(key) || self.persistent.contains(key) || self.published.contains(o) {
                        continue;
                    }
                    if o.same(prior) && !matches!(o.object_kind(), ObjKind::Task | ObjKind::Promise) {
                        // A shared published subtree may still contain mutable cells.
                        values.insert(key, (Out::Done(o.to_owned()), false));
                        continue;
                    }
                    if let Some((_, output)) = self.stable.get(&key) {
                        values.insert(key, (Out::Done(output.clone()), true));
                        continue;
                    }
                    let mut children: smallvec::SmallVec<[Ref; 4]> = smallvec::SmallVec::new();
                    let shape = match o.object_kind() {
                        ObjKind::External if local_handle(o) => {
                            let (kind, id) = handle_id(o)?;
                            let st = rt.elab().m.st();
                            let closed = if kind == K_EXPR {
                                !st.ex.has_fvar(Expr(id)) && !st.ex.has_any_mvar(Expr(id))
                            } else { !st.lv.has_mvar(Level(id)) };
                            if closed {
                                // Publication owns a persistent handle. The live handle keeps its slot and projected fields.
                                let output = if kind == K_EXPR {
                                    let e = st.persist(Expr(id)).expect("a closed expression");
                                    expr(&mut rt.host, e)
                                } else {
                                    let l = st.lv.persist(Level(id)).expect("a closed level");
                                    level(&mut rt.host, l).erase()
                                };
                                values.insert(key, (Out::Done(output), true));
                                continue;
                            }
                            let t = case_tag(rt, o)?;
                            let n = if kind == K_EXPR { [1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3][t] }
                                else { [0, 1, 2, 2, 1, 1][t] };
                            for i in 0..n { children.push(proj(rt, o, i)?); }
                            let scalar = (kind == K_EXPR && matches!(t, tags::LAM | tags::FORALL | tags::LET))
                                .then(|| sproj(rt, o, n, 8)).transpose()?;
                            let function = if kind == K_EXPR { rt.host.hs.expr_ctor[t] } else { rt.host.hs.level_ctor[t] };
                            Shape::Native { function, scalar }
                        }
                        ObjKind::Ctor(_) if o.num_objs() > 0 => {
                            children.extend_from_slice(o.children_slice());
                            Shape::Ctor
                        }
                        ObjKind::Array => {
                            children.extend_from_slice(o.children_slice());
                            Shape::Array
                        }
                        ObjKind::Closure => {
                            children.extend_from_slice(o.children_slice());
                            Shape::Closure
                        }
                        ObjKind::Promise => {
                            children.extend(o.promise_task().map(|task| holder.keep(task)));
                            values.insert(key, (Out::Done(o.to_owned()), false));
                            Shape::Promise
                        }
                        ObjKind::Task => {
                            let state = o.task_state();
                            if !state.completed {
                                values.insert(key, (Out::Done(o.to_owned()), false));
                                continue;
                            }
                            let convert = !state.converted;
                            if !convert && state.stable {
                                Shape::Plain
                            } else {
                                if convert {
                                    assert_eq!(state.owner, rt.tasks.owner_id(), "an unpublished task belongs to this runtime");
                                }
                                children.push(holder.keep(o.task_result_owned().expect("a completed task's result")));
                                values.insert(key, (Out::Done(o.to_owned()), false));
                                Shape::Task { convert }
                            }
                        }
                        ObjKind::Ref | ObjKind::Thunk if o.ref_count() <= 0 => Shape::Plain,
                        ObjKind::Ref | ObjKind::Thunk => {
                            let (value, fun) = o.cell_contents().expect("an unshared cell");
                            let shape = Shape::Cell { value: value.is_some(), fun: fun.is_some() };
                            children.extend([value, fun].into_iter().flatten().map(|part| holder.keep(part)));
                            // Mutable cells keep their identity, including cycles through environments and
                            // promise maps. They and their ancestors are visited on every copy.
                            values.insert(key, (Out::Done(o.to_owned()), false));
                            shape
                        }
                        ObjKind::External if extensions(o) => Shape::Extensions,
                        _ => Shape::Plain,
                    };
                    if matches!(shape, Shape::Plain) {
                        values.insert(key, (Out::Done(o.to_owned()), true));
                        continue;
                    }
                    values.entry(key).or_insert((Out::Pending, false));
                    stack.push((o, prior, true));
                    let prior_fields = prior.children_slice();
                    for (i, &child) in children.iter().enumerate().rev() {
                        let old = if child.same(prior) { prior } else { prior_fields.get(i).copied().unwrap_or(Ref::scalar(0)) };
                        stack.push((child, old, false));
                    }
                    pending.push((key, Node { shape, children }));
                    continue;
                }
                let (pending_key, node) = pending.pop().expect("an object's children were visited");
                debug_assert_eq!(key, pending_key);
                // Mutable cells already have their identity in the value table.
                let mut shell = match &mut values.get_mut(&key).expect("a visited object").0 {
                    out @ Out::Shell(_) if !matches!(node.shape, Shape::Cell { .. }) => match std::mem::replace(out, Out::Pending) {
                        Out::Shell(shell) => Some(shell),
                        _ => unreachable!(),
                    },
                    _ => None,
                };
                let mut stable = !matches!(node.shape, Shape::Cell { .. } | Shape::Promise | Shape::Extensions);
                let mut unchanged = true;
                for &child in &node.children {
                    if child.is_scalar() { continue; }
                    if let Some((out, immutable)) = values.get(&child.addr()) {
                        stable &= *immutable;
                        unchanged &= matches!(out, Out::Done(v) if child.same(v.borrow()));
                    }
                }
                // Immutable nodes need a shell only when a child changes or a cycle needs its address.
                let compound = matches!(node.shape, Shape::Ctor | Shape::Array | Shape::Closure);
                let output = if compound && unchanged && (stable || shell.is_none()) {
                    o.to_owned()
                } else {
                    if shell.is_none() && !unchanged && compound {
                        shell = Some(lean_rt::obj::Shell::of(o));
                    }
                    let children: smallvec::SmallVec<[Obj; 4]> = node.children.iter().map(|&child| value(child, &values).0).collect();
                    match node.shape {
                        Shape::Native { function, scalar } => {
                            use lean_rt::typed::Value;
                            let args = children.into_iter().map(Value::Obj).chain(scalar.map(Value::Scalar)).collect();
                            rt.call_ir_values(function, args)?
                        }
                        Shape::Cell { value, fun } => {
                            let mut parts = children.into_iter();
                            let value = value.then(|| parts.next().expect("a cell's value"));
                            let fun = fun.then(|| parts.next().expect("a cell's function"));
                            o.escape_cell(value, fun);
                            o.to_owned()
                        }
                        Shape::Task { convert } => {
                            let result = children.into_iter().next().expect("a task's result");
                            if convert {
                                o.convert_task_result(rt.tasks.owner_id(), result, stable);
                            } else {
                                assert!(o.task_result_owned().is_some_and(|r| r.borrow().same(result.borrow())), "a shared task's result has lasting children");
                            }
                            o.to_owned()
                        }
                        Shape::Promise => o.to_owned(),
                        Shape::Extensions => {
                            super::super::env::own_extension_version(rt, self, o)?;
                            o.to_owned()
                        }
                        Shape::Ctor | Shape::Array | Shape::Closure => {
                            let mut shell = shell.expect("a changed compound's shell");
                            for (i, child) in children.into_iter().enumerate() { shell.set(i, child); }
                            shell.finish()
                        }
                        Shape::Plain => unreachable!("an atomic object has no changed children"),
                    }
                };
                let rc = o.ref_count();
                let out = output.borrow();
                if stable && o.same(out) && rc == 0 {
                    self.persistent.insert(key);
                } else if stable && PUBLISH && compound {
                    let shared = if o.same(out) { rc > 2 || rc < 0 } else { rc > 1 || rc < 0 };
                    if o.same(root) || shared {
                        self.published.retain(out);
                    }
                } else if stable {
                    self.stable.insert(key, (o.to_owned(), output.clone()));
                }
                values.insert(key, (Out::Done(output), stable));
            }
            Ok(value(root, &values))
        })();
        drop(values);
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn publication_indexes_roots_and_shared_subtrees() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let unique = Obj::ctor(0, [Obj::scalar(0)], 0);
        let unique_at = unique.borrow().addr();
        let shared = Obj::ctor(0, [unique], 0);
        let root = Obj::ctor(0, [shared.clone()], 0);

        assert!(published.immutable::<false>(root.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.nodes.contains_addr(root.borrow().addr()));
        assert!(published.nodes.contains_addr(shared.borrow().addr()));
        assert!(!published.nodes.contains_addr(unique_at));
        assert_eq!(shared.borrow().field(0).ref_count(), 1);

        let with_cell = Obj::ctor(0, [Obj::new_cell(Obj::scalar(7))], 0);
        with_cell.mark_persistent();
        assert!(published.immutable::<false>(with_cell.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(persistent.contains(with_cell.borrow().addr()));

        let sibling = Obj::ctor(0, [Obj::scalar(0)], 0);
        sibling.mark_mt();
        let sibling_at = sibling.borrow().addr();
        let mutable = Obj::ctor(0, [Obj::new_cell(Obj::scalar(0)), sibling], 0);
        assert!(!published.immutable::<false>(mutable.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(!published.nodes.contains_addr(mutable.borrow().addr()));
        assert!(published.nodes.contains_addr(sibling_at));
        drop((mutable, root, shared));
        published.collect(&mut persistent);
        assert!(published.nodes.is_empty());
    }

    #[test]
    fn publication_skips_and_collects_thread_shared_certified_subtrees() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let sub = Obj::ctor(0, [Obj::scalar(0)], 0);
        let first = Obj::ctor(0, [sub.clone()], 0);
        first.mark_mt();
        assert!(sub.borrow().ref_count() < 0);
        assert!(published.immutable::<false>(first.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.nodes.contains_addr(sub.borrow().addr()));
        drop(sub);
        // A later root sharing a certified subtree does not walk it again: this one holds a declaration's handle,
        // which would make the root mutable were it walked.
        let handle = lean_rt::obj::ExternalEntry::new(K_EXPR, LOCAL, 0);
        let indexed = Obj::ctor(0, [handle.object().to_owned()], 0);
        indexed.mark_mt();
        published.nodes.insert(indexed.borrow());
        let second = Obj::ctor(0, [indexed], 0);
        second.mark_mt();
        assert!(published.immutable::<false>(second.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        // Once only the index holds them, they are released.
        drop((first, second));
        published.collect(&mut persistent);
        assert!(published.nodes.is_empty());
    }

    #[test]
    fn publication_reuses_unindexed_children_of_its_predecessor() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let child = Obj::ctor(0, [Obj::scalar(0)], 0);
        let address = child.borrow().addr();
        let prior = Obj::ctor(0, [child, Obj::scalar(0)], 0);
        assert!(published.immutable::<false>(prior.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        let next = Obj::ctor(0, [prior.borrow().field(0).to_owned(), Obj::scalar(1)], 0);
        assert!(published.immutable::<true>(next.borrow(), prior.borrow(), &mut images, &mut persistent));
        assert!(!published.nodes.contains_addr(address));
        assert!(published.nodes.contains_addr(next.borrow().addr()));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn unchanged_unstable_compound_reuses_its_pointer_and_revisits_its_cell() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let mut objects = Objects::default();
            let cell = Obj::new_cell(Obj::scalar(0));
            let graph = Obj::ctor(0, [cell.clone()], 0);
            let first = objects.copy(rt, graph.borrow()).unwrap();
            let second = objects.copy(rt, first.borrow()).unwrap();
            assert!(first.borrow().same(graph.borrow()) && second.borrow().same(graph.borrow()));

            let term = rt.elab().m.st().nat_lit(19);
            cell.borrow().set_cell(expr(&mut rt.host, term));
            let third = objects.copy(rt, graph.borrow()).unwrap();
            assert!(third.borrow().same(graph.borrow()));
            assert_eq!(cell.borrow().cell_context(), ESCAPED_CONTEXT);
            let value = cell.borrow().cell_contents().unwrap().0.unwrap();
            assert_eq!(kind_of(value.borrow()).map(|(k, _)| k), Some(K_EXPR));
            drop((value, third, second, first, graph, cell));
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    fn dropping_conversion_memos_preserves_live_values_and_extension_traversals() {
        let input = Obj::string("input");
        let output = Obj::string("output");
        let mut objects = Objects::default();
        objects.stable.insert(input.borrow().addr(), (input.clone(), output.clone()));
        objects.versions.insert(7);
        objects.clear_memo();
        assert_eq!(input.borrow().ref_count(), 1);
        assert_eq!(output.borrow().ref_count(), 1);
        assert_eq!(output.borrow().str(), "output");
        assert!(objects.versions.contains(&7));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn lasting_roots_reuse_immutable_graphs_and_revisit_mutable_cells() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let mut objects = Objects::default();
            let term = rt.elab().m.st().nat_lit(19);
            let local = expr(&mut rt.host, term);
            let saved = objects.copy(rt, local.borrow()).unwrap();
            let (_, id) = handle_id(saved.borrow()).unwrap();
            objects.end_declaration();
            rt.host.hs.end_declaration();
            drop(local);
            rt.host.hs.collect_lasting();
            assert_eq!(to_expr(&mut rt.host, saved.borrow()).unwrap(), Expr(id));
            drop(saved);
            rt.host.hs.collect_lasting();
            assert!(!rt.host.hs.lasting.contains_key(&id));

            let immutable = Obj::ctor(0, [Obj::string("immutable imported state")], 0);
            let converted = objects.copy(rt, immutable.borrow()).unwrap();
            assert!(converted.borrow().same(immutable.borrow()));
            converted.mark_persistent();
            objects.end_declaration();
            assert!(objects.persistent.contains(converted.borrow().addr()));
            assert!(objects.copy(rt, immutable.borrow()).unwrap().borrow().same(immutable.borrow()));
            assert!(objects.stable.is_empty());

            let imported = Obj::ctor(0, [Obj::string("persistent immutable state")], 0);
            imported.mark_persistent();
            assert!(objects.copy(rt, imported.borrow()).unwrap().borrow().same(imported.borrow()));
            assert!(objects.persistent.contains(imported.borrow().addr()));
            assert!(objects.stable.is_empty());

            let zero = level(&mut rt.host, crate::level::LevelStore::ZERO).erase();
            let owned_zero = objects.copy(rt, zero.borrow()).unwrap();
            objects.end_declaration();
            drop((owned_zero, zero));

            let cell = Obj::new_cell(Obj::scalar(0));
            let graph = Obj::ctor(0, [immutable.clone(), cell.clone()], 0);
            // A graph with a mutable cell is not certified: a later copy revisits the cell.
            let first = objects.copy(rt, graph.borrow()).unwrap();
            objects.end_declaration();
            assert!(!objects.persistent.contains(first.borrow().addr()));
            let ty = rt.elab().m.st().prop();
            let term = rt.elab().m.new_mvar(ty, crate::meta::MKind::Natural);
            // Replacing the ref's contents releases the original record. Projecting the application
            // then allocates its metavariable handle in the same size class as that record.
            let record = Obj::ctor(0, [Obj::new_cell(Obj::scalar(0)), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0),
                Obj::scalar(0), Obj::scalar(0), Obj::scalar(0)], 0);
            let argument = rt.elab().m.st().persist(ty).unwrap();
            let app = rt.elab().m.st().app(term, argument);
            let roots = Obj::ctor(0, [Obj::new_cell(record), expr(&mut rt.host, app)], 0);
            let saved = objects.copy(rt, roots.borrow()).unwrap();
            let saved_app = saved.borrow().field(1);
            assert_eq!(saved_app.field(0).tag(), tags::MVAR as u8);
            assert_eq!(to_expr(&mut rt.host, saved_app).unwrap(), app);
            drop((saved, roots));

            cell.borrow().set_cell(expr(&mut rt.host, term));
            let second = objects.copy(rt, first.borrow()).unwrap();
            assert_eq!(cell.borrow().cell_context(), ESCAPED_CONTEXT);
            let value = second.borrow().field(1).cell_contents().unwrap().0.unwrap();
            assert_eq!(value.borrow().tag(), tags::MVAR as u8);

            let recursive_cell = Obj::new_cell(Obj::scalar(0));
            let recursive = Obj::ctor(0, [recursive_cell.clone(), expr(&mut rt.host, term)], 0);
            recursive_cell.borrow().set_cell(recursive.clone());
            let copied = objects.copy(rt, recursive.borrow()).unwrap();
            assert!(!copied.borrow().same(recursive.borrow()));
            assert!(recursive_cell.borrow().cell_contents().unwrap().0.unwrap().borrow().same(copied.borrow()));
            assert!(copied.borrow().field(0).same(recursive_cell.borrow()));
            assert_eq!(copied.borrow().field(1).tag(), tags::MVAR as u8);
            recursive_cell.borrow().set_cell(Obj::scalar(0));
            drop((copied, recursive, recursive_cell));
            objects.end_declaration();
            rt.host.hs.end_declaration();
            assert_eq!(value.borrow().tag(), tags::MVAR as u8);
            drop((value, second, graph, first, cell, immutable));
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
