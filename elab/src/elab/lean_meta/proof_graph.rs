//! Immutable Lean extension values transported between proof runtimes.
use super::{MetaHost, handles, lend::Lend as _};
use crate::branch_terms::{BranchTerms, TermRoots};
use crate::core::Core;
use crate::expr::Expr;
use crate::level::Level;
use lean_rt::containers::{SendObjs, SendVerifier};
use lean_rt::interp::Rt;
use lean_rt::obj::{Obj, ObjKind, Ref};
use rustc_hash::{FxHashMap, FxHashSet};

/// Cross-step cache on the main thread for monotonic `BranchLeanGraph` captures.
/// Every cached source address is kept alive by `kept_source_roots` so addresses are never reused.
/// Thread-agnostic cache of verified pure subtrees (e.g. `FileMap`, `Options`, names) for `BranchInfoTrees`.
/// Unlike `GraphCaptureCache`, this never emits cross-step impure node IDs, so packets can be replayed on any thread.
#[derive(Default)]
pub(in crate::elab) struct PureNodeCache {
    pure_nodes: FxHashSet<usize>,
    kept_roots: Vec<Obj>,
}

impl PureNodeCache {
    pub(in crate::elab) fn len_roots(&self) -> usize { self.kept_roots.len() }
    pub(in crate::elab) fn clear(&mut self) {
        self.pure_nodes.clear();
        self.kept_roots.clear();
    }
}

#[derive(Default)]
pub(super) struct GraphCaptureCache {
    pure_nodes: FxHashSet<usize>,
    impure_nodes: FxHashMap<usize, u32>,
    next_impure_id: u32,
    kept_source_roots: Vec<Obj>,
}

/// A source graph held alive while its native term handles are remapped into a worker store.
pub(super) struct BranchLeanGraph {
    roots: SendObjs,
    image_roots: FxHashSet<usize>,
    shared_roots: FxHashSet<usize>,
    handles: Vec<(usize, bool)>,
    lazy_tries: FxHashMap<usize, usize>,
    reused_impure: FxHashMap<usize, u32>,
    save_impure: FxHashMap<usize, u32>,
    terms: BranchTerms,
    imported_functions: usize,
}

impl BranchLeanGraph {
    #[cfg(test)]
    pub(super) fn reuses(&self, o: Ref<'_>) -> bool { self.shared_roots.contains(&o.addr()) }

    pub(super) fn capture<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[Ref<'_>], refused_functions: &FxHashSet<u32>) -> Result<Self, String> {
        super::env::with_proof_objects(rt, |rt, objects| Self::capture_indexed(rt, objects, roots, refused_functions, None, None, None))
    }

    pub(super) fn capture_with_pure_cache<C: Core>(
        rt: &mut Rt<MetaHost<C>>,
        roots: &[Ref<'_>],
        refused_functions: &FxHashSet<u32>,
        verifier: &mut SendVerifier,
        pure_cache: &mut PureNodeCache,
    ) -> Result<Self, String> {
        super::env::with_proof_objects(rt, |rt, objects| {
            Self::capture_indexed(rt, objects, roots, refused_functions, Some(verifier), None, Some(pure_cache))
        })
    }

    pub(super) fn capture_with_cache<C: Core>(
        rt: &mut Rt<MetaHost<C>>,
        roots: &[Ref<'_>],
        refused_functions: &FxHashSet<u32>,
        verifier: &mut SendVerifier,
        cache: &mut GraphCaptureCache,
    ) -> Result<Self, String> {
        super::env::with_proof_objects(rt, |rt, objects| Self::capture_indexed(rt, objects, roots, refused_functions, Some(verifier), Some(cache), None))
    }

    fn capture_indexed<'a, C: Core>(
        rt: &mut Rt<MetaHost<C>>,
        objects: &mut handles::Objects,
        roots: &[Ref<'a>],
        refused_functions: &FxHashSet<u32>,
        verifier: Option<&mut SendVerifier>,
        mut cache: Option<&mut GraphCaptureCache>,
        mut pure_cache: Option<&mut PureNodeCache>,
    ) -> Result<Self, String> {
        let imported_fns = rt.imported_function_count();
        let mut seen = FxHashSet::default();
        let mut impure = FxHashSet::default();
        let mut image_roots = FxHashSet::default();
        let mut shared_roots = FxHashSet::default();
        let mut pending: Vec<(Ref<'a>, bool)> = roots.iter().map(|&o| (o, false)).collect();
        let mut handles = Vec::new();
        let mut send_replacements: FxHashMap<usize, Obj> = FxHashMap::default();
        let mut lazy_tries: FxHashMap<usize, usize> = FxHashMap::default();
        let mut reused_impure: FxHashMap<usize, u32> = FxHashMap::default();
        let mut refusals = FxHashSet::default();
        let mut terms = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        let mut newly_pure: Vec<usize> = Vec::new();
        let mut newly_impure_addrs: Vec<usize> = Vec::new();
        let mut lazy_orig_to_marker: Vec<(usize, usize)> = Vec::new();

        while let Some((o, ready)) = pending.pop() {
            if o.is_scalar() { continue; }
            let kind = o.object_kind();
            if ready {
                let local_closure = o.closure().is_some_and(|c| (c.fun_id() as usize) >= imported_fns);
                if local_closure || matches!(kind, ObjKind::External | ObjKind::Ref | ObjKind::Thunk | ObjKind::Task | ObjKind::Promise) {
                    if impure.insert(o.addr()) && cache.is_some() {
                        newly_impure_addrs.push(o.addr());
                    }
                    continue;
                }
                if o.children().any(|child| impure.contains(&child.addr())) {
                    if impure.insert(o.addr()) && cache.is_some() {
                        newly_impure_addrs.push(o.addr());
                    }
                } else {
                    objects.handoff_remember_pure(o);
                    if cache.is_some() || pure_cache.is_some() {
                        newly_pure.push(o.addr());
                    }
                }
                continue;
            }
            let handle_kind = o.external_word().map(|(k, _)| k & 0xff);
            let persistent = o.is_persistent();
            let root = persistent && handle_kind == Some(super::lazy_value::K_LAZY_EXPR);
            if root || (persistent && rt.host.hs.immutable_image_contains(&rt.host.im, o.addr())) {
                image_roots.insert(o.addr());
                continue;
            }
            if cache.as_deref().is_some_and(|c| c.pure_nodes.contains(&o.addr())) || pure_cache.as_deref().is_some_and(|p| p.pure_nodes.contains(&o.addr())) || objects.handoff_is_pure(o) {
                shared_roots.insert(o.addr());
                continue;
            }
            if let Some(prev_id) = cache.as_deref().and_then(|c| c.impure_nodes.get(&o.addr()).copied()) {
                impure.insert(o.addr());
                if !send_replacements.contains_key(&o.addr()) {
                    // Heap-allocated 0-child Send stub carrying the cached worker node ID by address.
                    let stub = Obj::ctor(0, [], 8);
                    reused_impure.insert(stub.borrow().addr(), prev_id);
                    send_replacements.insert(o.addr(), stub);
                }
                continue;
            }
            if !seen.insert(o.addr()) { continue; }
            pending.push((o, true));
            match kind {
                ObjKind::Ctor(_) | ObjKind::Array | ObjKind::Closure => {
                    if let Some(closure) = o.closure() {
                        let fid = closure.fun_id();
                        if refused_functions.contains(&fid) {
                            refusals.insert("closure without a transferable declaration".to_string());
                        }
                        if rt.has_local_constant_value(fid) {
                            refusals.insert("module-local cached constant".to_string());
                        }
                    }
                    pending.extend(o.children().rev().map(|field| (field, false)));
                }
                ObjKind::External => {
                    let kind = handle_kind.expect("an external object's kind");
                    if kind == handles::K_EXPR || kind == handles::K_LEVEL {
                        let (_, id) = handles::handle_id(o).map_err(|e| e.0)?;
                        let level = kind == handles::K_LEVEL;
                        handles.push((o.addr(), level));
                        if level { terms.levels.push(Level(id)); }
                        else { terms.exprs.push(Expr(id)); }
                    } else if let Some(repr) = super::simp::trie::lazy::inspect_for_graph(o) {
                        match repr {
                            super::simp::trie::lazy::LazyGraphRepr::Built(tree) => {
                                lazy_orig_to_marker.push((o.addr(), tree.addr()));
                                send_replacements.insert(o.addr(), tree.to_owned());
                                pending.push((tree, false));
                            }
                            super::simp::trie::lazy::LazyGraphRepr::Deferred { kind: lkind, base, entries } => {
                                let base_opt = match base {
                                    Some(b) => {
                                        pending.push((b, false));
                                        Obj::ctor(1, [b.to_owned()], 0)
                                    }
                                    None => Obj::scalar(0),
                                };
                                let pairs: Vec<Obj> = entries.iter().map(|&(k, v)| {
                                    pending.push((k, false));
                                    pending.push((v, false));
                                    Obj::ctor(0, [k.to_owned(), v.to_owned()], 0)
                                }).collect();
                                let arr = Obj::array(pairs.into_iter());
                                let marker = Obj::ctor(0, [base_opt, arr], 0);
                                let m_addr = marker.borrow().addr();
                                lazy_tries.insert(m_addr, lkind);
                                lazy_orig_to_marker.push((o.addr(), m_addr));
                                send_replacements.insert(o.addr(), marker);
                            }
                        }
                    } else {
                        refusals.insert(format!("host external {kind}"));
                    }
                }
                ObjKind::Ref | ObjKind::Thunk | ObjKind::Task | ObjKind::Promise => {
                    refusals.insert("mutable cell or task".to_string());
                }
                _ => {}
            }
        }
        if !refusals.is_empty() {
            let mut reasons: Vec<_> = refusals.into_iter().collect();
            reasons.sort();
            return Err(reasons.join(", "));
        }
        let terms = BranchTerms::capture(rt.elab().m.st_ref(), &terms);
        let mut send_memo = FxHashMap::default();
        let owned: Vec<Obj> = if send_replacements.is_empty() {
            roots.iter().map(|&o| o.to_owned()).collect()
        } else {
            let empty_fns = FxHashMap::default();
            roots.iter().map(|&o| {
                remap(o, &image_roots, &shared_roots, &send_replacements, &empty_fns, usize::MAX, &mut send_memo)
            }).collect()
        };
        // Remap lazy_tries keys if a lazy_marker was copied during send_remap (e.g. its entries hit reused_impure).
        if !lazy_tries.is_empty() && !send_memo.is_empty() {
            let orig_lazy: Vec<(usize, usize)> = lazy_tries.iter().map(|(&k, &v)| (k, v)).collect();
            for (m_addr, lkind) in orig_lazy {
                if let Some(copied) = send_memo.get(&m_addr) {
                    let new_addr = copied.borrow().addr();
                    if new_addr != m_addr {
                        lazy_tries.insert(new_addr, lkind);
                    }
                }
            }
        }
        let roots_send = match verifier {
            Some(v) => v.try_wrap(owned),
            None => SendObjs::try_new(owned, &rt.host.im),
        }.map_err(str::to_string)?;

        // Commit pure-only cache if used (no impure node IDs!).
        if let Some(p) = pure_cache.as_deref_mut() {
            p.pure_nodes.extend(newly_pure.iter().copied());
            p.kept_roots.extend(roots.iter().map(|&r| r.to_owned()));
        }
        // Commit monotonic cache only after SendVerifier succeeded.
        let mut save_impure = FxHashMap::default();
        if let Some(c) = cache.as_deref_mut() {
            c.pure_nodes.extend(newly_pure);
            c.kept_source_roots.extend(roots.iter().map(|&r| r.to_owned()));
            let lazy_map: FxHashMap<usize, usize> = lazy_orig_to_marker.into_iter().collect();
            for orig_addr in newly_impure_addrs {
                if c.impure_nodes.contains_key(&orig_addr) { continue; }
                let id = c.next_impure_id;
                c.next_impure_id += 1;
                c.impure_nodes.insert(orig_addr, id);
                // Find the corresponding address in `owned` that the worker will visit.
                let mut owned_addr = orig_addr;
                if let Some(&m_addr) = lazy_map.get(&owned_addr) {
                    owned_addr = m_addr;
                }
                if let Some(mapped) = send_memo.get(&owned_addr) {
                    owned_addr = mapped.borrow().addr();
                } else if let Some(mapped) = send_memo.get(&orig_addr) {
                    owned_addr = mapped.borrow().addr();
                }
                save_impure.insert(owned_addr, id);
            }
        }
        Ok(Self {
            roots: roots_send,
            image_roots,
            shared_roots,
            handles,
            lazy_tries,
            reused_impure,
            save_impure,
            terms,
            imported_functions: rt.imported_function_count(),
        })
    }

    /// The caller owns the returned values. Every source handle is replaced before they enter a worker state map.
    pub(super) fn replay<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        function_ids: &FxHashMap<u32, u32>,
        cached_nodes: &mut FxHashMap<u32, Obj>,
    ) -> Vec<Obj> {
        assert_eq!(rt.imported_function_count(), self.imported_functions, "proof runtimes share the same imported functions");
        let terms = self.terms.replay_ref(rt.elab().m.st());
        let mut exprs = terms.exprs.into_iter();
        let mut levels = terms.levels.into_iter();
        let mut replacements = FxHashMap::default();
        for &(address, level) in &self.handles {
            let handle = if level {
                handles::level(&mut rt.host, levels.next().expect("transported level")).erase()
            } else {
                handles::expr(&mut rt.host, exprs.next().expect("transported expression"))
            };
            replacements.insert(address, handle);
        }
        assert!(exprs.next().is_none() && levels.next().is_none());
        let mut memo = FxHashMap::default();
        self.roots.as_slice().iter().map(|root| {
            remap_worker(
                rt,
                root.borrow(),
                &self.image_roots,
                &self.shared_roots,
                &replacements,
                &self.lazy_tries,
                &self.reused_impure,
                &self.save_impure,
                function_ids,
                self.imported_functions,
                &mut memo,
                cached_nodes,
            )
        }).collect()
    }
}

#[allow(clippy::too_many_arguments)]
fn remap_worker<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    root: Ref<'_>,
    image_roots: &FxHashSet<usize>,
    shared_roots: &FxHashSet<usize>,
    replacements: &FxHashMap<usize, Obj>,
    lazy_tries: &FxHashMap<usize, usize>,
    reused_impure: &FxHashMap<usize, u32>,
    save_impure: &FxHashMap<usize, u32>,
    function_ids: &FxHashMap<u32, u32>,
    imported: usize,
    memo: &mut FxHashMap<usize, Obj>,
    cached_nodes: &mut FxHashMap<u32, Obj>,
) -> Obj {
    let certified = |o: Ref<'_>| image_roots.contains(&o.addr()) || shared_roots.contains(&o.addr());
    if root.is_scalar() || certified(root) { return root.to_owned(); }
    let mut pending = vec![(root, false)];
    while let Some((o, ready)) = pending.pop() {
        if o.is_scalar() || certified(o) || memo.contains_key(&o.addr()) { continue; }
        let addr = o.addr();
        if let Some(&prev_id) = reused_impure.get(&addr) {
            let cached = cached_nodes.get(&prev_id).expect("monotonic worker cached node").clone();
            memo.insert(addr, cached);
            continue;
        }
        if let Some(new) = replacements.get(&addr) {
            if let Some(&save_id) = save_impure.get(&addr) {
                cached_nodes.insert(save_id, new.clone());
            }
            memo.insert(addr, new.clone());
            continue;
        }
        if !ready {
            pending.push((o, true));
            pending.extend(o.children().rev().map(|child| (child, false)));
            continue;
        }
        let result = if let Some(&lkind) = lazy_tries.get(&addr) {
            let mapped = |old: Ref<'_>| -> Obj {
                if old.is_scalar() || certified(old) { old.to_owned() }
                else { memo.get(&old.addr()).expect("mapped lazy child").clone() }
            };
            let base_opt = o.field(0);
            let base = if base_opt.is_scalar() { None } else { Some(mapped(base_opt.field(0))) };
            let arr = o.field(1);
            let mut entries = Vec::with_capacity(arr.array_size());
            for i in 0..arr.array_size() {
                let pair = arr.array_get(i);
                entries.push((mapped(pair.field(0)), mapped(pair.field(1))));
            }
            super::simp::trie::lazy::rebuild_from_graph(rt, lkind, base, entries)
        } else {
            let needs_copy = o.closure().is_some_and(|c| (c.fun_id() as usize) >= imported)
                || o.children().any(|child| !child.is_scalar() && !certified(child)
                    && !memo.get(&child.addr()).expect("mapped child").borrow().same(child));
            if needs_copy {
                copy_with_children(o, image_roots, shared_roots, function_ids, imported, memo)
            } else {
                o.to_owned()
            }
        };
        if let Some(&save_id) = save_impure.get(&addr) {
            cached_nodes.insert(save_id, result.clone());
        }
        memo.insert(addr, result);
    }
    memo.get(&root.addr()).expect("mapped root").clone()
}

/// Copy only the path from `root` to `replacements` and local closures, preserving every other node by reference.
fn remap(root: Ref<'_>, image_roots: &FxHashSet<usize>, shared_roots: &FxHashSet<usize>,
    replacements: &FxHashMap<usize, Obj>, function_ids: &FxHashMap<u32, u32>, imported: usize,
    memo: &mut FxHashMap<usize, Obj>) -> Obj {
    let certified = |o: Ref<'_>| image_roots.contains(&o.addr()) || shared_roots.contains(&o.addr());
    if root.is_scalar() || certified(root) { return root.to_owned(); }
    let mut pending = vec![(root, false)];
    while let Some((o, ready)) = pending.pop() {
        if o.is_scalar() || certified(o) || memo.contains_key(&o.addr()) { continue; }
        if let Some(new) = replacements.get(&o.addr()) {
            memo.insert(o.addr(), new.clone());
            continue;
        }
        if !ready {
            pending.push((o, true));
            pending.extend(o.children().rev().map(|child| (child, false)));
            continue;
        }
        let needs_copy = o.closure().is_some_and(|c| (c.fun_id() as usize) >= imported)
            || o.children().any(|child| !child.is_scalar() && !certified(child)
                && !memo.get(&child.addr()).expect("mapped child").borrow().same(child));
        let value = if needs_copy { copy_with_children(o, image_roots, shared_roots, function_ids, imported, memo) }
        else { o.to_owned() };
        memo.insert(o.addr(), value);
    }
    memo.get(&root.addr()).expect("mapped root").clone()
}

/// Allocate a copy of `o` with its children replaced by their mapped values, and for a closure the
/// worker's function.
fn copy_with_children(o: Ref<'_>, image_roots: &FxHashSet<usize>, shared_roots: &FxHashSet<usize>, function_ids: &FxHashMap<u32, u32>,
    imported: usize, memo: &FxHashMap<usize, Obj>) -> Obj {
    let mapped = |old: Ref<'_>| -> Obj {
        if old.is_scalar() || image_roots.contains(&old.addr()) || shared_roots.contains(&old.addr()) { old.to_owned() }
        else { memo.get(&old.addr()).expect("mapped child").clone() }
    };
    match o.object_kind() {
        ObjKind::Ctor(_) => {
            let mut copy = o.copy_ctor();
            for (i, old) in o.children().enumerate() {
                let new = mapped(old);
                if !new.borrow().same(old) { copy.set(i, new); }
            }
            copy
        }
        ObjKind::Array => Obj::array(o.children().map(mapped)),
        ObjKind::Closure => {
            let closure = o.closure().expect("a closure");
            let source = closure.fun_id();
            let target = function_ids.get(&source).copied()
                .unwrap_or_else(|| { assert!((source as usize) < imported, "a local closure has a worker function"); source });
            Obj::closure_of(target, closure.arity(), o.children().map(mapped).collect())
        }
        _ => unreachable!("only immutable compounds have changed children"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn remapping_copies_only_ancestors_and_keeps_shared_children_shared() {
        let old = Obj::ctor(0, [Obj::scalar(7)], 0);
        let root = Obj::ctor(0, [old.clone(), old.clone()], 0);
        let replacement = Obj::string("worker");
        let mut replacements = FxHashMap::default();
        replacements.insert(old.borrow().addr(), replacement.clone().erase());
        let mut memo = FxHashMap::default();
        let copied = remap(root.borrow(), &FxHashSet::default(), &FxHashSet::default(), &replacements, &FxHashMap::default(), 0, &mut memo);
        assert!(!copied.borrow().same(root.borrow()));
        assert!(copied.borrow().field(0).same(replacement.borrow()));
        assert!(copied.borrow().field(1).same(replacement.borrow()));
        assert!(root.borrow().field(0).same(old.borrow()));
        let unchanged = remap(root.borrow(), &FxHashSet::default(), &FxHashSet::default(), &FxHashMap::default(), &FxHashMap::default(), 0, &mut FxHashMap::default());
        assert!(unchanged.borrow().same(root.borrow()));
    }

    #[test]
    fn remapping_replaces_a_runtime_local_closure_id() {
        let source = Obj::closure(99, 1);
        let mut functions = FxHashMap::default();
        functions.insert(99, 121);
        let copied = remap(source.borrow(), &FxHashSet::default(), &FxHashSet::default(), &FxHashMap::default(), &functions, 10, &mut FxHashMap::default());
        assert_eq!(source.borrow().closure().unwrap().fun_id(), 99);
        assert_eq!(copied.borrow().closure().unwrap().fun_id(), 121);
        assert!(!source.borrow().same(copied.borrow()));
    }

    #[test]
    fn remapping_preserves_persistent_children_of_a_copied_node() {
        let imported = Obj::ctor(0, [Obj::scalar(1)], 0);
        imported.mark_persistent();
        let old = Obj::string("source");
        let root = Obj::ctor(0, [imported.clone(), old.clone().erase()], 0);
        let replacement = Obj::string("worker");
        let replacements = FxHashMap::from_iter([(old.borrow().addr(), replacement.clone().erase())]);
        let copied = remap(root.borrow(), &FxHashSet::default(), &FxHashSet::default(), &replacements, &FxHashMap::default(), 0, &mut FxHashMap::default());
        assert!(copied.borrow().field(0).same(imported.borrow()));
        assert!(copied.borrow().field(1).same(replacement.borrow()));
    }

    #[test]
    fn reused_root_has_an_owned_reference() {
        let root = Obj::ctor(0, [Obj::scalar(1)], 0);
        assert!(root.is_exclusive());
        let shared = FxHashSet::from_iter([root.borrow().addr()]);
        let copy = remap(root.borrow(), &FxHashSet::default(), &shared, &FxHashMap::default(), &FxHashMap::default(), 0,
            &mut FxHashMap::default());
        assert!(copy.borrow().same(root.borrow()));
        assert!(!root.is_exclusive());
        drop(copy);
        assert!(root.is_exclusive());
    }
}
