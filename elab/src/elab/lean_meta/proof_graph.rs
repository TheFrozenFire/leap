//! Immutable Lean extension values transported between proof runtimes.
use super::{MetaHost, handles, lend::Lend as _};
use crate::branch_terms::{BranchTerms, TermRoots};
use crate::core::Core;
use crate::expr::Expr;
use crate::level::Level;
use lean_rt::interp::Rt;
use lean_rt::obj::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// A source graph held alive while its native term handles are remapped into a worker store.
pub(super) struct BranchLeanGraph {
    roots: Vec<Obj>,
    image_roots: FxHashSet<usize>,
    shared_roots: FxHashSet<usize>,
    handles: Vec<(usize, bool)>,
    terms: BranchTerms,
    imported_functions: usize,
}

// SAFETY: capture marks every reachable object for shared counting. The graph scan refuses mutable cells,
// tasks and host externals other than term handles. Replay replaces those handles before exposing any root.
unsafe impl Send for BranchLeanGraph {}

impl BranchLeanGraph {
    #[cfg(test)]
    pub(super) fn reuses(&self, o: O) -> bool { self.shared_roots.contains(&(o as usize)) }

    pub(super) fn capture<C: Core>(rt: &mut Rt<MetaHost<C>>, roots: &[O], refused_functions: &FxHashSet<u32>) -> Result<Self, String> {
        super::env::with_proof_objects(rt, |rt, objects| Self::capture_indexed(rt, objects, roots, refused_functions))
    }

    fn capture_indexed<C: Core>(rt: &mut Rt<MetaHost<C>>, objects: &mut handles::Objects,
        roots: &[O], refused_functions: &FxHashSet<u32>) -> Result<Self, String> {
        let mut seen = FxHashSet::default();
        let mut impure = FxHashSet::default();
        let mut image_roots = FxHashSet::default();
        let mut shared_roots = FxHashSet::default();
        let mut pending: Vec<(O, bool)> = roots.iter().copied().map(|o| (o, false)).collect();
        let mut handles = Vec::new();
        let mut refusals = FxHashSet::default();
        let mut terms = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        while let Some((o, ready)) = pending.pop() {
            if o.is_null() || is_scalar(o) { continue; }
            if ready {
                if unsafe { matches!(tag(o), CLOSURE | EXTERNAL | REF | THUNK | TASK | PROMISE) } {
                    impure.insert(o as usize);
                    continue;
                }
                let mut fields = Vec::new();
                unsafe { children(o, &mut fields); }
                if fields.iter().any(|child| impure.contains(&(*child as usize))) {
                    impure.insert(o as usize);
                } else {
                    objects.handoff_remember_pure(o);
                }
                continue;
            }
            // Image objects are shared by both runtimes, and so are lazy value roots, which hold no runtime's state. A
            // persistent heap object can still hold a source-runtime handle.
            let (persistent, root) = unsafe {
                let persistent = ref_count(o) == 0;
                (persistent, persistent && tag(o) == EXTERNAL && handles::handle_kind(o) == super::lazy_value::K_LAZY_EXPR)
            };
            if root || (persistent && rt.host.hs.immutable_image_contains(&rt.host.im, o)) {
                image_roots.insert(o as usize);
                continue;
            }
            if objects.handoff_is_pure(o) {
                shared_roots.insert(o as usize);
                continue;
            }
            if !seen.insert(o as usize) { continue; }
            pending.push((o, true));
            unsafe {
                match tag(o) {
                    t if t <= MAX_CTOR_TAG || t == ARRAY || t == CLOSURE => {
                        if t == CLOSURE {
                            let fid = closure_fun(o) as u32;
                            if refused_functions.contains(&fid) {
                                refusals.insert("closure without a transferable declaration".to_string());
                            }
                            if rt.has_local_constant_value(fid) {
                                refusals.insert("module-local cached constant".to_string());
                            }
                        }
                        let mut fields = Vec::new();
                        children(o, &mut fields);
                        pending.extend(fields.into_iter().rev().map(|field| (field, false)));
                    }
                    EXTERNAL => {
                        let kind = handles::handle_kind(o);
                        if kind == handles::K_EXPR || kind == handles::K_LEVEL {
                            let (_, id) = handles::handle_id(Ref::from_raw(o)).map_err(|e| e.0)?;
                            let level = kind == handles::K_LEVEL;
                            handles.push((o as usize, level));
                            if level { terms.levels.push(Level(id)); }
                            else { terms.exprs.push(Expr(id)); }
                        } else {
                            refusals.insert(format!("host external {kind}"));
                        }
                    }
                    REF | THUNK | TASK | PROMISE => {
                        refusals.insert("mutable cell or task".to_string());
                    }
                    _ => {}
                }
            }
        }
        if !refusals.is_empty() {
            let mut reasons: Vec<_> = refusals.into_iter().collect();
            reasons.sort();
            return Err(reasons.join(", "));
        }
        let terms = BranchTerms::capture(rt.elab().m.st_ref(), &terms);
        let roots = roots.iter().map(|&o| {
            inc(o);
            mark_mt(o);
            unsafe { Obj::from_raw(o) }
        }).collect();
        Ok(Self { roots, image_roots, shared_roots, handles, terms, imported_functions: rt.imported_function_count() })
    }

    /// The caller owns the returned values. Every source handle is replaced before they enter a worker state map.
    pub(super) fn replay<C: Core>(self, rt: &mut Rt<MetaHost<C>>, function_ids: &FxHashMap<u32, u32>) -> Vec<Obj> {
        assert_eq!(rt.imported_function_count(), self.imported_functions, "proof runtimes share the same imported functions");
        let terms = self.terms.replay(rt.elab().m.st());
        let mut exprs = terms.exprs.into_iter();
        let mut levels = terms.levels.into_iter();
        let mut replacements = FxHashMap::default();
        let mut owned = Vec::with_capacity(self.handles.len());
        for (address, level) in self.handles {
            let handle = if level {
                handles::level(&mut rt.host, levels.next().expect("transported level")).erase()
            } else {
                handles::expr(&mut rt.host, exprs.next().expect("transported expression"))
            };
            replacements.insert(address, handle.borrow().raw());
            owned.push(handle);
        }
        assert!(exprs.next().is_none() && levels.next().is_none());
        let mut memo = FxHashMap::default();
        self.roots.iter().map(|root| remap(root.borrow().raw(), &self.image_roots, &self.shared_roots, &replacements,
            function_ids, self.imported_functions, &mut memo)).collect()
    }
}

fn remap(root: O, image_roots: &FxHashSet<usize>, shared_roots: &FxHashSet<usize>, replacements: &FxHashMap<usize, O>, function_ids: &FxHashMap<u32, u32>, imported: usize,
    memo: &mut FxHashMap<usize, Obj>) -> Obj {
    let certified = |o: O| image_roots.contains(&(o as usize)) || shared_roots.contains(&(o as usize));
    if root.is_null() || is_scalar(root) || image_roots.contains(&(root as usize)) { return unsafe { Obj::from_raw(root) }; }
    if shared_roots.contains(&(root as usize)) { inc(root); return unsafe { Obj::from_raw(root) }; }
    let mut pending = vec![(root, false)];
    while let Some((o, ready)) = pending.pop() {
        if o.is_null() || is_scalar(o) || certified(o) || memo.contains_key(&(o as usize)) { continue; }
        if let Some(&new) = replacements.get(&(o as usize)) {
            inc(new);
            memo.insert(o as usize, unsafe { Obj::from_raw(new) });
            continue;
        }
        if !ready {
            pending.push((o, true));
            let mut children = Vec::new();
            unsafe { children_of_immutable(o, &mut children); }
            pending.extend(children.into_iter().rev().map(|child| (child, false)));
            continue;
        }
        let mut children = Vec::new();
        unsafe { children_of_immutable(o, &mut children); }
        let changed = children.iter().any(|&child| !is_scalar(child) && !child.is_null()
            && memo.get(&(child as usize)).is_some_and(|new| new.borrow().raw() != child))
            || unsafe { tag(o) == CLOSURE && function_ids.get(&(closure_fun(o) as u32)).is_some_and(|&fid| fid as usize != closure_fun(o)) };
        let out = if changed { unsafe { copy_with_children(o, &children, image_roots, shared_roots, function_ids, imported, memo) } }
            else { inc(o); unsafe { Obj::from_raw(o) } };
        memo.insert(o as usize, out);
    }
    memo.get(&(root as usize)).expect("mapped Lean root").clone()
}

unsafe fn children_of_immutable(o: O, out: &mut Vec<O>) {
    unsafe { children(o, out); }
}

unsafe fn copy_with_children(o: O, fields: &[O], image_roots: &FxHashSet<usize>, shared_roots: &FxHashSet<usize>, function_ids: &FxHashMap<u32, u32>, imported: usize,
    memo: &FxHashMap<usize, Obj>) -> Obj {
    let mapped = |old: O| -> O {
        if old.is_null() || is_scalar(old) || image_roots.contains(&(old as usize)) || shared_roots.contains(&(old as usize)) { old }
        else { memo.get(&(old as usize)).expect("mapped child").borrow().raw() }
    };
    unsafe {
        let copy = match tag(o) {
            t if t <= MAX_CTOR_TAG => copy_ctor(o),
            ARRAY => {
                let values = fields.iter().map(|&v| { inc(v); v }).collect::<Vec<_>>();
                lean_rt::prims::array::mk_array(&values)
            }
            CLOSURE => {
                let source = closure_fun(o);
                let target = function_ids.get(&(source as u32)).copied().map(|id| id as usize)
                    .unwrap_or_else(|| { assert!(source < imported, "a local closure has a worker function"); source });
                let copy = alloc_closure(target, closure_arity(o) as u16, closure_fixed(o) as u16);
                for (i, &v) in fields.iter().enumerate() { inc(v); *closure_args(copy).add(i) = v; }
                copy
            }
            _ => unreachable!("only immutable compounds have changed children"),
        };
        for (i, &old) in fields.iter().enumerate() {
            let new = mapped(old);
            if new == old { continue; }
            inc(new);
            match tag(copy) {
                t if t <= MAX_CTOR_TAG => { dec(ctor_get(copy, i)); ctor_set(copy, i, new); }
                ARRAY => { dec(array_get(copy, i)); *array_data(copy).add(i) = new; }
                CLOSURE => { dec(*closure_args(copy).add(i)); *closure_args(copy).add(i) = new; }
                _ => unreachable!(),
            }
        }
        Obj::from_raw(copy)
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
        replacements.insert(old.borrow().raw() as usize, replacement.borrow().raw());
        let mut memo = FxHashMap::default();
        let copied = remap(root.borrow().raw(), &FxHashSet::default(), &FxHashSet::default(), &replacements, &FxHashMap::default(), 0, &mut memo);
        assert_ne!(copied.borrow().raw(), root.borrow().raw());
        assert_eq!(copied.borrow().field(0).raw(), replacement.borrow().raw());
        assert_eq!(copied.borrow().field(1).raw(), replacement.borrow().raw());
        assert_eq!(root.borrow().field(0).raw(), old.borrow().raw());
        let unchanged = remap(root.borrow().raw(), &FxHashSet::default(), &FxHashSet::default(), &FxHashMap::default(), &FxHashMap::default(), 0, &mut FxHashMap::default());
        assert_eq!(unchanged.borrow().raw(), root.borrow().raw());
    }

    #[test]
    fn remapping_replaces_a_runtime_local_closure_id() {
        let source = Obj::closure(99, 0);
        let mut functions = FxHashMap::default();
        functions.insert(99, 121);
        let copied = remap(source.borrow().raw(), &FxHashSet::default(), &FxHashSet::default(), &FxHashMap::default(), &functions, 10, &mut FxHashMap::default());
        assert_eq!(unsafe { closure_fun(source.borrow().raw()) }, 99);
        assert_eq!(unsafe { closure_fun(copied.borrow().raw()) }, 121);
        assert_ne!(source.borrow().raw(), copied.borrow().raw());
    }

    #[test]
    fn remapping_preserves_persistent_children_of_a_copied_node() {
        let imported = Obj::ctor(0, [Obj::scalar(1)], 0);
        mark_persistent(imported.borrow().raw());
        let old = Obj::string("source");
        let root = Obj::ctor(0, [imported.clone(), old.clone()], 0);
        let replacement = Obj::string("worker");
        let replacements = FxHashMap::from_iter([(old.borrow().raw() as usize, replacement.borrow().raw())]);
        let copied = remap(root.borrow().raw(), &FxHashSet::default(), &FxHashSet::default(), &replacements, &FxHashMap::default(), 0, &mut FxHashMap::default());
        assert_eq!(copied.borrow().field(0).raw(), imported.borrow().raw());
        assert_eq!(copied.borrow().field(1).raw(), replacement.borrow().raw());
    }

    #[test]
    fn reused_root_has_an_owned_reference() {
        let root = Obj::ctor(0, [Obj::scalar(1)], 0);
        let raw = root.borrow().raw();
        let before = unsafe { ref_count(raw) };
        let shared = FxHashSet::from_iter([raw as usize]);
        let copy = remap(raw, &FxHashSet::default(), &shared, &FxHashMap::default(), &FxHashMap::default(), 0,
            &mut FxHashMap::default());
        assert_eq!(copy.borrow().raw(), raw);
        assert_eq!(unsafe { ref_count(raw) }, before + 1);
        drop(copy);
        assert_eq!(unsafe { ref_count(raw) }, before);
    }
}
