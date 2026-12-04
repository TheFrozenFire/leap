//! Lazy subtrees of a simp theorem trie's root. An import fold of a simp set alters the root map at each theorem's first
//! key as Lean's `insertKeyValue` does, but the value it stores for the key is an external object (`K_LAZY_TRIE`)
//! standing for that key's subtree: the subtree it continues and the theorems to insert into it, in fold order. The
//! subtree is built, by the same insertion, when something reads the object's fields; it is then carried in the
//! object, which compiled code reads inline. A module whose Lean code never looks under a key never builds it.
//!
//! A fold appends to the objects it made itself until its state is kept (a checkpoint or the fold's end, [`seal`]);
//! after that, an object stands for a fixed prefix of its entries, and a later fold that adds under the key makes a new
//! object continuing the list. Everything an object refers to is persistent, so reference counts, `reset` and the
//! object walkers never reach into it, and its subtree, once built, lives as long as the process.
use super::{create, insert, SimpTheorem};
use super::super::H;
use crate::core::Core;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::*;
use lean_rt::view::Array;
use lean_rt::views::{self as lean, DiscrKey, DiscrTrie};
use std::cell::RefCell;
use std::rc::Rc;

/// External objects standing for a lazy subtree of a simp theorem trie's root.
pub(in crate::elab::lean_meta) const K_LAZY_TRIE: usize = 19;

type Trie = DiscrTrie<lean::MetaSimpTheorem>;

/// Theorems to insert under one root key, in fold order, shared by the objects standing for its prefixes; with the
/// subtrees built so far, by the number of entries they hold.
struct Pending {
    entries: Vec<(O, O)>,
    built: Vec<(usize, O)>,
}

struct Lazy {
    /// The subtree the entries go onto, persistent.
    base: Option<O>,
    pending: Rc<RefCell<Pending>>,
    len: usize,
    /// Whether the running fold may still append to this object.
    open: bool,
    built: Option<O>,
}

/// The lazy subtrees of this process and the state of the import fold that makes them.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct LazyTries {
    tries: Vec<Lazy>,
    open: Vec<usize>,
    /// Whether the call running is an import fold's `addEntry`, whose root alterations defer.
    pub(in crate::elab::lean_meta) folding: bool,
    forced: usize,
}

impl LazyTries {
    /// Lazy subtrees made and built.
    pub(in crate::elab::lean_meta) fn counts(&self) -> (usize, usize) { (self.tries.len(), self.forced) }

    fn make(&mut self, lazy: Lazy) -> O {
        let k = self.tries.len();
        if lazy.open { self.open.push(k); }
        self.tries.push(lazy);
        // SAFETY: a fresh external of this kind, its data the table's index; fields are set once it is built.
        let o = unsafe { alloc_external_fields(K_LAZY_TRIE, k, 0) };
        mark_persistent(o);
        o
    }
}

/// Whether `o` is a lazy subtree.
pub(in crate::elab::lean_meta) fn is_lazy(o: O) -> bool {
    // SAFETY: the kind word of an external object.
    !is_scalar(o) && unsafe { tag(o) == EXTERNAL && external_kind(o) == K_LAZY_TRIE }
}

/// The root value under the theorem's first key after an import fold's insertion of it into `child`, the value there
/// before (none when the key is new): a lazy subtree with the theorem appended.
pub(in crate::elab::lean_meta) fn defer(lazy: &mut LazyTries, child: Option<Obj<Trie>>, keys: Ref<Array<DiscrKey>>, value: Ref<lean::MetaSimpTheorem>) -> Obj<Trie> {
    let (keys, value) = (keys.to_owned().into_raw(), value.to_owned().into_raw());
    mark_persistent(keys);
    mark_persistent(value);
    let entry = (keys, value);
    let made = match child {
        Some(c) if is_lazy(c.borrow().raw()) => {
            let c = c.into_raw();
            // SAFETY: a lazy subtree's data is its index.
            let k = unsafe { external_data(c) };
            let t = &mut lazy.tries[k];
            let pending = continued(&t.pending, t.len);
            pending.borrow_mut().entries.push(entry);
            if t.open {
                t.pending = pending;
                t.len += 1;
                c
            } else {
                let base = t.base;
                let len = t.len + 1;
                lazy.make(Lazy { base, pending, len, open: true, built: None })
            }
        }
        Some(c) => {
            let base = c.into_raw();
            mark_persistent(base);
            let pending = Rc::new(RefCell::new(Pending { entries: vec![entry], built: Vec::new() }));
            lazy.make(Lazy { base: Some(base), pending, len: 1, open: true, built: None })
        }
        None => {
            let pending = Rc::new(RefCell::new(Pending { entries: vec![entry], built: Vec::new() }));
            lazy.make(Lazy { base: None, pending, len: 1, open: true, built: None })
        }
    };
    // SAFETY: a lazy subtree stands for a `Trie` of theorems.
    unsafe { Obj::from_raw(made).cast() }
}

/// The entry list to append to for an object of `len` entries: its own when nothing else appended past it, else a
/// copy of its prefix.
fn continued(pending: &Rc<RefCell<Pending>>, len: usize) -> Rc<RefCell<Pending>> {
    if pending.borrow().entries.len() == len { return pending.clone(); }
    let entries = pending.borrow().entries[..len].to_vec();
    let built = pending.borrow().built.iter().copied().filter(|&(n, _)| n <= len).collect();
    Rc::new(RefCell::new(Pending { entries, built }))
}

/// The fold's state is kept: the objects it made stand for what they hold now.
pub(in crate::elab::lean_meta) fn seal(lazy: &mut LazyTries) {
    for k in lazy.open.drain(..) {
        lazy.tries[k].open = false;
    }
}

/// The subtree lazy subtree `o` stands for (borrowed from it), built on first use: the entries folded by Lean's
/// `insertAux` onto the longest prefix of them built before, else onto its base. Building is import work.
pub(in crate::elab::lean_meta) fn force<C: Core>(rt: &mut Rt<H<C>>, o: O) -> R<O> {
    // SAFETY: a lazy subtree's data is its index.
    let k = unsafe { external_data(o) };
    if let Some(b) = rt.host.exts.lazy_tries.tries[k].built { return Ok(b); }
    let t = &rt.host.exts.lazy_tries.tries[k];
    let (len, pending) = (t.len, t.pending.clone());
    let (from, start) = match pending.borrow().built.iter().filter(|&&(n, _)| n <= len).max_by_key(|&&(n, _)| n) {
        Some(&(n, b)) => (n, Some(b)),
        None => (0, t.base),
    };
    let entries: Vec<(O, O)> = pending.borrow().entries[from..len].to_vec();
    let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
    let built = super::super::super::env::import_work(rt, |rt| -> R<O> {
        let mut node: Option<Obj<Trie>> = start.map(|b| {
            inc(b);
            // SAFETY: a subtree of theorems, owned by the count just taken.
            unsafe { Obj::from_raw(b).cast() }
        });
        for (keys, value) in entries {
            // SAFETY: the persistent keys and theorem of an entry.
            let (keys, value) = unsafe { (Ref::from_raw(keys).cast::<Array<DiscrKey>>(), Ref::from_raw(value).cast::<lean::MetaSimpTheorem>()) };
            node = Some(match node {
                None => create::<C, SimpTheorem>(rt, keys, value, 1),
                Some(n) => insert::<C, SimpTheorem>(rt, keys, value, 1, n)?,
            });
        }
        Ok(node.expect("a lazy subtree's entry").into_raw())
    });
    rt.host.exts.lazy_tries.folding = folding;
    let built = built?;
    mark_persistent(built);
    pending.borrow_mut().built.push((len, built));
    let lazy = &mut rt.host.exts.lazy_tries;
    lazy.tries[k].built = Some(built);
    lazy.forced += 1;
    // SAFETY: a `Trie.node`'s two fields, persistent with it; `o` carries them for compiled projections.
    unsafe {
        set_external_field(o, 0, ctor_get(built, 0));
        set_external_field(o, 1, ctor_get(built, 1));
    }
    Ok(built)
}

/// A root value as Leap's typed readers take it: the subtree a lazy one stands for, built.
pub(in crate::elab::lean_meta) fn resolved<'a, C: Core, T>(rt: &mut Rt<H<C>>, t: Ref<'a, DiscrTrie<T>>) -> R<Ref<'a, DiscrTrie<T>>> {
    if !is_lazy(t.raw()) { return Ok(t); }
    let built = force(rt, t.raw())?;
    // SAFETY: the built subtree is persistent, so it outlives the borrow of the object standing for it.
    Ok(unsafe { Ref::from_raw(built).cast() })
}

/// [`resolved`] for an owned root value.
pub(in crate::elab::lean_meta) fn resolved_owned<C: Core, T>(rt: &mut Rt<H<C>>, t: Obj<DiscrTrie<T>>) -> R<Obj<DiscrTrie<T>>> {
    if !is_lazy(t.borrow().raw()) { return Ok(t); }
    let built = force(rt, t.into_raw())?;
    inc(built);
    // SAFETY: the built subtree, owned by the count just taken.
    Ok(unsafe { Obj::from_raw(built).cast() })
}

/// Field `i` of the `Trie.node` lazy subtree `o` stands for, borrowed from it.
pub(in crate::elab::lean_meta) fn field<C: Core>(rt: &mut Rt<H<C>>, o: O, i: usize) -> R<O> {
    let built = force(rt, o)?;
    // SAFETY: a `Trie.node` has two fields.
    if i < 2 { Ok(unsafe { ctor_get(built, i) }) } else { lean_rt::interp::trap(format!("Trie field {i}")) }
}

