//! Lazy subtrees of a simp theorem trie's root. An import fold of a simp set alters the root map at each theorem's first
//! key as Lean's `insertKeyValue` does, but the value it stores for the key is an external object (`K_LAZY_TRIE`)
//! standing for that key's subtree: the subtree it continues and the theorems to insert into it, in fold order. The
//! subtree is built, by the same insertion, when something reads the object's fields; it is then carried in the
//! object, which compiled code reads inline. A module whose Lean code never looks under a key never builds it.
//!
//! A fold appends to the objects it made itself until its state is kept (a checkpoint or the fold's end, [`seal`]);
//! after that, an object stands for a fixed prefix of its entries, and a later fold that adds under the key makes a new
//! object continuing the list. So does an insertion outside a fold under a key whose subtree is not built yet (a
//! module's own theorems, attributes Lean code adds), its object sealed at once; under a built one it inserts into the
//! built subtree. Everything an object refers to is persistent, so reference counts, `reset` and the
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
type Entry = (Obj<Array<DiscrKey>>, Obj<lean::MetaSimpTheorem>);

/// Theorems to insert under one root key, in fold order, shared by the objects standing for its prefixes; with the
/// subtrees built so far, by the number of entries they hold.
struct Pending {
    entries: Vec<Entry>,
    built: Vec<(usize, Obj<Trie>)>,
}

struct Lazy {
    /// The subtree the entries go onto.
    base: Option<Obj<Trie>>,
    pending: Rc<RefCell<Pending>>,
    len: usize,
    /// Whether the running fold may still append to this object.
    open: bool,
    built: Option<Obj<Trie>>,
    /// Check mode only: the subtree as the eager fold builds it.
    eager: Option<Obj<Trie>>,
}

/// The lazy subtrees of this process and the state of the import fold that makes them. Every object they hold is
/// persistent.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct LazyTries {
    tries: Vec<Lazy>,
    open: Vec<usize>,
    /// Whether the call running is an import fold's `addEntry`, whose root alterations defer.
    pub(in crate::elab::lean_meta) folding: bool,
    forced: usize,
    /// Check mode (`LEAP_SIMP_VIEW=check`): each object also keeps the eager subtree, and is built and compared with
    /// it when the fold's state is kept.
    check: Option<bool>,
}

impl LazyTries {
    /// Lazy subtrees made and built.
    pub(in crate::elab::lean_meta) fn counts(&self) -> (usize, usize) { (self.tries.len(), self.forced) }

    fn make(&mut self, lazy: Lazy) -> Obj<Trie> {
        let k = self.tries.len();
        if lazy.open { self.open.push(k); }
        self.tries.push(lazy);
        // SAFETY: a fresh external of this kind standing for a `Trie` of theorems, its data the table's index; its
        // fields are set once it is built.
        persist(unsafe { Obj::from_raw(alloc_external_fields(K_LAZY_TRIE, k, 0)).cast() })
    }
}

fn persist<T>(o: Obj<T>) -> Obj<T> {
    mark_persistent(o.borrow().raw());
    o
}

/// The table index of a lazy subtree, none for another value.
fn index<T>(o: Ref<DiscrTrie<T>>) -> Option<usize> {
    if !o.is_external() { return None; }
    // SAFETY: an external object's kind and data words.
    unsafe { (external_kind(o.raw()) == K_LAZY_TRIE).then(|| external_data(o.raw())) }
}

/// Whether inserting under a root value defers: always in an import fold, else into a lazy subtree not built yet.
pub(in crate::elab::lean_meta) fn defers(lazy: &LazyTries, child: Option<Ref<Trie>>) -> bool {
    lazy.folding || child.and_then(index).is_some_and(|k| lazy.tries[k].built.is_none())
}

/// The root value under the theorem's first key after a deferred insertion of it ([`defers`]) into `child`, the value
/// there before (none when the key is new): a lazy subtree with the theorem appended, open to further appends only in
/// an import fold.
pub(in crate::elab::lean_meta) fn defer<C: Core>(rt: &mut Rt<H<C>>, child: Option<Obj<Trie>>, keys: Ref<Array<DiscrKey>>, value: Ref<lean::MetaSimpTheorem>) -> R<Obj<Trie>> {
    let lazy_index = child.as_ref().and_then(|c| index(c.borrow()));
    let eager = if checking(rt) {
        let before = match (&child, lazy_index) {
            (_, Some(k)) => rt.host.exts.lazy_tries.tries[k].eager.clone(),
            (child, None) => child.clone(),
        };
        let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
        let built = match before {
            Some(b) => insert::<C, SimpTheorem>(rt, keys, value, 1, b),
            None => Ok(create::<C, SimpTheorem>(rt, keys, value, 1)),
        };
        rt.host.exts.lazy_tries.folding = folding;
        Some(persist(built?))
    } else { None };
    let entry = (persist(keys.to_owned()), persist(value.to_owned()));
    let lazy = &mut rt.host.exts.lazy_tries;
    let open = lazy.folding;
    let made = match (child, lazy_index) {
        (Some(c), Some(k)) => {
            let t = &mut lazy.tries[k];
            let pending = continued(&t.pending, t.len);
            pending.borrow_mut().entries.push(entry);
            if t.open && open {
                t.pending = pending;
                t.len += 1;
                t.eager = eager;
                c
            } else {
                let (base, len) = (t.base.clone(), t.len + 1);
                lazy.make(Lazy { base, pending, len, open, built: None, eager })
            }
        }
        (child, _) => {
            let pending = Rc::new(RefCell::new(Pending { entries: vec![entry], built: Vec::new() }));
            lazy.make(Lazy { base: child.map(persist), pending, len: 1, open, built: None, eager })
        }
    };
    if !open && checking(rt) {
        check(rt, index(made.borrow()).into_iter().collect())?;
    }
    Ok(made)
}

fn checking<C: Core>(rt: &mut Rt<H<C>>) -> bool {
    *rt.host.exts.lazy_tries.check.get_or_insert_with(|| std::env::var("LEAP_SIMP_VIEW").is_ok_and(|v| v == "check"))
}

/// The entry list to append to for an object of `len` entries: its own when nothing else appended past it, else a
/// copy of its prefix.
fn continued(pending: &Rc<RefCell<Pending>>, len: usize) -> Rc<RefCell<Pending>> {
    if pending.borrow().entries.len() == len { return pending.clone(); }
    let p = pending.borrow();
    let entries = p.entries[..len].to_vec();
    let built = p.built.iter().filter(|(n, _)| *n <= len).cloned().collect();
    Rc::new(RefCell::new(Pending { entries, built }))
}

/// The fold's state is kept: the objects it made stand for what they hold now.
pub(in crate::elab::lean_meta) fn seal<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    let sealed: Vec<usize> = rt.host.exts.lazy_tries.open.drain(..).collect();
    for &k in &sealed {
        rt.host.exts.lazy_tries.tries[k].open = false;
    }
    if checking(rt) { check(rt, sealed)?; }
    Ok(())
}

/// Check mode: build each of the objects `ks` beside it and compare the subtree with the eager one.
fn check<C: Core>(rt: &mut Rt<H<C>>, ks: Vec<usize>) -> R<()> {
    for k in ks {
        let t = &rt.host.exts.lazy_tries.tries[k];
        let (len, eager) = (t.len, t.eager.clone().expect("check mode's eager subtree"));
        let probe = Lazy { base: t.base.clone(), pending: t.pending.clone(), len, open: false, built: None, eager: None };
        // A fresh object for the same entries, which the check builds without building `k`.
        let probe = rt.host.exts.lazy_tries.make(probe);
        let built = force(rt, probe.borrow())?;
        if let Some(diff) = differ(built.borrow(), eager.borrow()) {
            return lean_rt::interp::trap(format!("lazy simp subtree {k} ({len} entries) differs from the eager fold: {diff}"));
        }
    }
    Ok(())
}

/// Where two theorem subtrees differ: values by identity and in order, children by key and in order.
fn differ(a: Ref<Trie>, b: Ref<Trie>) -> Option<String> {
    let (va, vb) = (a.vs(), b.vs());
    if va.len() != vb.len() || va.iter().zip(vb.iter()).any(|(x, y)| !x.same(y)) {
        return Some(format!("values {} against {}", va.len(), vb.len()));
    }
    let (ca, cb) = (a.children(), b.children());
    if ca.len() != cb.len() { return Some(format!("children {} against {}", ca.len(), cb.len())); }
    for (j, (x, y)) in ca.iter().zip(cb.iter()).enumerate() {
        if !super::map::same_key(x.fst(), y.fst()) { return Some(format!("child {j}'s key")); }
        if let Some(d) = differ(x.snd(), y.snd()) { return Some(format!("child {j}: {d}")); }
    }
    None
}

/// The subtree lazy subtree `o` stands for, built on first use: the entries folded by Lean's `insertAux` onto the
/// longest prefix of them built before, else onto its base. Building is import work.
pub(in crate::elab::lean_meta) fn force<C: Core>(rt: &mut Rt<H<C>>, o: Ref<Trie>) -> R<Obj<Trie>> {
    let k = index(o).expect("a lazy subtree");
    let t = &rt.host.exts.lazy_tries.tries[k];
    if let Some(b) = &t.built { return Ok(b.clone()); }
    let (len, pending) = (t.len, t.pending.clone());
    let (from, start) = match pending.borrow().built.iter().filter(|(n, _)| *n <= len).max_by_key(|(n, _)| *n) {
        Some((n, b)) => (*n, Some(b.clone())),
        None => (0, t.base.clone()),
    };
    let entries: Vec<Entry> = pending.borrow().entries[from..len].to_vec();
    let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
    let built = super::super::super::env::import_work(rt, |rt| -> R<Obj<Trie>> {
        let mut node = start;
        for (keys, value) in &entries {
            node = Some(match node {
                None => create::<C, SimpTheorem>(rt, keys.borrow(), value.borrow(), 1),
                Some(n) => insert::<C, SimpTheorem>(rt, keys.borrow(), value.borrow(), 1, n)?,
            });
        }
        Ok(node.expect("a lazy subtree's entry"))
    });
    rt.host.exts.lazy_tries.folding = folding;
    let built = persist(built?);
    pending.borrow_mut().built.push((len, built.clone()));
    let lazy = &mut rt.host.exts.lazy_tries;
    lazy.tries[k].built = Some(built.clone());
    lazy.forced += 1;
    // SAFETY: the built `Trie.node`'s two fields, persistent with it, which `o` carries for compiled projections.
    unsafe {
        set_external_field(o.raw(), 0, built.borrow().vs().raw());
        set_external_field(o.raw(), 1, built.borrow().children().raw());
    }
    Ok(built)
}

/// A persistent subtree, borrowed for as long as anything.
fn lasting<'a, T>(built: Obj<Trie>) -> Ref<'a, DiscrTrie<T>> {
    // SAFETY: a persistent object is never freed; the caller's trie has the theorem value type.
    unsafe { Ref::from_raw(built.borrow().raw()).cast() }
}

/// A root value as Leap's typed readers take it: the subtree a lazy one stands for, built.
pub(in crate::elab::lean_meta) fn resolved<'a, C: Core, T>(rt: &mut Rt<H<C>>, t: Ref<'a, DiscrTrie<T>>) -> R<Ref<'a, DiscrTrie<T>>> {
    if index(t).is_none() { return Ok(t); }
    // SAFETY: only the theorem trie has lazy subtrees.
    let built = force(rt, unsafe { t.cast() })?;
    Ok(lasting(built))
}

/// [`resolved`] for an owned root value of the theorem trie.
pub(in crate::elab::lean_meta) fn resolved_owned<C: Core>(rt: &mut Rt<H<C>>, t: Obj<Trie>) -> R<Obj<Trie>> {
    if index(t.borrow()).is_none() { return Ok(t); }
    force(rt, t.borrow())
}

/// The plain value of a lazy subtree, for a compacted region: the subtree built. None for another object.
pub(in crate::elab::lean_meta) fn value<C: Core>(rt: &mut Rt<H<C>>, o: Ref) -> R<Option<Obj>> {
    // SAFETY: only the object's header and external words are read before it is known to be a lazy subtree.
    let o = unsafe { o.cast::<Trie>() };
    if index(o).is_none() { return Ok(None); }
    Ok(Some(force(rt, o)?.erase()))
}

/// Field `i` of the `Trie.node` lazy subtree `o` stands for, borrowed from it.
pub(in crate::elab::lean_meta) fn field<'a, C: Core>(rt: &mut Rt<H<C>>, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
    // SAFETY: the caller's object is a lazy subtree.
    let built = lasting::<lean::MetaSimpTheorem>(force(rt, unsafe { o.cast() })?);
    match i {
        0 => Ok(built.vs().erase()),
        1 => Ok(built.children().erase()),
        _ => lean_rt::interp::trap(format!("Trie field {i}")),
    }
}
