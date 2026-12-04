//! Lazy subtrees of a simp theorem trie's root. An import fold of a simp set alters the root map at each theorem's first
//! key as Lean's `insertKeyValue` does, but the value it stores for the key is a persistent external object
//! ([`LazyTrie`], kind `K_LAZY_TRIE`) standing in for that key's subtree: the subtree it continues and the theorems to
//! insert into it, in fold order. The subtree is built, by the same insertion, when something reads the object's
//! fields through the host's projection protocol. A module whose Lean code never looks under a key never builds it.
//!
//! A fold appends to the objects it made itself until its state is kept (a checkpoint or the fold's end, [`seal`]);
//! after that, an object stands for a fixed prefix of its entries, and a later fold that adds under the key makes a new
//! object continuing the list. So does an insertion outside a fold under a key whose subtree is not built yet (a
//! module's own theorems, attributes Lean code adds), its object sealed at once; under a built one it inserts into the
//! built subtree. Everything an object refers to is persistent, so reference counts, `reset` and the object walkers
//! never reach into it, and its subtree, once built, lives as long as the process.
use super::{create, insert, SimpTheorem};
use super::super::H;
use crate::core::Core;
use lean_rt::containers::{External, ExternalKind, StandIn};
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::Array;
use lean_rt::views::{self as lean, DiscrKey, DiscrTrie};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

/// External objects standing for a lazy subtree of a simp theorem trie's root.
pub(in crate::elab::lean_meta) const K_LAZY_TRIE: usize = 19;

type Trie = DiscrTrie<lean::MetaSimpTheorem>;
type Entry = (Ref<'static, Array<DiscrKey>>, Ref<'static, lean::MetaSimpTheorem>);
type Lazy<'a> = Ref<'a, External<LazyTrie>>;

/// Theorems to insert under one root key, in fold order, shared by the objects standing for its prefixes; with the
/// subtrees built so far, by the number of entries they hold.
struct Pending {
    entries: Vec<Entry>,
    built: Vec<(usize, Ref<'static, Trie>)>,
}

/// A lazy subtree: the first `len` entries of `pending` inserted into `base`.
pub(in crate::elab::lean_meta) struct LazyTrie {
    base: Option<Ref<'static, Trie>>,
    pending: RefCell<Rc<RefCell<Pending>>>,
    len: Cell<usize>,
    /// Whether the running fold may still append to this object.
    open: Cell<bool>,
    built: Cell<Option<Ref<'static, Trie>>>,
    /// Check mode only: the subtree as the eager fold builds it.
    eager: Cell<Option<Ref<'static, Trie>>>,
}

impl ExternalKind for LazyTrie {
    const KIND: usize = K_LAZY_TRIE;
}

impl StandIn for LazyTrie {
    type For = Trie;
}

/// The state of the import fold that makes lazy subtrees, and their counts.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct LazyTries {
    open: Vec<Lazy<'static>>,
    /// Whether the call running is an import fold's `addEntry`, whose root alterations defer.
    pub(in crate::elab::lean_meta) folding: bool,
    made: usize,
    forced: usize,
    /// Check mode (`LEAP_SIMP_VIEW=check`): each object also keeps the eager subtree, and is built and compared with
    /// it once its entries are fixed.
    check: Option<bool>,
}

impl LazyTries {
    /// Lazy subtrees made and built.
    pub(in crate::elab::lean_meta) fn counts(&self) -> (usize, usize) { (self.made, self.forced) }

    fn make(&mut self, lazy: LazyTrie) -> Lazy<'static> {
        let open = lazy.open.get();
        let o = Obj::<External<LazyTrie>>::new_persistent(lazy);
        if open { self.open.push(o); }
        self.made += 1;
        o
    }
}

/// Whether inserting under a root value defers: always in an import fold, else into a lazy subtree not built yet.
pub(in crate::elab::lean_meta) fn defers(lazy: &LazyTries, child: Option<Ref<Trie>>) -> bool {
    lazy.folding || child.and_then(|c| c.external::<LazyTrie>()).is_some_and(|l| l.get().built.get().is_none())
}

/// The root value under the theorem's first key after a deferred insertion of it ([`defers`]) into `child`, the value
/// there before (none when the key is new): a lazy subtree with the theorem appended, open to further appends only in
/// an import fold.
pub(in crate::elab::lean_meta) fn defer<C: Core>(rt: &mut Rt<H<C>>, child: Option<Obj<Trie>>, keys: Ref<Array<DiscrKey>>, value: Ref<lean::MetaSimpTheorem>) -> R<Obj<Trie>> {
    let check = checking(rt);
    let lazy_child = child.as_ref().and_then(|c| c.borrow().external::<LazyTrie>());
    let eager = if check {
        let before = match lazy_child {
            Some(l) => l.get().eager.get(),
            None => child.as_ref().map(|c| c.clone().persist()),
        };
        let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
        let built = match before {
            Some(b) => insert::<C, SimpTheorem>(rt, keys, value, 1, b.to_owned()),
            None => Ok(create::<C, SimpTheorem>(rt, keys, value, 1)),
        };
        rt.host.exts.lazy_tries.folding = folding;
        Some(built?.persist())
    } else { None };
    let entry = (keys.to_owned().persist(), value.to_owned().persist());
    let open = rt.host.exts.lazy_tries.folding;
    let next = match lazy_child {
        Some(l) => {
            let t = l.get();
            let pending = continued(&t.pending.borrow(), t.len.get());
            pending.borrow_mut().entries.push(entry);
            if t.open.get() && open {
                *t.pending.borrow_mut() = pending;
                t.len.set(t.len.get() + 1);
                t.eager.set(eager);
                None
            } else {
                Some(LazyTrie { base: t.base, pending: RefCell::new(pending), len: Cell::new(t.len.get() + 1), open: Cell::new(open), built: Cell::new(None), eager: Cell::new(eager) })
            }
        }
        None => {
            let pending = Rc::new(RefCell::new(Pending { entries: vec![entry], built: Vec::new() }));
            let base = child.as_ref().map(|c| c.clone().persist());
            Some(LazyTrie { base, pending: RefCell::new(pending), len: Cell::new(1), open: Cell::new(open), built: Cell::new(None), eager: Cell::new(eager) })
        }
    };
    let Some(next) = next else {
        return Ok(child.expect("the lazy subtree appended to"));
    };
    let made = rt.host.exts.lazy_tries.make(next);
    if !open && check {
        compare(rt, made)?;
    }
    // SAFETY (the orchestrator-approved stand-in site): every reader of a simp theorem trie's root value either checks
    // it with `Ref::external` first (`resolved`, `resolved_any`, `insert` through `Value::resolve`, `defers`) or reads
    // it through the host's projection protocol (`handles::case_tag` and `proj`, `ext_value`), which builds it.
    Ok(unsafe { made.stand_in() }.to_owned())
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
    let built = p.built.iter().filter(|(n, _)| *n <= len).copied().collect();
    Rc::new(RefCell::new(Pending { entries, built }))
}

/// The fold's state is kept: the objects it made stand for what they hold now.
pub(in crate::elab::lean_meta) fn seal<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    let sealed: Vec<Lazy<'static>> = rt.host.exts.lazy_tries.open.drain(..).collect();
    for l in &sealed {
        l.get().open.set(false);
    }
    if checking(rt) {
        for l in sealed { compare(rt, l)?; }
    }
    Ok(())
}

/// Check mode: build `l`'s entries beside it and compare the subtree with the eager one.
fn compare<C: Core>(rt: &mut Rt<H<C>>, l: Lazy<'static>) -> R<()> {
    let t = l.get();
    let (len, eager) = (t.len.get(), t.eager.get().expect("check mode's eager subtree"));
    // A fresh object for the same entries, which the check builds without building `l`.
    let probe = LazyTrie { base: t.base, pending: RefCell::new(t.pending.borrow().clone()), len: Cell::new(len), open: Cell::new(false), built: Cell::new(None), eager: Cell::new(None) };
    let probe = rt.host.exts.lazy_tries.make(probe);
    let built = force(rt, probe)?;
    if let Some(diff) = differ(built, eager) {
        return lean_rt::interp::trap(format!("a lazy simp subtree of {len} entries differs from the eager fold: {diff}"));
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

/// The subtree lazy subtree `l` stands for, built on first use: the entries folded by Lean's `insertAux` onto the
/// longest prefix of them built before, else onto its base. Building is import work.
fn force<C: Core>(rt: &mut Rt<H<C>>, l: Lazy<'_>) -> R<Ref<'static, Trie>> {
    let t = l.get();
    if let Some(b) = t.built.get() { return Ok(b); }
    let (len, pending) = (t.len.get(), t.pending.borrow().clone());
    let (from, start) = match pending.borrow().built.iter().filter(|(n, _)| *n <= len).max_by_key(|(n, _)| *n) {
        Some(&(n, b)) => (n, Some(b)),
        None => (0, t.base),
    };
    let entries: Vec<Entry> = pending.borrow().entries[from..len].to_vec();
    let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
    let built = super::super::super::env::import_work(rt, |rt| -> R<Obj<Trie>> {
        let mut node = start.map(|b| b.to_owned());
        for &(keys, value) in &entries {
            node = Some(match node {
                None => create::<C, SimpTheorem>(rt, keys, value, 1),
                Some(n) => insert::<C, SimpTheorem>(rt, keys, value, 1, n)?,
            });
        }
        Ok(node.expect("a lazy subtree's entry"))
    });
    rt.host.exts.lazy_tries.folding = folding;
    let built = built?.persist();
    pending.borrow_mut().built.push((len, built));
    t.built.set(Some(built));
    rt.host.exts.lazy_tries.forced += 1;
    Ok(built)
}

/// A theorem trie's root value as Leap's typed readers take it: the subtree a lazy one stands for, built.
pub(in crate::elab::lean_meta) fn resolved<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, Trie>) -> R<Ref<'a, Trie>> {
    match t.external::<LazyTrie>() {
        Some(l) => Ok(force(rt, l)?),
        None => Ok(t),
    }
}

/// [`resolved`] for a root value read with its values as any values (`getMatchCore`'s override).
pub(in crate::elab::lean_meta) fn resolved_any<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, DiscrTrie<Any>>) -> R<Ref<'a, DiscrTrie<Any>>> {
    match t.external::<LazyTrie>() {
        Some(l) => Ok(force(rt, l)?.erase_values()),
        None => Ok(t),
    }
}

/// [`resolved`] for an owned root value.
pub(in crate::elab::lean_meta) fn resolved_owned<C: Core>(rt: &mut Rt<H<C>>, t: Obj<Trie>) -> R<Obj<Trie>> {
    match t.borrow().external::<LazyTrie>() {
        Some(l) => force(rt, l).map(|b| b.to_owned()),
        None => Ok(t),
    }
}

/// The plain value of a lazy subtree, for a compacted region: the subtree built. None for another object.
pub(in crate::elab::lean_meta) fn value<C: Core>(rt: &mut Rt<H<C>>, o: Ref) -> R<Option<Obj>> {
    match o.external::<LazyTrie>() {
        Some(l) => Ok(Some(force(rt, l)?.to_owned().erase())),
        None => Ok(None),
    }
}

/// Field `i` of the `Trie.node` lazy subtree `o` stands for, borrowed from it.
pub(in crate::elab::lean_meta) fn field<'a, C: Core>(rt: &mut Rt<H<C>>, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
    let built = force(rt, o.external::<LazyTrie>().expect("a lazy subtree"))?;
    match i {
        0 => Ok(built.vs().erase()),
        1 => Ok(built.children().erase()),
        _ => lean_rt::interp::trap(format!("Trie field {i}")),
    }
}
