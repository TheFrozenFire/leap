//! Who holds the meta layer and the native elaborator, which call each other: native code runs Lean code on the
//! layer's runtime, and the runtime's primitives call the native elaborator back. Each side reaches the other only
//! through a pointer the other published from its innermost live reference, so that no two live mutable references
//! to either exist and every access is derived from the reference whose holder is waiting on it:
//!
//! - native code enters the layer with [`Meta::enter`], which borrows the elaborator for the entry's lifetime and
//!   publishes it as the one the runtime's primitives call back ([`Lend::elab`]), and marks the layer held, so that
//!   entering it again while it is held fails instead of aliasing the runtime;
//! - a primitive reaches the elaborator with [`Lend::elab`], which borrows the runtime for as long and lends it, a
//!   pointer derived from that borrow, to the native code it calls: native code that enters the layer meanwhile
//!   gets the runtime the primitive waits on. A lend ends when its runtime is used again, and is not restored:
//!   native code is reached only through a fresh lend, from the host alone (`MetaHost::elab_held`, which marks the
//!   layer held), or outside every entry, where the outermost entry has restored the layer's own box.
//!
//! Each Lean task runs on a fiber of its own, which holds the layer and the elaborator as its own entries and lends
//! left them ([`Hold`]): a switch between fibers happens inside the runtime and exchanges what the fibers hold, so
//! that the guards on a fiber's stack ([`Entered`]) give back that fiber's holders, and the native code a fiber runs
//! works for the elaborator that fiber's entries published, never one another fiber's frames published. A fiber
//! that starts holds what the fiber that starts it holds. A realization works for an elaborator of its own
//! ([`MetaHost::replace_elab`]) that ends with it: a fiber that holds it must not run after that.
//!
//! Native code that runs Lean code while it holds part of the elaborator lends that part instead of the elaborator:
//! the engine lends itself to a custom unfolding predicate, which runs on an elaborator of its own holding the
//! engine's data for the call; the parser runs the parsers written in Lean through its one borrow of the elaborator
//! (`crate::parse::parsers::Host`), and a native parser Lean code calls back runs in the elaborator the calling
//! primitive lends.
//!
//! This module alone holds the elaborator's address: the slot's value, published by an entry and read by a lend
//! under the rules above, which make every dereference the only live use of the elaborator.
use super::{Meta, MetaHost};
use crate::elab::Elab;
use crate::core::Core;
use lean_rt::interp::Rt;
use std::cell::{Cell, RefCell};
use std::marker::PhantomData;

/// The slot's value while a holder uses the layer's runtime.
const HELD: *mut () = std::ptr::dangling_mut::<()>();

thread_local! {
    /// The thread's meta layer (a `Meta`): null until it loads; then a pointer to it derived from its innermost
    /// holder (the layer's own box, or the runtime a primitive lends), or `HELD` while a holder uses it.
    static META: Cell<*mut ()> = const { Cell::new(std::ptr::null_mut()) };
    /// Whether the meta layer failed to load (no image), and native code runs without it.
    static META_OFF: Cell<bool> = const { Cell::new(false) };
    /// The realizations' elaborators that are live, innermost last, by identity ([`MetaHost::replace_elab`]).
    static FORKS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    /// The identity of the last realization's elaborator.
    static LAST_FORK: Cell<u64> = const { Cell::new(0) };
}

/// Owns a worker thread's preinitialized meta layer until its elaborator has been dropped.
pub(in crate::elab) struct WorkerRuntimeLifetime {
    layer: Box<Meta<crate::meta::Meta>>,
}

impl Drop for WorkerRuntimeLifetime {
    fn drop(&mut self) {
        let p = META.replace(std::ptr::null_mut());
        assert_eq!(p, (&mut *self.layer as *mut Meta<crate::meta::Meta>).cast(),
            "a proof worker ends while its meta layer is held");
    }
}

pub(super) fn install_worker_runtime(mut layer: Box<Meta<crate::meta::Meta>>) -> WorkerRuntimeLifetime {
    assert!(META.get().is_null() && !META_OFF.get(), "a proof worker installs one meta layer");
    META.set((&mut *layer as *mut Meta<crate::meta::Meta>).cast());
    WorkerRuntimeLifetime { layer }
}

/// The native elaborator the runtime's primitives call back, published by the entry that runs them (`Meta::enter`),
/// with the identity of the realization whose elaborator it is (0 outside realizations).
pub(super) struct ElabSlot<C: Core> {
    elab: *mut Elab<C>,
    fork: u64,
}

impl<C: Core> Clone for ElabSlot<C> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<C: Core> Copy for ElabSlot<C> {}

impl<C: Core> ElabSlot<C> {
    pub(super) fn empty() -> Self {
        ElabSlot { elab: std::ptr::null_mut(), fork: 0 }
    }
}

/// The elaborator a runtime worked for before `MetaHost::replace_elab`, which `MetaHost::restore_elab` takes back; the
/// replacing elaborator stays borrowed until then.
#[must_use]
pub(super) struct OuterElab<'a, C: Core>(ElabSlot<C>, PhantomData<&'a mut Elab<C>>);

/// What a fiber holds of the layer and the elaborator: the slot's value and the elaborator the runtime's
/// primitives call back. The running fiber's is in the slot and the runtime's host; a suspended fiber's is in its
/// context, exchanged at each switch ([`Hold::exchange`]).
pub(super) struct Hold<C: Core> {
    meta: *mut (),
    elab: ElabSlot<C>,
}

impl<C: Core> Hold<C> {
    /// What the running fiber holds, for a fiber it starts.
    pub(super) fn running(host: &MetaHost<C>) -> Self {
        Hold { meta: META.get(), elab: host.elab }
    }

    /// Give the running fiber what this holds, the next fiber's, and keep what the running fiber held.
    pub(super) fn exchange(&mut self, host: &mut MetaHost<C>) {
        let fork = self.elab.fork;
        assert!(fork == 0 || FORKS.with(|f| f.borrow().contains(&fork)), "a Lean task runs after the realization it works for ended");
        self.meta = META.replace(self.meta);
        std::mem::swap(&mut self.elab, &mut host.elab);
    }
}

/// The meta layer, entered by native code (`Meta::enter`): the runtime, with the elaborator it borrows published to
/// the runtime's primitives. Dropping it gives both back to their outer holders.
pub(super) struct Entered<'a, C: Core> {
    meta: &'a mut Meta<C>,
    slot: *mut (),
    outer_elab: ElabSlot<C>,
    _elab: PhantomData<&'a mut Elab<C>>,
}

impl<C: Core> Meta<C> {
    /// The layer's slot value, loading the layer on first use; None when it is off.
    fn holder() -> Option<*mut Meta<C>> {
        if META_OFF.get() {
            return None;
        }
        let p = META.get();
        assert!(p != HELD, "the meta layer is entered while its runtime is in use");
        if !p.is_null() {
            return Some(p as *mut Meta<C>);
        }
        match Self::load() {
            Some(m) => {
                let p = Box::into_raw(m);
                META.set(p as *mut ());
                Some(p)
            }
            None => {
                META_OFF.set(true);
                None
            }
        }
    }

    /// The thread's meta layer, loaded on first use, working for `e` until the entry is dropped; None when the layer
    /// is off.
    pub(super) fn enter(e: &mut Elab<C>) -> Option<Entered<'_, C>> {
        Self::entered(e as *mut Elab<C>)
    }

    /// The thread's meta layer, loaded on first use, working for no elaborator: its primitives cannot call one back.
    pub(super) fn enter_alone<'a>() -> Option<Entered<'a, C>> {
        Self::entered(std::ptr::null_mut())
    }

    fn entered<'a>(e: *mut Elab<C>) -> Option<Entered<'a, C>> {
        let p = Self::holder()?;
        META.set(HELD);
        let meta = unsafe { &mut *p };
        let outer = meta.rt.host.elab;
        // Native code that a realization's elaborator lends enters for that elaborator.
        let fork = if std::ptr::eq(outer.elab, e) { outer.fork } else { 0 };
        let outer_elab = std::mem::replace(&mut meta.rt.host.elab, ElabSlot { elab: e, fork });
        Some(Entered { meta, slot: p as *mut (), outer_elab, _elab: PhantomData })
    }

    /// Whether the meta layer is loaded (`enter` loads it).
    pub(super) fn loaded() -> bool {
        !META.get().is_null()
    }

    /// The layer whose runtime `rt` is (a primitive's runtime is the layer's).
    pub(super) fn of(rt: &mut Rt<MetaHost<C>>) -> &mut Meta<C> {
        unsafe { &mut *(rt as *mut Rt<MetaHost<C>> as *mut Meta<C>) }
    }
}

impl<C: Core> Entered<'_, C> {
    /// Whether the runtime worked for this entry's elaborator before it: native code a Lean callback of the
    /// elaborator runs entered the layer.
    pub(super) fn reentered(&self) -> bool {
        std::ptr::eq(self.outer_elab.elab, self.meta.rt.host.elab.elab)
    }
}

impl<C: Core> std::ops::Deref for Entered<'_, C> {
    type Target = Meta<C>;
    fn deref(&self) -> &Meta<C> {
        self.meta
    }
}

impl<C: Core> std::ops::DerefMut for Entered<'_, C> {
    fn deref_mut(&mut self) -> &mut Meta<C> {
        self.meta
    }
}

impl<C: Core> Drop for Entered<'_, C> {
    fn drop(&mut self) {
        self.meta.rt.host.elab = self.outer_elab;
        META.set(self.slot);
    }
}

/// The runtime's way to the native elaborator and to native code that may enter the layer.
pub(super) trait Lend<C: Core> {
    /// Lend the runtime to the native code the caller runs next, until it uses the runtime again: native code that
    /// enters the layer meanwhile gets this runtime.
    fn lend(&mut self);
    /// The elaborator the runtime works for, with the runtime lent to the native code it runs (`lend`).
    fn elab(&mut self) -> &mut Elab<C>;
}

impl<C: Core> Lend<C> for Rt<MetaHost<C>> {
    fn lend(&mut self) {
        META.set(self as *mut Rt<MetaHost<C>> as *mut ());
    }

    fn elab(&mut self) -> &mut Elab<C> {
        let e = self.host.elab.elab;
        assert!(!e.is_null(), "the meta layer's runtime works for no elaborator");
        self.lend();
        unsafe { &mut *e }
    }
}

impl<C: Core> MetaHost<C> {
    /// The elaborator the runtime works for, reached from the host alone: the runtime stays held, so native code it
    /// runs cannot enter the layer.
    pub fn elab_held(&mut self) -> &mut Elab<C> {
        let e = self.elab.elab;
        assert!(!e.is_null(), "the meta layer's runtime works for no elaborator");
        if !META.get().is_null() {
            META.set(HELD);
        }
        unsafe { &mut *e }
    }

    /// The elaborator the runtime works for, read through a shared borrow of the host: nothing can run Lean code or
    /// enter the layer meanwhile.
    pub(super) fn elab_ref(&self) -> &Elab<C> {
        let e = self.elab.elab;
        assert!(!e.is_null(), "the meta layer's runtime works for no elaborator");
        unsafe { &*e }
    }

    /// `elab_ref` with the synchronized contexts, which the elaborator does not hold.
    pub(super) fn elab_and_sync(&mut self) -> (&Elab<C>, &mut super::state::Sync<C>) {
        let e = self.elab.elab;
        assert!(!e.is_null(), "the meta layer's runtime works for no elaborator");
        (unsafe { &*e }, &mut self.sync)
    }

    /// Have the runtime work for `e` until the returned token restores the elaborator it worked for: a primitive that
    /// runs Lean code for an elaborator of its own (a realization's fork), which stays borrowed meanwhile and is live
    /// until then.
    pub(super) fn replace_elab<'a>(&mut self, e: &'a mut Elab<C>) -> OuterElab<'a, C> {
        let fork = LAST_FORK.get() + 1;
        LAST_FORK.set(fork);
        FORKS.with(|f| f.borrow_mut().push(fork));
        OuterElab(std::mem::replace(&mut self.elab, ElabSlot { elab: e, fork }), PhantomData)
    }

    /// Work for the elaborator `replace_elab` replaced again; the replacing one ends.
    pub(super) fn restore_elab(&mut self, outer: OuterElab<'_, C>) {
        let ended = FORKS.with(|f| f.borrow_mut().pop());
        assert_eq!(ended, Some(self.elab.fork), "a realization's elaborator ends while it works for another");
        self.elab = outer.0;
    }

    /// Whether the runtime works for an elaborator (not during the runtime's initializers).
    pub(super) fn has_elab(&self) -> bool {
        !self.elab.elab.is_null()
    }

}

#[cfg(test)]
impl<C: Core> MetaHost<C> {
    /// Have the runtime of a layer a test loaded work for `e`, or for none.
    pub(super) fn set_test_elab(&mut self, e: *mut Elab<C>) {
        self.elab = ElabSlot { elab: e, fork: 0 };
    }
}
