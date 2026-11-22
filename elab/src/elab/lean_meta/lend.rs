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
//! A fiber switch happens inside the runtime, where the layer is held or lent on every fiber alike, and native code
//! a fiber runs is reached through a lend of its own, so the slot needs no switching.
use super::{Meta, MetaHost};
use crate::elab::Elab;
use crate::core::Core;
use lean_rt::interp::Rt;
use std::cell::Cell;
use std::marker::PhantomData;

/// The slot's value while a holder uses the layer's runtime.
const HELD: *mut () = std::ptr::dangling_mut::<()>();

thread_local! {
    /// The thread's meta layer (a `Meta`): null until it loads; then a pointer to it derived from its innermost
    /// holder (the layer's own box, or the runtime a primitive lends), or `HELD` while a holder uses it.
    static META: Cell<*mut ()> = const { Cell::new(std::ptr::null_mut()) };
    /// Whether the meta layer failed to load (no image), and native code runs without it.
    static META_OFF: Cell<bool> = const { Cell::new(false) };
}

/// The native elaborator the runtime's primitives call back, published by the entry that runs them (`Meta::enter`).
pub(super) struct ElabSlot<C: Core>(*mut Elab<C>);

impl<C: Core> ElabSlot<C> {
    pub(super) fn empty() -> Self {
        ElabSlot(std::ptr::null_mut())
    }
}

/// The elaborator a runtime worked for before `MetaHost::replace_elab`, which `MetaHost::restore_elab` takes back; the
/// replacing elaborator stays borrowed until then.
#[must_use]
pub(super) struct OuterElab<'a, C: Core>(*mut Elab<C>, PhantomData<&'a mut Elab<C>>);

/// The meta layer, entered by native code (`Meta::enter`): the runtime, with the elaborator it borrows published to
/// the runtime's primitives. Dropping it gives both back to their outer holders.
pub(super) struct Entered<'a, C: Core> {
    meta: &'a mut Meta<C>,
    slot: *mut (),
    outer_elab: *mut Elab<C>,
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

    /// The thread's meta layer, entered by native code that runs inside a lend and has no elaborator at hand: the
    /// engine's custom unfolding predicate (`CanUnfold`), which the engine calls while it holds itself. The entry
    /// keeps working for the elaborator the lending primitive reached, whose engine the predicate's Lean code then
    /// reads while it is borrowed.
    pub(super) fn reenter<'a>() -> Entered<'a, C> {
        let p = Self::holder().expect("a loaded meta layer");
        META.set(HELD);
        let meta = unsafe { &mut *p };
        let outer_elab = meta.rt.host.elab.0;
        Entered { meta, slot: p as *mut (), outer_elab, _elab: PhantomData }
    }

    fn entered<'a>(e: *mut Elab<C>) -> Option<Entered<'a, C>> {
        let p = Self::holder()?;
        META.set(HELD);
        let meta = unsafe { &mut *p };
        let outer_elab = std::mem::replace(&mut meta.rt.host.elab.0, e);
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
    /// Whether the elaborator the runtime worked for before this entry is `e`.
    pub(super) fn entered_from(&self, e: *const Elab<C>) -> bool {
        std::ptr::eq(self.outer_elab, e)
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
        self.meta.rt.host.elab.0 = self.outer_elab;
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
        let e = self.host.elab.0;
        assert!(!e.is_null(), "the meta layer's runtime works for no elaborator");
        self.lend();
        unsafe { &mut *e }
    }
}

impl<C: Core> MetaHost<C> {
    /// The elaborator the runtime works for, reached from the host alone: the runtime stays held, so native code it
    /// runs cannot enter the layer.
    pub fn elab_held(&mut self) -> &mut Elab<C> {
        let e = self.elab.0;
        assert!(!e.is_null(), "the meta layer's runtime works for no elaborator");
        if !META.get().is_null() {
            META.set(HELD);
        }
        unsafe { &mut *e }
    }

    /// The elaborator the runtime works for, read through a shared borrow of the host: nothing can run Lean code or
    /// enter the layer meanwhile.
    pub(super) fn elab_ref(&self) -> &Elab<C> {
        let e = self.elab.0;
        assert!(!e.is_null(), "the meta layer's runtime works for no elaborator");
        unsafe { &*e }
    }

    /// Have the runtime work for `e` until the returned token restores the elaborator it worked for: a primitive that
    /// runs Lean code for an elaborator of its own (a realization's fork), which stays borrowed meanwhile.
    pub(super) fn replace_elab<'a>(&mut self, e: &'a mut Elab<C>) -> OuterElab<'a, C> {
        OuterElab(std::mem::replace(&mut self.elab.0, e), PhantomData)
    }

    /// Work for the elaborator `replace_elab` replaced again.
    pub(super) fn restore_elab(&mut self, outer: OuterElab<'_, C>) {
        self.elab.0 = outer.0;
    }

    /// Whether the runtime works for an elaborator (not during the runtime's initializers).
    pub(super) fn has_elab(&self) -> bool {
        !self.elab.0.is_null()
    }

    /// Whether the runtime works for `e`.
    pub(super) fn works_for(&self, e: *const Elab<C>) -> bool {
        std::ptr::eq(self.elab.0, e)
    }
}

#[cfg(test)]
impl<C: Core> MetaHost<C> {
    /// Have the runtime of a layer a test loaded work for `e`, or for none.
    pub(super) fn set_test_elab(&mut self, e: *mut Elab<C>) {
        self.elab.0 = e;
    }
}
