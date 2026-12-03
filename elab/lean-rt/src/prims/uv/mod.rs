//! Lean's `runtime/uv`: the timers, signals, name resolution, TCP and UDP sockets and system queries of
//! `Std.Internal.UV` and `Std.Net`, over libuv 1.48 as stock links it.
//!
//! Each runtime thread has an event loop of its own, and one task runs at a time on a thread, so the loop needs no lock
//! and no thread of its own: it runs while a task waits on a promise ([`run_once`]), and its callbacks resolve the
//! promises of the operations they complete. A handle's Lean
//! object is an external object owning the handle's state; the loop keeps it alive (a reference) while the handle is
//! active, as stock's does.
pub mod addr;
pub mod dns;
pub mod ffi;
pub mod signal;
pub mod system;
pub mod tcp;
pub mod timer;
pub mod udp;

use crate::interp::{Host, R, Rt, Trap};
use crate::obj::*;
use crate::tasks::Promise;
use ffi::*;
use std::cell::{Cell, RefCell};
use std::ffi::c_void;

thread_local! {
    /// The thread's event loop, once an operation of this module has used it (null before).
    static LOOP: Cell<*mut uv_loop_t> = const { Cell::new(std::ptr::null_mut()) };
    /// The runtime running the loop, while it runs, for the callbacks.
    static CURRENT: Cell<*mut c_void> = const { Cell::new(std::ptr::null_mut()) };
    /// The first failure of a callback in the loop's current run.
    static FAILURE: RefCell<Option<Trap>> = const { RefCell::new(None) };
}

/// Whether this thread's event loop exists: an operation of this module has used it.
pub fn used() -> bool { !LOOP.with(|l| l.get()).is_null() }

/// The thread's event loop, made on first use. It lives as long as the process: its handles' memory is the runtime's.
pub fn uv_loop() -> *mut uv_loop_t {
    LOOP.with(|l| {
        if l.get().is_null() {
            let size = unsafe { uv_loop_size() };
            let p = unsafe { std::alloc::alloc_zeroed(std::alloc::Layout::from_size_align(size, 16).unwrap()) } as *mut uv_loop_t;
            assert!(!p.is_null() && unsafe { uv_loop_init(p) } == 0, "libuv loop initialization");
            l.set(p);
        }
        l.get()
    })
}

/// Schedule a timer against the current clock, including after time spent running Lean between polls.
pub(crate) unsafe fn start_timer(h: *mut uv_handle_t, cb: uv_timer_cb, timeout: u64, repeat: u64) -> i32 {
    unsafe {
        uv_update_time(uv_loop());
        uv_timer_start(h, cb, timeout, repeat)
    }
}

pub(crate) fn inside_run() -> bool {
    CURRENT.with(|c| !c.get().is_null())
}

/// Dispatch pending completions, or run the event loop once if it can make progress.
pub fn run_once<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    if inside_run() {
        // libuv's loop does not run inside its own callbacks.
        return crate::interp::trap("a task blocked inside an event callback");
    }
    if crate::tasks::run_event_completions(rt)? {
        return Ok(true);
    }
    if LOOP.with(|l| l.get().is_null()) || unsafe { uv_loop_alive(uv_loop()) } == 0 {
        return Ok(false);
    }
    let previous = CURRENT.with(|c| c.replace(rt as *mut Rt<H> as *mut c_void));
    unsafe { uv_run(uv_loop(), UV_RUN_ONCE) };
    CURRENT.with(|c| c.set(previous));
    match FAILURE.with(|f| f.borrow_mut().take()) {
        Some(t) => Err(t),
        None => {
            crate::tasks::run_event_completions(rt)?;
            Ok(true)
        }
    }
}

/// Dispatch ready I/O callbacks without sleeping while another runtime may complete a task.
pub(crate) fn poll_nowait<H: Host>(rt: &mut Rt<H>) -> R<()> {
    if inside_run() {
        return crate::interp::trap("a task blocked inside an event callback");
    }
    crate::tasks::run_event_completions(rt)?;
    if !LOOP.with(|l| l.get().is_null()) && unsafe { uv_loop_alive(uv_loop()) } != 0 {
        let previous = CURRENT.with(|c| c.replace(rt as *mut Rt<H> as *mut c_void));
        unsafe { uv_run(uv_loop(), UV_RUN_NOWAIT) };
        CURRENT.with(|c| c.set(previous));
        if let Some(error) = FAILURE.with(|f| f.borrow_mut().take()) {
            return Err(error);
        }
        crate::tasks::run_event_completions(rt)?;
    }
    Ok(())
}

/// Run `f` with the runtime running the loop, from a callback; its failure ends the run.
pub(crate) fn in_callback<H: Host>(f: impl FnOnce(&mut Rt<H>) -> R<()>) {
    let rt = CURRENT.with(|c| c.get()) as *mut Rt<H>;
    assert!(!rt.is_null(), "a libuv callback outside the loop's run");
    if let Err(t) = f(unsafe { &mut *rt }) {
        FAILURE.with(|f| { f.borrow_mut().get_or_insert(t); });
    }
}

/// Memory for a handle of type `t`.
pub(crate) fn alloc_handle(t: i32) -> *mut uv_handle_t {
    unsafe { libc::malloc(uv_handle_size(t)) }
}
/// Memory for a request of type `t`.
pub(crate) fn alloc_req(t: i32) -> *mut uv_req_t {
    unsafe { libc::malloc(uv_req_size(t)) }
}
pub(crate) extern "C" fn free_handle(h: *mut uv_handle_t) {
    unsafe { libc::free(h) }
}
/// Close handle `h`, freeing its memory once closed.
pub(crate) fn close(h: *mut uv_handle_t) {
    unsafe { uv_close(h, Some(free_handle)) }
}
/// A libuv handle's state, owned by its Lean object (an external object of kind `KIND`), which closes its handle
/// when released. Its fields change through `Cell`s: Lean code and callbacks reach it through shared references.
pub(crate) trait UvState: Sized + 'static {
    const KIND: usize;
    /// The libuv handle, closed (and its memory freed) when the state is released.
    fn handle(&self) -> *mut uv_handle_t;
}

/// A Lean object owning a `T` ([`UvState`]).
pub(crate) struct Handle<T>(std::marker::PhantomData<T>);

/// A new handle object owning `state`, which its libuv handle names as its data.
pub(crate) fn new_handle<T: UvState>(state: T) -> Obj<Handle<T>> {
    unsafe fn finalize<T: UvState>(data: usize) {
        // SAFETY: the object's data is the `T` `new_handle` boxed, released once.
        let state = unsafe { Box::from_raw(data as *mut T) };
        close(state.handle());
    }
    let uv = state.handle();
    // SAFETY: an external object of `T`'s kind owning the boxed state, released by `finalize`.
    let obj: Obj<Handle<T>> = unsafe { Obj::from_raw(alloc_external_owned(T::KIND, Box::into_raw(Box::new(state)) as usize, finalize::<T>)).cast() };
    // SAFETY: the handle's data slot names its object, which owns the handle.
    unsafe { uv_handle_set_data(uv, obj.borrow().raw() as *mut _) };
    obj
}

impl<'a, T: UvState> Ref<'a, Handle<T>> {
    /// The handle's state.
    pub(crate) fn state(self) -> &'a T {
        assert!(self.is_external(), "a libuv handle object");
        // SAFETY: an external object; its kind says it holds a `T`, which lives while the object does.
        unsafe {
            assert_eq!(external_kind(self.raw()), T::KIND, "a libuv handle object of another kind");
            &*(external_data(self.raw()) as *const T)
        }
    }
}

/// The Lean object of handle `h`, which a callback borrows while the loop keeps it alive.
pub(crate) fn handle_ref<'a, T: UvState>(h: *mut uv_handle_t) -> Ref<'a, Handle<T>> {
    // SAFETY: `new_handle` set the handle's data to its object.
    unsafe { Ref::from_raw(uv_handle_get_data(h) as O).cast() }
}

/// Give request `req` `data`, boxed, which its completion callback takes back with [`take_req_data`].
///
/// # Safety
/// `req` is a request whose data slot is free.
pub(crate) unsafe fn set_req_data<T>(req: *mut uv_req_t, data: T) {
    // SAFETY: the caller's.
    unsafe { uv_req_set_data(req, Box::into_raw(Box::new(data)) as *mut _) }
}

/// The data [`set_req_data`] gave request `req`.
///
/// # Safety
/// `req`'s data was set by `set_req_data::<T>`, and is taken once.
pub(crate) unsafe fn take_req_data<T>(req: *mut uv_req_t) -> T {
    // SAFETY: the caller's.
    *unsafe { Box::from_raw(uv_req_get_data(req) as *mut T) }
}

/// `EST.Out.ok v`.
pub(crate) fn ok_value<T>(v: Obj<T>) -> R<Obj> {
    Ok(Obj::<crate::view::IoResult<T>>::ok(v).erase())
}
/// `Except.ok v`.
pub(crate) fn except_ok(v: Obj) -> Obj {
    Obj::ctor(1, [v], 0)
}
/// `Except.error e`.
pub(crate) fn except_error(e: Obj) -> Obj {
    Obj::ctor(0, [e], 0)
}
/// `IO.Error` of libuv error `code`.
pub(crate) fn uv_error(code: i32) -> Obj {
    // SAFETY: `uv_error` gives an owned `IO.Error`.
    unsafe { Obj::from_raw(super::io::uv_error(code, -code, None)) }
}
/// `EST.Out.error` of libuv error `code`.
pub(crate) fn uv_fail(code: i32) -> R<crate::obj::Obj> {
    super::io::fail(uv_error(code).into_raw())
}
/// `0` as success (`Unit`), otherwise the error of libuv error `code`.
pub(crate) fn uv_status(code: i32) -> R<crate::obj::Obj> {
    if code == 0 { super::io::unit() } else { uv_fail(code) }
}
/// `lean_promise_resolve_with_code`: resolve `promise` with `Except.ok ()` for status `0`, else with the error.
pub(crate) fn resolve_with_code<H: Host>(rt: &mut Rt<H>, promise: Ref<'_, Promise>, status: i32) -> R<()> {
    let v = if status == 0 { except_ok(Obj::scalar(0)) } else { except_error(uv_error(status)) };
    crate::tasks::resolve(rt, promise, v)
}

crate::prim! {
    /// `Std.Internal.UV.Loop.configure (options)`: { accumulateIdleTime, blockSigProfSignal : Bool }.
    pub(crate) fn loop_configure(rt, options: crate::obj::Obj, _w: crate::typed::Erased) -> crate::obj::Obj {
        let (accum, block) = unsafe { (*ctor_scalar(options.borrow().raw(), 0, 0) != 0, *ctor_scalar(options.borrow().raw(), 0, 1) != 0) };
        if accum {
            let r = unsafe { uv_loop_configure(uv_loop(), UV_METRICS_IDLE_TIME) };
            if r != 0 { return uv_fail(r); }
        }
        if block {
            let r = unsafe { uv_loop_configure(uv_loop(), UV_LOOP_BLOCK_SIGNAL, libc::SIGPROF) };
            if r != 0 { return uv_fail(r); }
        }
        Ok(crate::obj::Obj::scalar(0))
    }
}
crate::prim! {
    /// `Std.Internal.UV.Loop.alive`.
    pub(crate) fn loop_alive(rt, _w: crate::typed::Erased) -> bool {
        Ok(unsafe { uv_loop_alive(uv_loop()) } != 0)
    }
}
