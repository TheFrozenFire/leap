//! Blocking system calls (reading a pipe, waiting for a child, taking a file lock) without stalling the other tasks:
//! the call runs on a thread of its own, touching no Lean object, while the task that made it waits; the call's end
//! wakes the event loop through a libuv async handle, which wakes the task.
use super::{block, running, wake};
use crate::interp::{Host, R, Rt};
use crate::prims::uv::ffi::*;
use std::ffi::c_void;
use std::sync::{Arc, Mutex};

/// The fibers whose calls ended, filled by the calls' threads.
static ENDED: Mutex<Vec<usize>> = Mutex::new(Vec::new());

/// The async handle the calls' threads signal, once made, and the number of calls running.
#[derive(Default)]
pub(crate) struct Completions {
    handle: Option<usize>,
    running: usize,
}

extern "C" fn on_ended<H: Host>(_h: *mut c_void) {
    let ended = std::mem::take(&mut *ENDED.lock().unwrap());
    crate::prims::uv::in_callback::<H>(|rt| {
        for f in ended {
            wake(rt, f);
        }
        Ok(())
    });
}

/// The async handle, which keeps the loop alive only while calls run.
fn handle<H: Host>(rt: &mut Rt<H>) -> *mut c_void {
    if let Some(h) = rt.tasks.blocking.handle {
        return h as *mut c_void;
    }
    // `UV_ASYNC`.
    let h = crate::prims::uv::alloc_handle(1);
    unsafe {
        uv_async_init(crate::prims::uv::uv_loop(), h, on_ended::<H>);
        uv_unref(h);
    }
    rt.tasks.blocking.handle = Some(h as usize);
    h
}

/// `f()`, a blocking call: in place when no other task could run meanwhile, otherwise on a thread of its own while
/// the running task waits.
pub fn blocking<H: Host, T: Send + 'static>(rt: &mut Rt<H>, f: impl FnOnce() -> T + Send + 'static) -> R<T> {
    if rt.tasks.alone() {
        return Ok(f());
    }
    let h = handle(rt) as usize;
    let fiber = running(rt);
    let slot: Arc<Mutex<Option<T>>> = Arc::new(Mutex::new(None));
    let out = slot.clone();
    if rt.tasks.blocking.running == 0 {
        unsafe { uv_ref(h as *mut c_void) };
    }
    rt.tasks.blocking.running += 1;
    std::thread::spawn(move || {
        let v = f();
        *out.lock().unwrap() = Some(v);
        ENDED.lock().unwrap().push(fiber);
        unsafe { uv_async_send(h as *mut c_void) };
    });
    let r = loop {
        if let Some(v) = slot.lock().unwrap().take() {
            break Ok(v);
        }
        if let Err(e) = block(rt) {
            break Err(e);
        }
    };
    rt.tasks.blocking.running -= 1;
    if rt.tasks.blocking.running == 0 {
        unsafe { uv_unref(h as *mut c_void) };
    }
    r
}
