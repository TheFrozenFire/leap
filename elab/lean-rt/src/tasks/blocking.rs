//! Blocking system calls run off the scheduler thread, touching only OS handles and Rust data.
//! Each call owns a libuv async handle that keeps the loop alive until the call signals completion.
use super::{block, running, wake};
use crate::interp::{Host, R, Rt, trap};
use crate::prims::uv::{self, ffi::*};
use std::ffi::c_void;
use std::sync::{Arc, Mutex, atomic::{AtomicUsize, Ordering}};

struct Completion {
    fiber: usize,
    request: usize,
}

extern "C" fn on_ended<H: Host>(handle: *mut c_void) {
    let completion = unsafe { Box::from_raw(uv_handle_get_data(handle).cast::<Completion>()) };
    uv::close(handle);
    uv::in_callback::<H>(|rt| {
        let fibers = &mut rt.tasks.sched.fibers;
        if let Some(Some(fiber)) = fibers.get_mut(completion.fiber)
            && fiber.io_request == Some(completion.request)
        {
            fiber.io_request = None;
            wake(rt, completion.fiber);
        }
        Ok(())
    });
}

/// Run a blocking call while the event loop and other tasks can make progress.
pub fn blocking<H: Host, T: Send + 'static>(rt: &mut Rt<H>, f: impl FnOnce() -> T + Send + 'static) -> R<T> {
    static NEXT_REQUEST: AtomicUsize = AtomicUsize::new(0);
    let request = NEXT_REQUEST.fetch_add(1, Ordering::Relaxed);
    let fiber = running(rt);
    if rt.tasks.sched.fibers[fiber].as_ref().unwrap().io_request.is_some() {
        return trap("a synchronous callback started a second blocking I/O request");
    }
    let handle = uv::alloc_handle(UV_ASYNC);
    let status = unsafe { uv_async_init(uv::uv_loop(), handle, on_ended::<H>) };
    if status != 0 {
        uv::free_handle(handle);
        return trap(format!("initializing blocking I/O notification: {status}"));
    }
    let completion = Box::into_raw(Box::new(Completion { fiber, request }));
    unsafe { uv_handle_set_data(handle, completion.cast()) };
    let result = Arc::new(Mutex::new(None));
    let output = Arc::clone(&result);
    let handle_address = handle as usize;
    if let Err(error) = std::thread::Builder::new().spawn(move || {
        let value = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
        *output.lock().unwrap() = Some(value);
        unsafe { uv_async_send(handle_address as *mut c_void) };
    }) {
        drop(unsafe { Box::from_raw(completion) });
        uv::close(handle);
        return trap(format!("starting blocking I/O worker: {error}"));
    }
    rt.tasks.sched.fibers[fiber].as_mut().unwrap().io_request = Some(request);
    while rt.tasks.sched.fibers[fiber].as_ref().unwrap().io_request.is_some() {
        if let Err(error) = block(rt) {
            rt.tasks.sched.fibers[fiber].as_mut().unwrap().io_request = None;
            return Err(error);
        }
    }
    let result = result.lock().unwrap().take().expect("the I/O worker published its result");
    match result {
        Ok(value) => Ok(value),
        Err(panic) => std::panic::resume_unwind(panic),
    }
}
