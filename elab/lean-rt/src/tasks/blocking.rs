//! Completion of work on another thread is delivered by the owner's event loop.
use super::{block, running, wake};
use crate::interp::{Host, R, Rt, trap};
use crate::prims::uv::{self, ffi::*};
use std::ffi::c_void;
use std::marker::PhantomData;
use std::sync::{Arc, Mutex, atomic::{AtomicUsize, Ordering}};

#[derive(Clone, Copy)]
struct Waiter {
    fiber: usize,
    request: usize,
}

enum Outcome<T> {
    Finished(std::thread::Result<T>),
    Abandoned,
}

struct Completion<T> {
    outcome: Option<Outcome<T>>,
    delivered: bool,
    waiter: Option<Waiter>,
}

/// Publish the worker's result to the runtime that submitted it.
pub struct WorkSender<T> {
    completion: Arc<Mutex<Completion<T>>>,
    handle: Option<usize>,
}

impl<T> WorkSender<T> {
    /// Complete the work once and notify the receiver's event loop.
    pub fn finish(mut self, value: T) {
        self.send(Outcome::Finished(Ok(value)));
    }

    fn send(&mut self, outcome: Outcome<T>) {
        let address = self.handle.take().expect("a work result is sent once");
        self.completion.lock().unwrap().outcome = Some(outcome);
        // SAFETY: the receiver's loop keeps this handle until its notification is delivered.
        unsafe { uv_async_send(address as *mut c_void); }
    }
}

impl<T> Drop for WorkSender<T> {
    fn drop(&mut self) {
        if self.handle.is_some() {
            self.send(Outcome::Abandoned);
        }
    }
}

/// Work submitted to another thread. The runtime blocks only when it needs the result.
pub struct WorkReceiver<H: Host, T> {
    completion: Arc<Mutex<Completion<T>>>,
    owner: PhantomData<*mut Rt<H>>,
}

impl<H: Host, T> WorkReceiver<H, T> {
    pub fn wait(self, rt: &mut Rt<H>) -> R<T> {
        static NEXT_REQUEST: AtomicUsize = AtomicUsize::new(0);
        let outcome = {
            let mut state = self.completion.lock().unwrap();
            if state.delivered {
                state.outcome.take()
            } else {
                let fiber = running(rt);
                let active = &mut rt.tasks.sched.fibers[fiber].as_mut().unwrap().io_request;
                if active.is_some() {
                    return trap("a synchronous callback started a second blocking I/O request");
                }
                let request = NEXT_REQUEST.fetch_add(1, Ordering::Relaxed);
                *active = Some(request);
                state.waiter = Some(Waiter { fiber, request });
                drop(state);
                while rt.tasks.sched.fibers[fiber].as_ref().unwrap().io_request.is_some() {
                    if let Err(error) = block(rt) {
                        rt.tasks.sched.fibers[fiber].as_mut().unwrap().io_request = None;
                        self.completion.lock().unwrap().waiter = None;
                        return Err(error);
                    }
                }
                self.completion.lock().unwrap().outcome.take()
            }
        };
        match outcome.expect("the event loop delivered the work result") {
            Outcome::Finished(Ok(value)) => Ok(value),
            Outcome::Finished(Err(panic)) => std::panic::resume_unwind(panic),
            Outcome::Abandoned => trap("background worker dropped its result"),
        }
    }
}

extern "C" fn on_ended<H: Host, T>(handle: *mut c_void) {
    let completion = unsafe { Arc::from_raw(uv_handle_get_data(handle).cast::<Mutex<Completion<T>>>()) };
    uv::close(handle);
    let waiter = {
        let mut state = completion.lock().unwrap();
        state.delivered = true;
        state.waiter.take()
    };
    if let Some(waiter) = waiter {
        uv::in_callback::<H>(|rt| {
            let fibers = &mut rt.tasks.sched.fibers;
            if let Some(Some(fiber)) = fibers.get_mut(waiter.fiber)
                && fiber.io_request == Some(waiter.request)
            {
                fiber.io_request = None;
                wake(rt, waiter.fiber);
            }
            Ok(())
        });
    }
}

/// Create a result channel whose sender can be moved to a worker. The event loop owns the notification until
/// the worker publishes or drops the sender.
pub fn background_work<H: Host, T: Send + 'static>() -> R<(WorkSender<T>, WorkReceiver<H, T>)> {
    let handle = uv::alloc_handle(UV_ASYNC);
    let status = unsafe { uv_async_init(uv::uv_loop(), handle, on_ended::<H, T>) };
    if status != 0 {
        uv::free_handle(handle);
        return trap(format!("initializing blocking I/O notification: {status}"));
    }
    let completion = Arc::new(Mutex::new(Completion { outcome: None, delivered: false, waiter: None }));
    let sent = Arc::into_raw(Arc::clone(&completion));
    unsafe { uv_handle_set_data(handle, sent.cast_mut().cast()); }
    Ok((
        WorkSender { completion: Arc::clone(&completion), handle: Some(handle as usize) },
        WorkReceiver { completion, owner: PhantomData },
    ))
}

/// Run a blocking call while the event loop and other tasks can make progress.
pub fn blocking<H: Host, T: Send + 'static>(rt: &mut Rt<H>, f: impl FnOnce() -> T + Send + 'static) -> R<T> {
    let fiber = running(rt);
    if rt.tasks.sched.fibers[fiber].as_ref().unwrap().io_request.is_some() {
        return trap("a synchronous callback started a second blocking I/O request");
    }
    let (mut sender, receiver) = background_work::<H, T>()?;
    if let Err(error) = std::thread::Builder::new().spawn(move || {
        sender.send(Outcome::Finished(std::panic::catch_unwind(std::panic::AssertUnwindSafe(f))));
    }) {
        return trap(format!("starting blocking I/O worker: {error}"));
    }
    receiver.wait(rt)
}
