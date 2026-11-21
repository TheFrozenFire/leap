//! `Std.Internal.UV.Timer`: Lean's `runtime/uv/timer.cpp`. A timer fires once, or every period when repeating; `next`
//! gives the promise its next firing resolves.
use super::ffi::*;
use super::{alloc_handle, close, handle_object, in_callback, start_timer, uv_fail, uv_loop};
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::prims::io::{ok, unit};
use crate::tasks::{new_promise, promise_resolved, resolve};
use crate::typed::Erased;

pub const K_TIMER: usize = 201;

#[derive(Clone, Copy, PartialEq)]
enum State {
    Initial,
    Running,
    Finished,
}

struct Timer {
    uv: *mut uv_handle_t,
    timeout: u64,
    repeating: bool,
    state: State,
    /// The promise of the next firing (owned), if any.
    promise: O,
}

unsafe fn finalize(data: usize) {
    let t = unsafe { Box::from_raw(data as *mut Timer) };
    if !t.promise.is_null() {
        dec(t.promise);
    }
    close(t.uv);
}

fn timer<'a>(o: O) -> &'a mut Timer {
    unsafe { &mut *(external_data(o) as *mut Timer) }
}

extern "C" fn on_timer<H: Host>(h: *mut uv_handle_t) {
    let obj = handle_object(h);
    in_callback::<H>(|rt| {
        let t = timer(obj);
        if t.repeating {
            if !t.promise.is_null() && !promise_resolved(t.promise) {
                resolve(rt, t.promise, bx(0))?;
            }
        } else {
            if !t.promise.is_null() {
                resolve(rt, t.promise, bx(0))?;
            }
            unsafe { uv_timer_stop(t.uv) };
            t.state = State::Finished;
            // The loop no longer keeps the timer alive.
            dec(obj);
        }
        Ok(())
    });
}

crate::prim! {
    /// `Timer.mk (timeout : UInt64) (repeating : Bool)`.
    pub(crate) fn timer_mk(rt, timeout: u64, repeating: u8, _w: Erased) -> Obj {
        let uv = alloc_handle(UV_TIMER);
        let r = unsafe { uv_timer_init(uv_loop(), uv) };
        if r != 0 {
            unsafe { libc::free(uv) };
            return uv_fail(r);
        }
        let t = Box::new(Timer { uv, timeout, repeating: repeating != 0, state: State::Initial, promise: std::ptr::null_mut() });
        let obj = unsafe { alloc_external_owned(K_TIMER, Box::into_raw(t) as usize, finalize) };
        unsafe { uv_handle_set_data(uv, obj as *mut _) };
        ok(obj)
    }
}

/// Start timer `obj`, with a new promise for its first firing.
fn start<H: Host>(rt: &mut Rt<H>, obj: O) -> R<Obj> {
    let t = timer(obj);
    let promise = new_promise(rt);
    t.promise = promise;
    t.state = State::Running;
    // The loop keeps the timer alive while it runs.
    inc(obj);
    inc(promise);
    let (timeout, repeat) = if t.repeating { (0, t.timeout) } else { (t.timeout, 0) };
    let r = unsafe { start_timer(t.uv, on_timer::<H>, timeout, repeat) };
    if r != 0 {
        dec(obj);
        return uv_fail(r);
    }
    ok(promise)
}

crate::prim! {
    /// `Timer.next (timer : @&)`: the promise of the timer's next firing, starting it the first time.
    pub(crate) fn timer_next(rt, obj: Ref, _w: Erased) -> Obj {
        let o = obj.raw();
        let t = timer(o);
        match (t.repeating, t.state) {
            (_, State::Initial) => start(rt, o),
            (true, State::Running) => {
                if t.promise.is_null() || promise_resolved(t.promise) {
                    if !t.promise.is_null() {
                        dec(t.promise);
                    }
                    t.promise = new_promise(rt);
                }
                inc(t.promise);
                ok(t.promise)
            }
            _ if !t.promise.is_null() => {
                inc(t.promise);
                ok(t.promise)
            }
            _ => ok(new_promise(rt)),
        }
    }
}
crate::prim! {
    /// `Timer.reset (timer : @&)`: a running timer starts its period over.
    pub(crate) fn timer_reset(rt, obj: Ref, _w: Erased) -> Obj {
        let t = timer(obj.raw());
        if t.state != State::Running {
            return unit();
        }
        unsafe { uv_timer_stop(t.uv) };
        let r = unsafe { start_timer(t.uv, on_timer::<H>, t.timeout, if t.repeating { t.timeout } else { 0 }) };
        if r != 0 { uv_fail(r) } else { unit() }
    }
}
crate::prim! {
    /// `Timer.stop (timer : @&)`: the timer stops, its promise dropped.
    pub(crate) fn timer_stop(rt, obj: Ref, _w: Erased) -> Obj {
        let o = obj.raw();
        let t = timer(o);
        if !t.promise.is_null() {
            dec(t.promise);
            t.promise = std::ptr::null_mut();
        }
        if t.state == State::Running {
            unsafe { uv_timer_stop(t.uv) };
            t.state = State::Finished;
            dec(o);
        }
        unit()
    }
}
crate::prim! {
    /// `Timer.cancel (timer : @&)`: the pending promise is dropped; a one-shot timer stops and can start again.
    pub(crate) fn timer_cancel(rt, obj: Ref, _w: Erased) -> Obj {
        let o = obj.raw();
        let t = timer(o);
        if t.state == State::Running && !t.promise.is_null() {
            dec(t.promise);
            t.promise = std::ptr::null_mut();
            if !t.repeating {
                unsafe { uv_timer_stop(t.uv) };
                t.state = State::Initial;
                dec(o);
            }
        }
        unit()
    }
}
