//! `Std.Internal.UV.Signal`: Lean's `runtime/uv/signal.cpp`. A signal handler resolves the promise `next` gives with
//! the signal's number, once or on every delivery when repeating.
use super::ffi::*;
use super::{alloc_handle, close, handle_object, in_callback, uv_fail, uv_loop};
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::prims::io::{ok, unit};
use crate::prims::sys::{new_promise, promise_resolved, resolve};
use crate::typed::Erased;

pub const K_SIGNAL: usize = 202;

#[derive(Clone, Copy, PartialEq)]
enum State {
    Initial,
    Running,
    Finished,
}

struct Signal {
    uv: *mut uv_handle_t,
    signum: i32,
    repeating: bool,
    state: State,
    /// The promise of the next delivery (owned), if any.
    promise: O,
}

unsafe fn finalize(data: usize) {
    let s = unsafe { Box::from_raw(data as *mut Signal) };
    if !s.promise.is_null() {
        dec(s.promise);
    }
    close(s.uv);
}

fn signal<'a>(o: O) -> &'a mut Signal {
    unsafe { &mut *(external_data(o) as *mut Signal) }
}

fn finished(s: &Signal) -> bool {
    s.promise.is_null() || promise_resolved(s.promise)
}

extern "C" fn on_signal<H: Host>(h: *mut uv_handle_t, signum: i32) {
    let obj = handle_object(h);
    in_callback::<H>(|rt| {
        let s = signal(obj);
        if s.repeating {
            if !finished(s) {
                resolve(rt, s.promise, bx(signum as usize))?;
            }
        } else {
            if !s.promise.is_null() {
                resolve(rt, s.promise, bx(signum as usize))?;
            }
            unsafe { uv_signal_stop(s.uv) };
            s.state = State::Finished;
            dec(obj);
        }
        Ok(())
    });
}

/// The platform's signal for Lean's `Signal` number `n` (Linux's numbering), `0` for one Lean does not name.
fn platform_signal(n: i32) -> i32 {
    match n {
        1 => libc::SIGHUP,
        2 => libc::SIGINT,
        3 => libc::SIGQUIT,
        5 => libc::SIGTRAP,
        6 => libc::SIGABRT,
        10 => libc::SIGUSR1,
        12 => libc::SIGUSR2,
        14 => libc::SIGALRM,
        15 => libc::SIGTERM,
        17 => libc::SIGCHLD,
        18 => libc::SIGCONT,
        20 => libc::SIGTSTP,
        21 => libc::SIGTTIN,
        22 => libc::SIGTTOU,
        23 => libc::SIGURG,
        24 => libc::SIGXCPU,
        25 => libc::SIGXFSZ,
        26 => libc::SIGVTALRM,
        27 => libc::SIGPROF,
        28 => libc::SIGWINCH,
        29 => libc::SIGIO,
        31 => libc::SIGSYS,
        _ => 0,
    }
}

crate::prim! {
    /// `Signal.mk (signum : Int32) (repeating : Bool)`.
    pub(crate) fn signal_mk(rt, signum: u32, repeating: u8, _w: Erased) -> Obj {
        let uv = alloc_handle(UV_SIGNAL);
        let r = unsafe { uv_signal_init(uv_loop(), uv) };
        if r != 0 {
            unsafe { libc::free(uv) };
            return uv_fail(r);
        }
        let s = Box::new(Signal { uv, signum: platform_signal(signum as i32), repeating: repeating != 0, state: State::Initial, promise: std::ptr::null_mut() });
        let obj = unsafe { alloc_external_owned(K_SIGNAL, Box::into_raw(s) as usize, finalize) };
        unsafe { uv_handle_set_data(uv, obj as *mut _) };
        ok(obj)
    }
}

/// Start handler `obj`, with a new promise for its first delivery.
fn start<H: Host>(rt: &mut Rt<H>, obj: O) -> R<Obj> {
    let s = signal(obj);
    let promise = new_promise(rt);
    s.promise = promise;
    s.state = State::Running;
    inc(obj);
    inc(promise);
    let r = unsafe { if s.repeating { uv_signal_start(s.uv, on_signal::<H>, s.signum) } else { uv_signal_start_oneshot(s.uv, on_signal::<H>, s.signum) } };
    if r != 0 {
        s.state = State::Initial;
        s.promise = std::ptr::null_mut();
        dec(promise);
        dec(promise);
        dec(obj);
        return uv_fail(r);
    }
    ok(promise)
}

crate::prim! {
    /// `Signal.next (signal : @&)`: the promise of the next delivery, starting the handler the first time.
    pub(crate) fn signal_next(rt, obj: Ref, _w: Erased) -> Obj {
        let o = obj.raw();
        let s = signal(o);
        match (s.repeating, s.state) {
            (_, State::Initial) => start(rt, o),
            (true, State::Running) => {
                if finished(s) {
                    if !s.promise.is_null() {
                        dec(s.promise);
                    }
                    s.promise = new_promise(rt);
                }
                inc(s.promise);
                ok(s.promise)
            }
            _ if !s.promise.is_null() => {
                inc(s.promise);
                ok(s.promise)
            }
            _ => ok(new_promise(rt)),
        }
    }
}
crate::prim! {
    /// `Signal.stop (signal : @&)`.
    pub(crate) fn signal_stop(rt, obj: Ref, _w: Erased) -> Obj {
        let o = obj.raw();
        let s = signal(o);
        if s.state != State::Running {
            return unit();
        }
        let r = unsafe { uv_signal_stop(s.uv) };
        if !s.promise.is_null() {
            dec(s.promise);
            s.promise = std::ptr::null_mut();
        }
        s.state = State::Finished;
        dec(o);
        if r != 0 { uv_fail(r) } else { unit() }
    }
}
crate::prim! {
    /// `Signal.cancel (signal : @&)`: the pending promise is dropped; a one-shot handler stops and can start again.
    pub(crate) fn signal_cancel(rt, obj: Ref, _w: Erased) -> Obj {
        let o = obj.raw();
        let s = signal(o);
        if s.state == State::Running && !s.promise.is_null() {
            dec(s.promise);
            s.promise = std::ptr::null_mut();
            if !s.repeating {
                unsafe { uv_signal_stop(s.uv) };
                s.state = State::Initial;
                dec(o);
            }
        }
        unit()
    }
}
