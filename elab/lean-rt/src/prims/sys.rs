//! References, thunks, tasks, `IO` and the rest of the runtime the meta code reaches.
//!
//! Ready tasks run eagerly; continuations of unresolved promises run when their result is forced. `IO` actions take the
//! world token (an erased argument) and return `EST.Out.ok a` (tag 0) or `EST.Out.error e` (tag 1);
//! `BaseIO` actions, which cannot fail, return their value directly.
use super::num::mk_nat_u64;
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::typed::Erased;

/// A new value, owned by the caller.
fn o(x: O) -> R<Obj> {
    Ok(unsafe { Obj::from_raw(x) })
}
/// `EST.Out.ok v`, the result of an `IO`, `EIO` or `CoreM` primitive. A `BaseIO` primitive returns `v` itself (`Unit`
/// as `bx(0)`): Lean would take the wrapper for its value.
pub fn io_ok(v: O) -> O {
    unsafe {
        let r = alloc_ctor(0, 1, 0);
        ctor_set(r, 0, v);
        r
    }
}
pub fn io_error_msg(msg: &str) -> O {
    // `IO.Error.userError (msg : String)` is constructor 18 of `IO.Error`.
    unsafe {
        let e = alloc_ctor(18, 1, 0);
        ctor_set(e, 0, mk_string(msg));
        let r = alloc_ctor(1, 1, 0);
        ctor_set(r, 0, e);
        r
    }
}

/// Allocate a cell owned by this native invocation. Images and escaped cells have no owner.
fn cell<H: Host>(rt: &mut Rt<H>, tag: u8, value: O, function: O) -> O {
    let context = H::cell_context(rt);
    unsafe {
        let result = alloc_cell(tag, value, function);
        set_cell_context(result, context);
        result
    }
}

/// Consume a value for storage in a cell that can outlive this native invocation.
fn stored<H: Host>(rt: &mut Rt<H>, target: O, value: O) -> R<O> {
    if unsafe { cell_context(target) } == H::cell_context(rt) { return Ok(value); }
    let result = H::retain_value(rt, value);
    dec(value);
    unsafe { set_cell_context(target, ESCAPED_CONTEXT); }
    result
}

// `ST.Ref`: `(σ α : erased) (r : @& Ref) ... (world)`.
crate::prim! {
    pub(crate) fn ref_mk(rt, _s: Erased, _t: Erased, v: Obj, _w: Erased) -> Obj {
        o(cell(rt, REF, v.into_raw(), bx(0)))
    }
}
crate::prim! {
    pub(crate) fn ref_get(rt, _s: Erased, _t: Erased, r: Ref, _w: Erased) -> Obj {
        let v = unsafe { *cell_val(r.raw()) };
        inc(v);
        o(v)
    }
}
crate::prim! {
    pub(crate) fn ref_put(rt, _s: Erased, _t: Erased, r: Ref, v: Obj, _w: Erased) -> Obj {
        ref_set(rt, r.raw(), v.into_raw())?;
        Ok(Obj::scalar(0))
    }
}

/// Store an owned value with the same escaped-cell handling as `ST.Prim.Ref.put`.
pub fn ref_set<H: Host>(rt: &mut Rt<H>, reference: O, value: O) -> R<()> {
    let value = stored(rt, reference, value)?;
    unsafe {
        let p = cell_val(reference);
        let old = *p;
        *p = value;
        dec(old);
    }
    Ok(())
}
crate::prim! {
    pub(crate) fn ref_swap(rt, _s: Erased, _t: Erased, r: Ref, v: Obj, _w: Erased) -> Obj {
        let value = stored(rt, r.raw(), v.into_raw())?;
        unsafe {
            let p = cell_val(r.raw());
            let old = *p;
            *p = value;
            o(old)
        }
    }
}
crate::prim! {
    pub(crate) fn ref_take(rt, _s: Erased, _t: Erased, r: Ref, _w: Erased) -> Obj {
        unsafe {
            let p = cell_val(r.raw());
            let old = *p;
            *p = bx(0);
            o(old)
        }
    }
}
crate::prim! {
    pub(crate) fn ref_ptr_eq(rt, _s: Erased, _t: Erased, r1: Ref, r2: Ref, _w: Erased) -> bool {
        Ok(unsafe { *cell_val(r1.raw()) == *cell_val(r2.raw()) })
    }
}

// Thunks: the value, or null while the closure (taking `Unit`) has not run.
crate::prim! {
    pub(crate) fn thunk_mk(rt, _t: Erased, f: Obj) -> Obj {
        o(cell(rt, THUNK, std::ptr::null_mut(), f.into_raw()))
    }
}
crate::prim! {
    pub(crate) fn thunk_pure(rt, _t: Erased, v: Obj) -> Obj {
        o(cell(rt, THUNK, v.into_raw(), bx(0)))
    }
}
pub fn thunk_force<H: Host>(rt: &mut Rt<H>, t: O) -> R<O> {
    unsafe {
        let v = *cell_val(t);
        if !v.is_null() {
            return Ok(v);
        }
        let f = *cell_fun(t);
        *cell_fun(t) = bx(0);
        let v = rt.apply(f, &[bx(0)])?;
        let v = stored(rt, t, v)?;
        if is_persistent(t) {
            mark_persistent(v);
        }
        *cell_val(t) = v;
        Ok(v)
    }
}
crate::prim! {
    pub(crate) fn thunk_get(rt, _t: Erased, t: Ref) -> Obj {
        let v = thunk_force(rt, t.raw())?;
        inc(v);
        o(v)
    }
}

// Tasks, run eagerly: a task runs when it is created, or, waiting on a task that has no value yet, when that task
// gets its value. A pending task waiting on another is one of its dependents ([`Tasks`]).
/// The pending tasks' dependents, and the dependents ready to run.
#[derive(Default)]
pub struct Tasks {
    /// The tasks (owned) waiting on each pending task, by its address.
    dependents: rustc_hash::FxHashMap<usize, Vec<usize>>,
    /// The dedicated (not `sync`) tasks (owned) whose source has its value, in the order they became ready: stock
    /// runs them on its worker threads, here the next time a task waits ([`run_ready`]).
    ready: std::collections::VecDeque<usize>,
}

impl Tasks {
    /// Drop the dedicated tasks of a declaration that no wait ran: they cannot run outside its elaboration.
    pub fn end_declaration(&mut self) {
        for d in self.ready.drain(..) {
            dec(d as O);
        }
    }
}

/// A scheduled task has its own thread-local heartbeat count and, as a thread of its own in stock would, the process's
/// standard streams. Synchronous continuations keep the caller's.
pub(crate) fn with_task<H: Host, T>(rt: &mut Rt<H>, isolated: bool, action: impl FnOnce(&mut Rt<H>) -> R<T>) -> R<T> {
    H::task_begin(rt, isolated);
    let saved = isolated.then(|| {
        let saved = crate::obj::heartbeats();
        crate::obj::set_heartbeats(0);
        (saved, rt.io.take_streams())
    });
    let result = action(rt);
    H::task_end(rt);
    if let Some((heartbeats, streams)) = saved {
        crate::obj::set_heartbeats(heartbeats);
        rt.io.set_streams(streams);
    }
    result
}

crate::prim! {
    pub(crate) fn task_pure(rt, _t: Erased, v: Obj) -> Obj {
        o(cell(rt, TASK, v.into_raw(), bx(0)))
    }
}
crate::prim! {
    /// `Task.get (t)`, consuming `t`.
    pub(crate) fn task_get_own(rt, _t: Erased, t: Obj) -> Obj {
        task_value(rt, t.into_raw()).and_then(o)
    }
}

// A continuation's constructor tag: whether `f` gives a task (a bind), takes the world (`BaseIO`), forwards the value
// of a task a bind gave (`f` unused), and runs synchronously when its source gets its value.
const BIND: u8 = 1;
const IO: u8 = 2;
const FORWARD: u8 = 4;
const SYNC: u8 = 8;

/// Run task `t` as far as it goes without a value of a task that waits on an unresolved promise: whether `t` has its
/// value. A task left pending is a dependent of the task it waits on. While its function runs, a task's continuation is
/// out of its cell, so that a wait on it from within sees it pending rather than running it again.
fn advance<H: Host>(rt: &mut Rt<H>, t: O) -> R<bool> {
    unsafe {
        if !(*cell_val(t)).is_null() { return Ok(true); }
        let continuation = *cell_fun(t);
        if is_scalar(continuation) { return Ok(false); }
        let source = ctor_get(continuation, 0);
        // Advancing the source can run `t` as its dependent; the reference keeps the continuation's address `t`'s.
        inc(continuation);
        let ready = advance(rt, source);
        let replaced = *cell_fun(t) != continuation;
        dec(continuation);
        if !ready? { return Ok(false); }
        if replaced { return Ok(!(*cell_val(t)).is_null()); }
        *cell_fun(t) = bx(0);
        let result = run(rt, continuation);
        let mut result = match result {
            Ok(r) => r,
            Err(e) => {
                *cell_fun(t) = continuation;
                return Err(e);
            }
        };
        let kind = tag(continuation);
        if kind & FORWARD == 0 && kind & BIND != 0 {
            // A bind: `t`'s value is that of the task `f` gave, which may still wait.
            let inner = result;
            if !advance(rt, inner)? {
                let forward = alloc_ctor(FORWARD | SYNC, 2, 0);
                ctor_set(forward, 0, inner);
                ctor_set(forward, 1, bx(0));
                *cell_fun(t) = forward;
                dec(continuation);
                wait_on(rt, inner, t);
                return Ok(false);
            }
            result = *cell_val(inner);
            inc(result);
            dec(inner);
        }
        let result = stored(rt, t, result)?;
        if is_persistent(t) { mark_persistent(result); }
        *cell_val(t) = result;
        dec(continuation);
        run_dependents(rt, t)?;
        Ok(true)
    }
}

/// Run `continuation` (borrowed), whose source has its value: its function's result, or the source's value to forward.
fn run<H: Host>(rt: &mut Rt<H>, continuation: O) -> R<O> {
    unsafe {
        let value = *cell_val(ctor_get(continuation, 0));
        let kind = tag(continuation);
        inc(value);
        if kind & FORWARD != 0 {
            return Ok(value);
        }
        let f = ctor_get(continuation, 1);
        inc(f);
        with_task(rt, kind & SYNC == 0, |rt| if kind & IO != 0 { rt.apply(f, &[value, bx(0)]) } else { rt.apply(f, &[value]) })
    }
}

/// Make pending task `d` a dependent of pending task `source`.
fn wait_on<H: Host>(rt: &mut Rt<H>, source: O, d: O) {
    inc(d);
    rt.tasks.dependents.entry(source as usize).or_default().push(d as usize);
}

/// Run the `sync` dependents of task `t`, which has its value, and of the tasks of promises dropped unresolved; queue the
/// others ([`Tasks::ready`]).
fn run_dependents<H: Host>(rt: &mut Rt<H>, t: O) -> R<()> {
    let mut ready = rt.tasks.dependents.remove(&(t as usize)).unwrap_or_default();
    for p in take_dropped_promises() {
        // An address with dependents is a live task, which they hold; it may be a newer task at a dropped one's address.
        if rt.tasks.dependents.contains_key(&p) && unsafe { !(*cell_val(p as O)).is_null() } {
            ready.extend(rt.tasks.dependents.remove(&p).unwrap_or_default());
        }
    }
    let mut result = Ok(());
    for d in ready {
        let sync = unsafe { tag(*cell_fun(d as O)) } & SYNC != 0;
        if !sync {
            rt.tasks.ready.push_back(d);
            continue;
        }
        if result.is_ok() { result = advance(rt, d as O).map(|_| ()); }
        dec(d as O);
    }
    result
}

/// Run the dedicated tasks that are ready: whether there were any. A pure `Task.map` or `Task.bind` nothing references
/// any more is dropped unrun, as stock deletes it; an `IO` one runs, as stock keeps it alive.
pub fn run_ready<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    let mut any = false;
    while let Some(d) = rt.tasks.ready.pop_front() {
        let d = d as O;
        let dropped = unsafe { (*d).rc == 1 && !is_scalar(*cell_fun(d)) && tag(*cell_fun(d)) & IO == 0 };
        let r = if dropped { Ok(true) } else { advance(rt, d) };
        dec(d);
        r?;
        any = true;
    }
    Ok(any)
}

/// The value of task `t`. While it waits on an unresolved promise, the event loop runs, whose callbacks resolve the
/// promises of timers, sockets and the like; no other task runs, so a promise nothing on the loop resolves never is.
fn task_force<H: Host>(rt: &mut Rt<H>, t: O) -> R<O> {
    loop {
        if advance(rt, t)? { return Ok(unsafe { *cell_val(t) }); }
        if run_ready(rt)? { continue; }
        if !super::uv::run_once(rt)? { return crate::interp::trap("waiting on an unresolved promise"); }
    }
}

fn task_value<H: Host>(rt: &mut Rt<H>, t: O) -> R<O> {
    let result = task_force(rt, t).map(|v| { inc(v); v });
    dec(t);
    result
}

fn pending(t: Ref) -> bool { unsafe { (*cell_val(t.raw())).is_null() } }

/// A task waiting on `source` to run `f` (both consumed) as continuation kind `kind`.
fn continuation<H: Host>(rt: &mut Rt<H>, source: Obj, f: Obj, kind: u8) -> R<Obj> {
    unsafe {
        let s = source.borrow().raw();
        let action = alloc_ctor(kind, 2, 0);
        ctor_set(action, 0, source.into_raw());
        ctor_set(action, 1, f.into_raw());
        let t = cell(rt, TASK, std::ptr::null_mut(), action);
        wait_on(rt, s, t);
        o(t)
    }
}

crate::prim! {
    /// `Task.map (f) (t) (prio) (sync)`.
    pub(crate) fn task_map(rt, _a: Erased, _b: Erased, f: Obj, t: Obj, _prio: Obj, sync: u8) -> Obj {
        if pending(t.borrow()) { return continuation(rt, t, f, if sync != 0 { SYNC } else { 0 }); }
        let v = task_value(rt, t.into_raw())?;
        let r = if sync != 0 { rt.apply(f.into_raw(), &[v]) }
            else { with_task(rt, true, |rt| rt.apply(f.into_raw(), &[v])) }?;
        o(cell(rt, TASK, r, bx(0)))
    }
}
crate::prim! {
    /// `Task.bind (t) (f) (prio) (sync)`.
    pub(crate) fn task_bind(rt, _a: Erased, _b: Erased, t: Obj, f: Obj, _prio: Obj, sync: u8) -> Obj {
        if pending(t.borrow()) { return continuation(rt, t, f, BIND | if sync != 0 { SYNC } else { 0 }); }
        let v = task_value(rt, t.into_raw())?;
        let r = if sync != 0 { rt.apply(f.into_raw(), &[v]) }
            else { with_task(rt, true, |rt| rt.apply(f.into_raw(), &[v])) }?;
        o(r)
    }
}
crate::prim! {
    /// `Task.spawn (fn) (prio)`: the task of `fn ()`, run now.
    pub(crate) fn task_spawn(rt, _t: Erased, f: Obj, _prio: Obj) -> Obj {
        let r = with_task(rt, true, |rt| rt.apply(f.into_raw(), &[bx(0)]))?;
        o(cell(rt, TASK, r, bx(0)))
    }
}
crate::prim! {
    /// `BaseIO.asTask (act) (prio) (world)`: the task of `act`'s result (a `BaseIO` action returns its value).
    pub(crate) fn io_as_task(rt, _t: Erased, act: Obj, _prio: Obj, _w: Erased) -> Obj {
        let r = with_task(rt, true, |rt| rt.apply(act.into_raw(), &[bx(0)]))?;
        o(cell(rt, TASK, r, bx(0)))
    }
}
crate::prim! {
    /// `BaseIO.mapTask (f) (t) (prio) (sync) (world)`.
    pub(crate) fn io_map_task(rt, _a: Erased, _b: Erased, f: Obj, t: Obj, _prio: Obj, sync: u8, _w: Erased) -> Obj {
        if pending(t.borrow()) { return continuation(rt, t, f, IO | if sync != 0 { SYNC } else { 0 }); }
        let v = task_value(rt, t.into_raw())?;
        let r = with_task(rt, sync == 0, |rt| rt.apply(f.into_raw(), &[v, bx(0)]))?;
        o(cell(rt, TASK, r, bx(0)))
    }
}
crate::prim! {
    /// `BaseIO.bindTask (t) (f) (prio) (sync) (world)`: `f` returns the task.
    pub(crate) fn io_bind_task(rt, _a: Erased, _b: Erased, t: Obj, f: Obj, _prio: Obj, sync: u8, _w: Erased) -> Obj {
        if pending(t.borrow()) { return continuation(rt, t, f, BIND | IO | if sync != 0 { SYNC } else { 0 }); }
        let v = task_value(rt, t.into_raw())?;
        let r = with_task(rt, sync == 0, |rt| rt.apply(f.into_raw(), &[v, bx(0)]))?;
        o(r)
    }
}
crate::prim! {
    pub(crate) fn io_wait(rt, _t: Erased, t: Obj, _w: Erased) -> Obj {
        task_value(rt, t.into_raw()).and_then(o)
    }
}
crate::prim! {
    /// `IO.waitAny (tasks : @& List (Task α)) (h)`: the value of the first task of `tasks` to finish, the event loop
    /// running while none can.
    pub(crate) fn io_wait_any(rt, _t: Erased, tasks: Ref, _h: Erased, _w: Erased) -> Obj {
        loop {
            let mut l = tasks;
            while !l.is_scalar() {
                let t = l.field(0).raw();
                if advance(rt, t)? {
                    let v = unsafe { *cell_val(t) };
                    inc(v);
                    return o(v);
                }
                l = l.field(1);
            }
            if run_ready(rt)? {
                continue;
            }
            if !super::uv::run_once(rt)? {
                return crate::interp::trap("waiting on tasks that all wait on unresolved promises");
            }
        }
    }
}
crate::prim! {
    pub(crate) fn io_task_state(rt, _t: Erased, t: Ref, _w: Erased) -> u8 {
        Ok(if pending(t) { 0 } else { 2 })
    }
}
crate::prim! {
    pub(crate) fn io_cancel(rt, _t: Erased, _task: Ref, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    pub(crate) fn io_check_canceled(rt, _w: Erased) -> bool {
        Ok(false)
    }
}
/// A new promise. A promise owns its pending result task. Dropping the promise resolves an unfulfilled result to
/// `none`.
pub fn new_promise<H: Host>(rt: &mut Rt<H>) -> O {
    let task = cell(rt, TASK, std::ptr::null_mut(), bx(0));
    cell(rt, PROMISE, task, bx(0))
}
/// Whether promise `p` is resolved.
pub fn promise_resolved(p: O) -> bool {
    unsafe { !(*cell_val(*cell_val(p))).is_null() }
}
/// Resolve promise `p` with `v` (consumed), unless it is resolved already, and run the tasks waiting on it.
pub fn resolve<H: Host>(rt: &mut Rt<H>, p: O, v: O) -> R<()> {
    unsafe {
        let task = *cell_val(p);
        if !(*cell_val(task)).is_null() {
            dec(v);
            return Ok(());
        }
        let r = alloc_ctor(1, 1, 0);
        ctor_set(r, 0, v);
        *cell_val(task) = stored(rt, task, r)?;
        run_dependents(rt, task)
    }
}
crate::prim! {
    pub(crate) fn promise_new(rt, _t: Erased, _h: Erased, _w: Erased) -> Obj {
        o(new_promise(rt))
    }
}
crate::prim! {
    /// `IO.Promise.resolve (v) (p : @&) (world)`: the first resolution wins.
    pub(crate) fn promise_resolve(rt, _t: Erased, v: Obj, p: Ref, _w: Erased) -> Obj {
        resolve(rt, p.raw(), v.into_raw())?;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `IO.Promise.result? (p : @&)`.
    pub(crate) fn promise_result_opt(rt, _t: Erased, p: Ref) -> Obj {
        let task = unsafe { *cell_val(p.raw()) };
        inc(task);
        o(task)
    }
}

crate::prim! {
    /// `IO.Option.getOrBlock! [Nonempty α] (promise? : Option α)`.
    pub(crate) fn option_get_or_block(rt, _t: Erased, _h: Erased, option: Obj) -> Obj {
        let option = option.borrow();
        if option.is_scalar() { return crate::interp::trap("waiting on a dropped promise"); }
        Ok(option.field(0).to_owned())
    }
}

// Mutexes (plain, recursive and shared) and condition variables: one task runs at a time, to its end or to a wait on an
// unresolved promise, so a mutex is a placeholder that is always free and a condition variable one that never wakes.
crate::prim! {
    pub(crate) fn mutex_new(rt, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Std.BaseMutex.lock` and `unlock`.
    pub(crate) fn mutex_lock(rt, _m: Ref, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    pub(crate) fn mutex_try_lock(rt, _m: Ref, _w: Erased) -> bool {
        Ok(true)
    }
}
crate::prim! {
    /// `Std.Condvar.wait (c m : @&)`: a notification only another running task could send, and none runs.
    pub(crate) fn condvar_wait(rt, _c: Ref, _m: Ref, _w: Erased) -> Obj {
        crate::interp::trap("waiting on a condition variable that no running task can notify")
    }
}
crate::prim! {
    /// `IO.getRandomBytes (n)`: deterministic bytes (they seed `IO.stdGenRef`), so that runs repeat.
    pub(crate) fn random_bytes(rt, n: usize, _w: Erased) -> Obj {
        let bytes: Vec<u8> = (0..n).map(|i| (i as u8).wrapping_mul(151).wrapping_add(17)).collect();
        o(io_ok(super::string::mk_byte_array(&bytes)))
    }
}
/// `f (u : Unit) : Nat`, a constant.
macro_rules! konst {
    ($(#[$m:meta])* $name:ident, $n:expr) => {
        crate::prim! {
            $(#[$m])*
            pub(crate) fn $name(rt, _u: Obj) -> Obj {
                o(mk_nat_u64($n))
            }
        }
    };
}
konst!(
    /// Lean 4.35.0's version.
    version_major, 4
);
konst!(version_minor, 35);
konst!(
    /// The patch version, and the defaults of a Lean built without memory or heartbeat limits.
    zero_nat, 0
);
konst!(closure_max_args, 16);
konst!(max_ctor_fields, 256);
konst!(max_ctor_scalars_size, 1024);
konst!(max_ctor_tag, 243);
konst!(
    /// `USize`'s and the platform's number of bits.
    word_bits, 64
);
crate::prim! {
    /// The default of a verbose Lean.
    pub(crate) fn true_(rt, _u: Obj) -> bool {
        Ok(true)
    }
}
// `IO`.
crate::prim! {
    pub(crate) fn heartbeats(rt, _w: Erased) -> Obj {
        o(mk_nat_u64(crate::obj::heartbeats()))
    }
}
crate::prim! {
    pub(crate) fn set_heartbeats(rt, n: Obj, _w: Erased) -> Obj {
        let n = n.borrow();
        crate::obj::set_heartbeats(if n.is_scalar() { n.unbox() as u64 } else { u64::MAX });
        Ok(Obj::scalar(0))
    }
}
/// The clock shared with interpreted IO.monoNanosNow.
pub fn nanos() -> u64 {
    use std::sync::OnceLock;
    static START: OnceLock<std::time::Instant> = OnceLock::new();
    START.get_or_init(std::time::Instant::now).elapsed().as_nanos() as u64
}
crate::prim! {
    pub(crate) fn mono_nanos(rt, _w: Erased) -> Obj {
        o(mk_nat_u64(nanos()))
    }
}
crate::prim! {
    pub(crate) fn mono_ms(rt, _w: Erased) -> Obj {
        o(mk_nat_u64(nanos() / 1_000_000))
    }
}
crate::prim! {
    pub(crate) fn get_tid(rt, _w: Erased) -> u64 {
        Ok(0)
    }
}
crate::prim! {
    /// `panicCore [@& Inhabited α] (msg)`: `msg` on the standard error stream, the default value; with
    /// `setExitOnPanic`, `msg` on the process's standard error and the process ends.
    pub(crate) fn panic_fn(rt, _t: Erased, default: Ref, msg: Obj) -> Obj {
        if rt.io.exit_on_panic {
            eprintln!("{}", msg.borrow().str());
            std::process::exit(1);
        }
        super::io::eprintln(rt, msg.borrow().str())?;
        Ok(default.to_owned())
    }
}
crate::prim! {
    /// `dbgTrace (msg) (f)`: `msg` on the standard error stream, then `f ()`.
    pub(crate) fn dbg_trace(rt, _t: Erased, msg: Obj, f: Obj) -> Obj {
        super::io::eprintln(rt, msg.borrow().str())?;
        o(rt.apply(f.into_raw(), &[bx(0)])?)
    }
}
crate::prim! {
    /// `dbgTraceIfShared (s : @&) (a)`: `a`, after a message when it is shared.
    pub(crate) fn dbg_trace_if_shared(rt, _t: Erased, s: Ref, a: Obj) -> Obj {
        if !a.borrow().is_scalar() && !unsafe { is_exclusive(a.borrow().raw()) } {
            super::io::eprintln(rt, &format!("shared RC {}", s.str()))?;
        }
        Ok(a)
    }
}
crate::prim! {
    pub(crate) fn dbg_stack_trace(rt, _t: Erased, f: Obj) -> Obj {
        o(rt.apply(f.into_raw(), &[bx(0)])?)
    }
}
crate::prim! {
    /// `dbgSleep (ms) (f)`: `IO.sleep`'s implementation, which polling loops such as bv_decide's wait on a solver measure time by.
    pub(crate) fn dbg_sleep(rt, _t: Erased, ms: u32, f: Obj) -> Obj {
        std::thread::sleep(std::time::Duration::from_millis(ms as u64));
        o(rt.apply(f.into_raw(), &[bx(0)])?)
    }
}
crate::prim! {
    pub(crate) fn ptr_addr(rt, _t: Erased, a: Ref) -> usize {
        Ok(a.raw() as usize)
    }
}
crate::prim! {
    pub(crate) fn share_common_quick(rt, _t: Erased, a: Ref) -> Obj {
        Ok(a.to_owned())
    }
}
crate::prim! {
    /// `ShareCommon.State.shareCommon (factory : @&) (s) (a)`: `(a, s)`.
    pub(crate) fn share_common_state(rt, _t: Erased, _factory: Ref, s: Obj, a: Obj) -> Obj {
        unsafe {
            let r = alloc_ctor(0, 2, 0);
            ctor_set(r, 0, a.into_raw());
            ctor_set(r, 1, s.into_raw());
            o(r)
        }
    }
}
crate::prim! {
    pub(crate) fn share_common_eq(rt, a: Ref, b: Ref) -> bool {
        Ok(a.same(b))
    }
}
crate::prim! {
    pub(crate) fn share_common_hash(rt, a: Ref) -> u64 {
        Ok(a.raw() as u64)
    }
}
crate::prim! {
    /// `Void.mk (x : Empty)`, which no value reaches.
    pub(crate) fn void_mk(rt, _t: Erased, _x: Obj) -> u64 {
        Ok(bx(0) as u64)
    }
}
crate::prim! {
    pub(crate) fn name_eq(rt, a: Ref, b: Ref) -> bool {
        Ok(unsafe { crate::name::name_eq(a.raw(), b.raw()) })
    }
}
crate::prim! {
    pub(crate) fn initializing(rt, _w: Erased) -> bool {
        Ok(rt.initializing > 0)
    }
}
crate::prim! {
    /// `false` (`isStage0`, `version.getIsRelease`, the platform tests).
    pub(crate) fn konst_false(rt, _u: Obj) -> bool {
        Ok(false)
    }
}
crate::prim! {
    pub(crate) fn githash(rt, _u: Obj) -> Obj {
        o(mk_string("eb6cafb7290e8bd5f2937522d8d804f58f02bafc"))
    }
}
crate::prim! {
    pub(crate) fn empty_string(rt, _u: Obj) -> Obj {
        o(mk_string(""))
    }
}
crate::prim! {
    pub(crate) fn max_small_nat(rt, _u: Obj) -> Obj {
        o(bx(super::num::MAX_SMALL_NAT as usize))
    }
}
crate::prim! {
    /// `Lean.profileit (category : @&) (opts : @&) (fn : Unit → α) (decl)`: run `fn`.
    pub(crate) fn profileit(rt, _t: Erased, category: Ref, _opts: Ref, f: Obj, _decl: Obj) -> Obj {
        let start = rt.categories.as_ref().map(|p| {
            let name = category.str().to_owned();
            (name, (p.clock)(), rt.meter.as_ref().map_or([0; 2], |m| m.totals()))
        });
        let result = rt.apply(f.into_raw(), &[bx(0)]);
        if let Some((name, start, before)) = start {
            let after = rt.meter.as_ref().map_or([0; 2], |m| m.totals());
            let profile = rt.categories.as_mut().expect("category profile");
            let elapsed = (profile.clock)() - start;
            let total = profile.totals.entry(name).or_default();
            total[0] += 1;
            total[1] += elapsed;
            for i in 0..2 { total[i + 2] += after[i] - before[i]; }
        }
        o(result?)
    }
}
crate::prim! {
    /// `sorryAx`, which no run reaches.
    pub(crate) fn sorry(rt, _t: Erased, _synthetic: u8) -> Obj {
        crate::interp::trap("executed 'sorry'")
    }
}
crate::prim! {
    /// `isExclusiveUnsafe (a : @& α)`: whether `a` is an object with a single reference.
    pub(crate) fn is_exclusive_obj(rt, _t: Erased, a: Ref) -> bool {
        Ok(!a.is_scalar() && unsafe { is_exclusive(a.raw()) })
    }
}
crate::prim! {
    /// `isScalarObj (a : α)`: whether `a` is a boxed scalar.
    pub(crate) fn is_scalar_obj(rt, _t: Erased, a: Obj) -> bool {
        Ok(a.borrow().is_scalar())
    }
}

// `Runtime`: marks that tell Lean's runtime how a value is shared; one thread runs here.
crate::prim! {
    /// `Runtime.markMultiThreaded (a)`: `a`.
    pub(crate) fn mark_multi_threaded(rt, _t: Erased, a: Obj, _w: Erased) -> Obj {
        Ok(a)
    }
}
crate::prim! {
    /// `Runtime.markPersistent (a)`: `a`, never released.
    pub(crate) fn runtime_mark_persistent(rt, _t: Erased, a: Obj, _w: Erased) -> Obj {
        crate::obj::mark_persistent(a.borrow().raw());
        Ok(a)
    }
}
crate::prim! {
    /// `Runtime.forget (a)`: `a` is never released.
    pub(crate) fn forget(rt, _t: Erased, a: Obj, _w: Erased) -> Obj {
        std::mem::forget(a);
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Runtime.hold (a : @&)`: keeps `a` alive until here.
    pub(crate) fn hold(rt, _t: Erased, _a: Ref, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}

// `Lean.Shell` and `System.Platform`: stock's build (Lean 4.35.0, release, x86-64 Linux, multi-threaded).
crate::prim! {
    pub(crate) fn konst_true(rt, _u: Obj) -> bool {
        Ok(true)
    }
}
crate::prim! {
    /// `Lean.Internal.enableDebug (tag : @&)`: the C++ code's debug tags, which a release build ignores.
    pub(crate) fn enable_debug(rt, _tag: Ref, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.Internal.setExitOnPanic (exit)`.
    pub(crate) fn set_exit_on_panic(rt, exit: u8, _w: Erased) -> Obj {
        rt.io.exit_on_panic = exit != 0;
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.Internal.setMaxHeartbeat`, `setMaxMemory` and `setThreadStackSize`: limits of stock's C++ kernel,
    /// allocator and threads, none of which runs here.
    pub(crate) fn set_runtime_limit(rt, _n: usize, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.Internal.getBelieverTrustLevel`.
    pub(crate) fn believer_trust_level(rt, _u: Obj) -> u32 {
        Ok(1024)
    }
}
crate::prim! {
    /// `Lean.Internal.getOptionOverrides`: the options given on the command line, none.
    pub(crate) fn option_overrides(rt, _u: Obj) -> Obj {
        let empty = rt.find_str("Lean.Options.empty").ok_or_else(|| crate::interp::Trap("Lean.Options.empty is not loaded".into()))?;
        o(rt.call(empty, &[])? as O)
    }
}
crate::prim! {
    /// `System.Platform.Internal.getHardwareConcurrency`: the processors online.
    pub(crate) fn hardware_concurrency(rt, _u: Obj) -> u32 {
        Ok(unsafe { libc::sysconf(libc::_SC_NPROCESSORS_ONLN) }.max(1) as u32)
    }
}
crate::prim! {
    /// `Lean.libUVVersionFn`.
    pub(crate) fn libuv_version(rt, _u: Obj) -> Obj {
        o(mk_nat_u64(unsafe { super::uv::ffi::uv_version() } as u64))
    }
}
crate::prim! {
    /// `Lean.Shell.decodeLossyUTF8 (b : @&)`.
    pub(crate) fn decode_lossy_utf8(rt, b: Ref) -> Obj {
        o(super::string::mk_string_from_bytes(unsafe { super::string::byte_array(b.raw()) }))
    }
}
crate::prim! {
    /// `Lean.displayCumulativeProfilingTimes`: the times stock's C++ code accumulates, none here.
    pub(crate) fn display_cumulative_profiling_times(rt, _w: Erased) -> Obj {
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `Lean.runModInitCore (sym : @&)`: whether the executable has module initializer `sym`, which runs; none here,
    /// so the initializers are interpreted.
    pub(crate) fn run_mod_init_core(rt, _sym: Ref, _w: Erased) -> Obj {
        o(io_ok(bx(0)))
    }
}
/// `f (u : Unit) : String`, a constant of stock's build.
macro_rules! konst_str {
    ($(#[$m:meta])* $name:ident, $s:expr) => {
        crate::prim! {
            $(#[$m])*
            pub(crate) fn $name(rt, _u: Obj) -> Obj {
                o(mk_string($s))
            }
        }
    };
}
konst_str!(
    /// `System.Platform.getTarget`.
    platform_target, "x86_64-unknown-linux-gnu"
);
konst_str!(
    /// `Lean.Internal.getBuildType`.
    build_type, "Release"
);
konst_str!(
    /// `Lean.Compiler.FFI.getLeancExtraFlags`.
    leanc_extra_flags, " -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden"
);
konst_str!(
    /// `Lean.Compiler.FFI.getLeancInternalFlags`.
    leanc_internal_flags, "--sysroot ROOT -nostdinc -isystem ROOT/include/clang"
);
konst_str!(
    /// `Lean.Compiler.FFI.getBuiltinInternalLinkerFlags`.
    internal_linker_flags, "--sysroot ROOT -L ROOT/lib -L ROOT/lib/glibc -lc -lc_nonshared -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared -Wl,--as-needed -Wl,-Bstatic -lgmp -lunwind -luv -lssl -lcrypto -Wl,-Bdynamic -Wl,--no-as-needed -fuse-ld=lld"
);
crate::prim! {
    /// `Lean.Compiler.FFI.getBuiltinLinkerFlags (linkStatic)`.
    pub(crate) fn linker_flags(rt, link_static: u8) -> Obj {
        o(mk_string(if link_static != 0 {
            "  -Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd -Wl,--start-group -lInit -lleanrt -Wl,--end-group -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -lLake -lLeanExport -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread"
        } else {
            "  -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -Wl,--as-needed -lLake_shared -Wl,--no-as-needed -Wl,-Bsymbolic -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt -Wl,--no-as-needed -Wl,--gc-sections -lm -ldl -pthread"
        }))
    }
}
konst!(
    /// `Lean.openSSLVersionFn`: OpenSSL 3.6.0's `OPENSSL_VERSION_NUMBER`.
    openssl_version, 0x3060_0000
);

// `Lean.Dynlib`: shared libraries, loaded with `RTLD_GLOBAL` as stock loads them.
pub const K_DYNLIB: usize = 206;
pub const K_DYNLIB_SYMBOL: usize = 207;
unsafe fn close_dynlib(h: usize) {
    unsafe { libc::dlclose(h as *mut libc::c_void) };
}
unsafe fn forget_symbol(_: usize) {}
crate::prim! {
    /// `Dynlib.load (path : @&)`.
    pub(crate) fn dynlib_load(rt, path: Ref, _w: Erased) -> Obj {
        let p = std::ffi::CString::new(unsafe { str_bytes(path.raw()) }).unwrap_or_default();
        let h = unsafe { libc::dlopen(p.as_ptr(), libc::RTLD_LAZY | libc::RTLD_GLOBAL) };
        if h.is_null() {
            let e = unsafe { std::ffi::CStr::from_ptr(libc::dlerror()) }.to_string_lossy().into_owned();
            return o(io_error_msg(&format!("error loading library, {e}")));
        }
        o(io_ok(unsafe { alloc_external_owned(K_DYNLIB, h as usize, close_dynlib) }))
    }
}
crate::prim! {
    /// `Dynlib.get? (dynlib name : @&)`: the symbol, if the library has it.
    pub(crate) fn dynlib_get(rt, lib: Ref, name: Ref) -> Obj {
        let n = std::ffi::CString::new(unsafe { str_bytes(name.raw()) }).unwrap_or_default();
        unsafe {
            libc::dlerror();
            let sym = libc::dlsym(external_data(lib.raw()) as *mut libc::c_void, n.as_ptr());
            if !libc::dlerror().is_null() {
                return o(bx(0));
            }
            let s = alloc_ctor(1, 1, 0);
            ctor_set(s, 0, alloc_external_owned(K_DYNLIB_SYMBOL, sym as usize, forget_symbol));
            o(s)
        }
    }
}
crate::prim! {
    /// `Dynlib.Symbol.runAsInit (sym : @&)`: a module initializer compiled against stock's C runtime, whose objects
    /// are not this runtime's.
    pub(crate) fn dynlib_run_as_init(rt, _lib: Ref, _sym: Ref, _w: Erased) -> Obj {
        crate::interp::trap("running a native module initializer of a shared library: it is compiled against stock Lean's C runtime")
    }
}
