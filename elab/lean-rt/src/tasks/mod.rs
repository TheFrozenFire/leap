//! Lean's task manager (`runtime/object.cpp`'s `task_manager`): tasks, promises, their dependents, waits,
//! cancellation, and the blocking primitives (sleep, mutexes, condition variables, blocking system calls).
//!
//! Every task runs on one OS thread: the object model's reference counts are not atomic, so objects cannot be shared
//! between threads. A dedicated task runs on a fiber of its own, a stack and a saved context, so that it can block
//! without stalling the others: a wait on a task without its value, a contended mutex, a condition variable, a sleep
//! or a blocking system call suspends the running fiber and runs another that can run, and when none can, runs the
//! event loop ([`crate::prims::uv`]), whose callbacks (timers, sockets, finished system calls) make fibers runnable
//! again. A task starts when it is created, before its creator continues, so a program whose tasks never block runs
//! in the order a sequential reading gives. Priorities order nothing: the tasks ready to run start in the order they
//! became ready. A multi-threaded task manager can replace this one behind the same interface once objects are safe
//! to share between threads.
//!
//! A task is a `TASK` cell: its value, or null while it has none; then its continuation (a constructor of its source
//! task and the function to apply to the source's value, see [`BIND`]), or `Unit` for a task a promise resolves or a
//! fiber computes. A pending task waiting on another is one of its dependents ([`Tasks::dependents`]); resolving a task
//! runs its `sync` dependents at once and queues the others, as stock's `resolve` does.
pub mod fiber;
mod sync;
mod blocking;

pub use blocking::blocking;

use crate::interp::{Host, R, Rt, Trap, trap};
use crate::obj::*;
use crate::prims::sys::{cell, stored};
use crate::typed::Erased;
use std::collections::VecDeque;
use std::ffi::c_void;

/// A new value, owned by the caller.
fn o(x: O) -> R<Obj> {
    Ok(unsafe { Obj::from_raw(x) })
}

/// The host's own state of a task (see [`Host::switch_task`]).
#[derive(Default)]
pub struct HostState(pub Option<Box<dyn std::any::Any>>);

/// The runtime state a fiber runs with, kept here while it is suspended: the interpreter's frames and stack, the
/// heartbeat count, the standard streams (thread-local in stock) and the host's state.
struct Context {
    stack: crate::interp::Stack,
    frames: Vec<u32>,
    beats: u64,
    streams: [Option<Obj>; 3],
    host: HostState,
}

impl Context {
    fn new(stack: crate::interp::Stack) -> Context {
        Context { stack, frames: Vec::new(), beats: 0, streams: [None, None, None], host: HostState::default() }
    }
}

struct Fiber {
    /// Its machine stack; the first fiber is the thread itself.
    stack: Option<fiber::Stack>,
    sp: fiber::Sp,
    ctx: Context,
    /// Whether it waits to be woken.
    blocked: bool,
    /// Whether it is in [`Scheduler::runnable`].
    queued: bool,
    /// What it runs first, taking the runtime.
    start: Option<Box<dyn FnOnce(*mut c_void)>>,
    /// The task whose value it computes (owned), or null.
    task: O,
}

/// The fibers: the thread's own, then one per dedicated task that has not finished.
#[derive(Default)]
struct Scheduler {
    fibers: Vec<Option<Fiber>>,
    current: usize,
    /// The fibers that can run, in the order they became runnable, each once.
    runnable: VecDeque<usize>,
    /// Stacks of finished fibers, for new ones.
    pool: Vec<(fiber::Stack, crate::interp::Stack)>,
    /// A finished fiber, whose stacks go to the pool once another runs.
    finished: Option<usize>,
    /// A panic of a fiber, raised again in the fiber that runs next.
    panic: Option<Box<dyn std::any::Any + Send>>,
}

/// The task manager's state.
#[derive(Default)]
pub struct Tasks {
    /// The tasks (owned) waiting on each pending task, by its address.
    dependents: rustc_hash::FxHashMap<usize, Vec<usize>>,
    /// The dedicated (not `sync`) tasks (owned) whose source has its value, in the order they became ready.
    ready: VecDeque<usize>,
    /// The fibers waiting on each pending task, by its address.
    waiters: rustc_hash::FxHashMap<usize, Vec<usize>>,
    /// The failures of tasks whose fibers failed, by address (each task owned).
    failed: rustc_hash::FxHashMap<usize, (O, Trap)>,
    /// The tasks `IO.cancel` cancelled (owned), by address.
    canceled: rustc_hash::FxHashMap<usize, O>,
    sched: Scheduler,
    pub(crate) sync: sync::Waits,
    pub(crate) blocking: blocking::Completions,
}

impl Tasks {
    /// End a declaration: the dedicated tasks no wait ran and the fibers still blocked cannot run outside its
    /// elaboration, so they are dropped.
    pub fn end_declaration(&mut self) {
        for d in self.ready.drain(..) {
            dec(d as O);
        }
        let s = &mut self.sched;
        for (i, f) in s.fibers.iter_mut().enumerate() {
            if i != s.current && i != 0 && f.is_some() {
                // Its frames hold references that are never released: the fiber never runs again.
                let f = f.take().unwrap();
                std::mem::forget(f.ctx.streams);
                if let Some(stack) = f.stack {
                    stack.release();
                    let mut interp = f.ctx.stack;
                    interp.release();
                    s.pool.push((stack, interp));
                }
            }
        }
        s.runnable.clear();
        self.waiters.clear();
        self.sync.clear();
        for (_, (t, _)) in self.failed.drain() {
            dec(t);
        }
        for (_, t) in self.canceled.drain() {
            dec(t);
        }
    }

    /// Whether the running fiber is the only one and no task waits to start: then a blocking call stalls nothing.
    pub(crate) fn alone(&self) -> bool {
        self.ready.is_empty() && self.sched.fibers.iter().enumerate().all(|(i, f)| i == self.sched.current || f.is_none())
    }
}

// Fibers.

impl Scheduler {
    /// Queue fiber `f` to run, at the back or (`front`) the front, unless it is queued already.
    fn queue(&mut self, f: usize, front: bool) {
        let fb = self.fibers[f].as_mut().unwrap();
        if fb.queued {
            return;
        }
        fb.queued = true;
        if front { self.runnable.push_front(f) } else { self.runnable.push_back(f) }
    }
    /// The next fiber to run other than the running one.
    fn next(&mut self) -> Option<usize> {
        while let Some(f) = self.runnable.pop_front() {
            if let Some(fb) = self.fibers[f].as_mut() {
                fb.queued = false;
                if f != self.current {
                    return Some(f);
                }
            }
        }
        None
    }
}

/// The running fiber's index, making the thread's own fiber the first when none has run yet.
fn current<H: Host>(rt: &mut Rt<H>) -> usize {
    let s = &mut rt.tasks.sched;
    if s.fibers.is_empty() {
        s.fibers.push(Some(Fiber { stack: None, sp: std::ptr::null_mut(), ctx: Context::new(crate::interp::Stack::none()), blocked: false, queued: false, start: None, task: std::ptr::null_mut() }));
    }
    s.current
}

/// Exchange the runtime's state with context `ctx`.
fn swap_context<H: Host>(rt: &mut Rt<H>, ctx: &mut Context, stack_top: Option<usize>) {
    std::mem::swap(&mut rt.stack, &mut ctx.stack);
    std::mem::swap(&mut rt.frames, &mut ctx.frames);
    let beats = crate::obj::heartbeats();
    crate::obj::set_heartbeats(ctx.beats);
    ctx.beats = beats;
    let streams = rt.io.take_streams();
    rt.io.set_streams(std::mem::replace(&mut ctx.streams, streams));
    H::switch_task(rt, &mut ctx.host, stack_top);
}

/// Suspend the running fiber and run fiber `next`; return when the running fiber runs again.
fn switch_to<H: Host>(rt: &mut Rt<H>, next: usize) {
    let cur = rt.tasks.sched.current;
    debug_assert_ne!(cur, next);
    // The running fiber's state goes to its context, then the next one's comes out of its own.
    let mut ctx = std::mem::replace(&mut rt.tasks.sched.fibers[cur].as_mut().unwrap().ctx, Context::new(crate::interp::Stack::none()));
    let next_top = rt.tasks.sched.fibers[next].as_ref().unwrap().stack.as_ref().map(|s| s.top());
    let mut next_ctx = std::mem::replace(&mut rt.tasks.sched.fibers[next].as_mut().unwrap().ctx, Context::new(crate::interp::Stack::none()));
    // `ctx` holds an empty state; exchanging it takes the running fiber's out of the runtime, and exchanging the next
    // fiber's puts it in.
    swap_context(rt, &mut ctx, None);
    std::mem::swap(&mut ctx, &mut next_ctx);
    swap_context(rt, &mut ctx, next_top);
    // `next_ctx` is the running fiber's state now; `ctx` is the empty one the next fiber's took the place of.
    rt.tasks.sched.fibers[cur].as_mut().unwrap().ctx = next_ctx;
    drop(ctx);
    rt.tasks.sched.current = next;
    let save: *mut fiber::Sp = &mut rt.tasks.sched.fibers[cur].as_mut().unwrap().sp;
    let to = rt.tasks.sched.fibers[next].as_ref().unwrap().sp;
    unsafe { fiber::switch(save, to) };
    resumed(rt);
}

/// After a fiber resumes: the stacks of a finished one go to the pool, and a panic of another is raised here.
fn resumed<H: Host>(rt: &mut Rt<H>) {
    let s = &mut rt.tasks.sched;
    if let Some(i) = s.finished.take() {
        s.runnable.retain(|&x| x != i);
        if let Some(f) = s.fibers[i].take() {
            let stack = f.stack.expect("a finished fiber's own stack");
            stack.release();
            let mut interp = f.ctx.stack;
            interp.release();
            s.pool.push((stack, interp));
        }
    }
    if let Some(p) = s.panic.take() {
        std::panic::resume_unwind(p);
    }
}

extern "C" fn fiber_entry<H: Host>(arg: usize) -> ! {
    let rt = unsafe { &mut *(arg as *mut Rt<H>) };
    resumed(rt);
    let cur = rt.tasks.sched.current;
    let start = rt.tasks.sched.fibers[cur].as_mut().unwrap().start.take().expect("a fiber's start");
    if let Err(p) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| start(arg as *mut c_void))) {
        rt.tasks.sched.panic = Some(p);
    }
    // Finished: the fiber that runs next frees this one's stacks.
    let s = &mut rt.tasks.sched;
    s.finished = Some(cur);
    let next = s.next().unwrap_or_else(|| {
        // None can run: a blocked fiber runs, to find that out itself (the thread's own, which a wait always reaches).
        (0..s.fibers.len()).find(|&i| i != cur && s.fibers[i].is_some()).expect("a fiber besides a finished one")
    });
    switch_to(rt, next);
    unreachable!("a finished fiber resumed")
}

/// Start a fiber running `run` for task `t` (owned by the fiber), before the running fiber continues. A failure of
/// `run` is the task's: the waits on it fail with it.
fn spawn<H: Host>(rt: &mut Rt<H>, t: O, run: impl FnOnce(&mut Rt<H>) -> R<()> + 'static) {
    let cur = current(rt);
    let (stack, interp) = rt.tasks.sched.pool.pop().unwrap_or_else(|| (fiber::Stack::new(), crate::interp::Stack::new()));
    let sp = fiber::prepare(&stack, fiber_entry::<H>, rt as *mut Rt<H> as usize);
    let start: Box<dyn FnOnce(*mut c_void)> = Box::new(move |rt: *mut c_void| {
        let rt = unsafe { &mut *(rt as *mut Rt<H>) };
        if let Err(e) = run(rt) {
            inc(t);
            if let Some((old, _)) = rt.tasks.failed.insert(t as usize, (t, e)) {
                dec(old);
            }
            wake_waiters(rt, t);
        }
        dec(t);
    });
    let s = &mut rt.tasks.sched;
    // The fiber's task, borrowed from its start.
    let fiber = Fiber { stack: Some(stack), sp, ctx: Context::new(interp), blocked: false, queued: false, start: Some(start), task: t };
    let id = match s.fibers.iter().position(|f| f.is_none()) {
        Some(i) => {
            s.fibers[i] = Some(fiber);
            i
        }
        None => {
            s.fibers.push(Some(fiber));
            s.fibers.len() - 1
        }
    };
    s.queue(cur, true);
    switch_to(rt, id);
}

/// Give task `t` (borrowed) value `v` (consumed) and run what waits on it.
fn complete<H: Host>(rt: &mut Rt<H>, t: O, v: O) -> R<()> {
    unsafe {
        let v = stored(rt, t, v)?;
        if is_persistent(t) { mark_persistent(v); }
        *cell_val(t) = v;
    }
    run_dependents(rt, t)
}

/// Suspend the running fiber until something wakes it, running the others meanwhile and the event loop when none can
/// run. Fails when nothing can wake it: no fiber can run and the loop has nothing to wait for.
pub(crate) fn block<H: Host>(rt: &mut Rt<H>) -> R<()> {
    let cur = current(rt);
    rt.tasks.sched.fibers[cur].as_mut().unwrap().blocked = true;
    loop {
        if !rt.tasks.sched.fibers[cur].as_ref().unwrap().blocked {
            return Ok(());
        }
        if let Some(next) = rt.tasks.sched.next() {
            switch_to(rt, next);
            rt.tasks.sched.fibers[cur].as_mut().unwrap().blocked = false;
            return Ok(());
        }
        if run_ready(rt)? {
            continue;
        }
        if !crate::prims::uv::run_once(rt)? {
            rt.tasks.sched.fibers[cur].as_mut().unwrap().blocked = false;
            return trap("waiting on something no running task or event can bring about");
        }
    }
}

/// Make fiber `f` runnable if it waits.
pub(crate) fn wake<H: Host>(rt: &mut Rt<H>, f: usize) {
    let s = &mut rt.tasks.sched;
    if let Some(Some(fb)) = s.fibers.get_mut(f) {
        if fb.blocked {
            fb.blocked = false;
            s.queue(f, false);
        }
    }
}

/// The running fiber, for waits to register.
pub(crate) fn running<H: Host>(rt: &mut Rt<H>) -> usize {
    current(rt)
}

fn wake_waiters<H: Host>(rt: &mut Rt<H>, t: O) {
    if let Some(ws) = rt.tasks.waiters.remove(&(t as usize)) {
        for w in ws {
            wake(rt, w);
        }
    }
}

// Tasks.

/// A scheduled task has its own heartbeat count and, as a thread of its own in stock would, the process's standard
/// streams. Synchronous continuations keep the caller's.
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

// A continuation's constructor tag: whether `f` gives a task (a bind), takes the world (`BaseIO`), forwards the value
// of a task a bind gave (`f` unused), and runs synchronously when its source gets its value.
const BIND: u8 = 1;
const IO: u8 = 2;
const FORWARD: u8 = 4;
const SYNC: u8 = 8;

/// Run task `t` as far as it goes without a value of a task that has none yet: whether `t` has its value. A task left
/// pending is a dependent of the task it waits on. While its function runs, a task's continuation is out of its cell,
/// so that a wait on it from within sees it pending rather than running it again.
fn advance<H: Host>(rt: &mut Rt<H>, t: O) -> R<bool> {
    unsafe {
        if !(*cell_val(t)).is_null() { return Ok(true); }
        if let Some((_, e)) = rt.tasks.failed.get(&(t as usize)) { return Err(Trap(e.0.clone())); }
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

/// Wake the fibers waiting on task `t`, which has its value; run its `sync` dependents and those of the tasks of
/// promises dropped unresolved; queue the others ([`Tasks::ready`]). A cancelled task's dependents are cancelled.
fn run_dependents<H: Host>(rt: &mut Rt<H>, t: O) -> R<()> {
    wake_waiters(rt, t);
    let mut ready = rt.tasks.dependents.remove(&(t as usize)).unwrap_or_default();
    for p in take_dropped_promises() {
        // An address with dependents is a live task, which they hold; it may be a newer task at a dropped one's address.
        if rt.tasks.dependents.contains_key(&p) && unsafe { !(*cell_val(p as O)).is_null() } {
            ready.extend(rt.tasks.dependents.remove(&p).unwrap_or_default());
            wake_waiters(rt, p as O);
        }
    }
    let canceled = rt.tasks.canceled.contains_key(&(t as usize));
    let mut result = Ok(());
    for d in ready {
        if canceled {
            cancel(rt, d as O);
        }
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

/// Start the dedicated tasks that are ready, each on a fiber of its own: whether there were any. A pure `Task.map` or
/// `Task.bind` nothing references any more is dropped unrun, as stock deletes it; an `IO` one runs, as stock keeps it
/// alive.
pub fn run_ready<H: Host>(rt: &mut Rt<H>) -> R<bool> {
    let mut any = false;
    while let Some(d) = rt.tasks.ready.pop_front() {
        let d = d as O;
        any = true;
        let dropped = unsafe { (*d).rc == 1 && !is_scalar(*cell_fun(d)) && tag(*cell_fun(d)) & IO == 0 };
        if dropped || unsafe { !(*cell_val(d)).is_null() } {
            dec(d);
            continue;
        }
        // The fiber keeps `d`'s reference.
        spawn(rt, d, move |rt| advance(rt, d).map(|_| ()));
        if let Some((ft, e)) = rt.tasks.failed.remove(&(d as usize)) {
            dec(ft);
            return Err(e);
        }
    }
    Ok(any)
}

/// The value of task `t`, the running fiber waiting until it has one.
fn task_force<H: Host>(rt: &mut Rt<H>, t: O) -> R<O> {
    loop {
        if advance(rt, t)? { return Ok(unsafe { *cell_val(t) }); }
        if run_ready(rt)? { continue; }
        let me = running(rt);
        rt.tasks.waiters.entry(t as usize).or_default().push(me);
        block(rt)?;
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

/// A new task computed by `body` on a fiber of its own.
fn dedicated<H: Host>(rt: &mut Rt<H>, body: impl FnOnce(&mut Rt<H>) -> R<O> + 'static) -> R<Obj> {
    let t = cell(rt, TASK, std::ptr::null_mut(), bx(0));
    inc(t);
    spawn(rt, t, move |rt| {
        let v = with_task(rt, true, body)?;
        complete(rt, t, v)
    });
    // A failure before the task's first wait is the creator's, as running it in place would make it.
    if let Some((ft, e)) = rt.tasks.failed.remove(&(t as usize)) {
        dec(ft);
        dec(t);
        return Err(e);
    }
    o(t)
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
crate::prim! {
    /// `Task.map (f) (t) (prio) (sync)`.
    pub(crate) fn task_map(rt, _a: Erased, _b: Erased, f: Obj, t: Obj, _prio: Obj, sync: u8) -> Obj {
        if pending(t.borrow()) { return continuation(rt, t, f, if sync != 0 { SYNC } else { 0 }); }
        let v = task_value(rt, t.into_raw())?;
        if sync != 0 {
            let r = rt.apply(f.into_raw(), &[v])?;
            return o(cell(rt, TASK, r, bx(0)));
        }
        dedicated(rt, move |rt| rt.apply(f.into_raw(), &[v]))
    }
}
crate::prim! {
    /// `Task.bind (t) (f) (prio) (sync)`.
    pub(crate) fn task_bind(rt, _a: Erased, _b: Erased, t: Obj, f: Obj, _prio: Obj, sync: u8) -> Obj {
        if pending(t.borrow()) { return continuation(rt, t, f, BIND | if sync != 0 { SYNC } else { 0 }); }
        let v = task_value(rt, t.into_raw())?;
        if sync != 0 {
            return o(rt.apply(f.into_raw(), &[v])?);
        }
        dedicated(rt, move |rt| { let inner = rt.apply(f.into_raw(), &[v])?; task_value(rt, inner) })
    }
}
crate::prim! {
    /// `Task.spawn (fn) (prio)`: the task of `fn ()`.
    pub(crate) fn task_spawn(rt, _t: Erased, f: Obj, _prio: Obj) -> Obj {
        dedicated(rt, move |rt| rt.apply(f.into_raw(), &[bx(0)]))
    }
}
crate::prim! {
    /// `BaseIO.asTask (act) (prio) (world)`: the task of `act`'s result (a `BaseIO` action returns its value).
    pub(crate) fn io_as_task(rt, _t: Erased, act: Obj, _prio: Obj, _w: Erased) -> Obj {
        dedicated(rt, move |rt| rt.apply(act.into_raw(), &[bx(0)]))
    }
}
crate::prim! {
    /// `BaseIO.mapTask (f) (t) (prio) (sync) (world)`.
    pub(crate) fn io_map_task(rt, _a: Erased, _b: Erased, f: Obj, t: Obj, _prio: Obj, sync: u8, _w: Erased) -> Obj {
        if pending(t.borrow()) { return continuation(rt, t, f, IO | if sync != 0 { SYNC } else { 0 }); }
        let v = task_value(rt, t.into_raw())?;
        if sync != 0 {
            let r = with_task(rt, false, |rt| rt.apply(f.into_raw(), &[v, bx(0)]))?;
            return o(cell(rt, TASK, r, bx(0)));
        }
        dedicated(rt, move |rt| rt.apply(f.into_raw(), &[v, bx(0)]))
    }
}
crate::prim! {
    /// `BaseIO.bindTask (t) (f) (prio) (sync) (world)`: `f` returns the task.
    pub(crate) fn io_bind_task(rt, _a: Erased, _b: Erased, t: Obj, f: Obj, _prio: Obj, sync: u8, _w: Erased) -> Obj {
        if pending(t.borrow()) { return continuation(rt, t, f, BIND | IO | if sync != 0 { SYNC } else { 0 }); }
        let v = task_value(rt, t.into_raw())?;
        if sync != 0 {
            return o(with_task(rt, false, |rt| rt.apply(f.into_raw(), &[v, bx(0)]))?);
        }
        dedicated(rt, move |rt| { let inner = rt.apply(f.into_raw(), &[v, bx(0)])?; task_value(rt, inner) })
    }
}
crate::prim! {
    pub(crate) fn io_wait(rt, _t: Erased, t: Obj, _w: Erased) -> Obj {
        task_value(rt, t.into_raw()).and_then(o)
    }
}
crate::prim! {
    /// `IO.waitAny (tasks : @& List (Task α)) (h)`: the value of the first task of `tasks` to finish.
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
            let me = running(rt);
            let mut l = tasks;
            while !l.is_scalar() {
                rt.tasks.waiters.entry(l.field(0).raw() as usize).or_default().push(me);
                l = l.field(1);
            }
            block(rt)?;
        }
    }
}
crate::prim! {
    /// `IO.getTaskState (t : @&)`: waiting (0), running (1) or finished (2).
    pub(crate) fn io_task_state(rt, _t: Erased, t: Ref, _w: Erased) -> u8 {
        if !pending(t) {
            return Ok(2);
        }
        let running = rt.tasks.sched.fibers.iter().flatten().any(|f| f.task == t.raw());
        Ok(if running { 1 } else { 0 })
    }
}
/// Mark task `t` cancelled.
fn cancel<H: Host>(rt: &mut Rt<H>, t: O) {
    rt.tasks.canceled.entry(t as usize).or_insert_with(|| {
        inc(t);
        t
    });
}
crate::prim! {
    /// `IO.cancel (t : @&)`: the task, and the tasks that come to depend on it, see `IO.checkCanceled` true.
    pub(crate) fn io_cancel(rt, _t: Erased, t: Ref, _w: Erased) -> Obj {
        cancel(rt, t.raw());
        Ok(Obj::scalar(0))
    }
}
crate::prim! {
    /// `IO.checkCanceled`: whether the running task was cancelled.
    pub(crate) fn io_check_canceled(rt, _w: Erased) -> bool {
        let cur = current(rt);
        let t = rt.tasks.sched.fibers[cur].as_ref().unwrap().task;
        Ok(!t.is_null() && rt.tasks.canceled.contains_key(&(t as usize)))
    }
}

// Promises.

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
        if option.is_scalar() { return trap("waiting on a dropped promise"); }
        Ok(option.field(0).to_owned())
    }
}

// Sleeping.

/// A sleeping fiber's wake-up: the fiber and whether its timer fired.
struct Alarm {
    fiber: usize,
    fired: bool,
}
extern "C" fn on_alarm<H: Host>(h: *mut c_void) {
    let alarm = unsafe { &mut *(crate::prims::uv::ffi::uv_handle_get_data(h) as *mut Alarm) };
    alarm.fired = true;
    let f = alarm.fiber;
    crate::prims::uv::in_callback::<H>(|rt| {
        wake(rt, f);
        Ok(())
    });
}
/// Suspend the running task for `ms` milliseconds, the others running meanwhile.
pub fn sleep<H: Host>(rt: &mut Rt<H>, ms: u64) -> R<()> {
    use crate::prims::uv::ffi::*;
    let h = crate::prims::uv::alloc_handle(UV_TIMER);
    let mut alarm = Box::new(Alarm { fiber: running(rt), fired: false });
    unsafe {
        uv_timer_init(crate::prims::uv::uv_loop(), h);
        uv_handle_set_data(h, &mut *alarm as *mut Alarm as *mut c_void);
        uv_timer_start(h, on_alarm::<H>, ms, 0);
    }
    let mut r = Ok(());
    while !alarm.fired && r.is_ok() {
        r = block(rt);
    }
    unsafe { uv_timer_stop(h) };
    crate::prims::uv::close(h);
    r
}
crate::prim! {
    /// `dbgSleep (ms) (f)`: `IO.sleep`'s implementation; the task sleeps, the others run.
    pub(crate) fn dbg_sleep(rt, _t: Erased, ms: u32, f: Obj) -> Obj {
        sleep(rt, ms as u64)?;
        o(rt.apply(f.into_raw(), &[bx(0)])?)
    }
}

pub(crate) use sync::{condvar_new, condvar_notify_all, condvar_notify_one, condvar_wait, mutex_lock, mutex_new, mutex_try_lock, mutex_unlock, recmutex_lock, recmutex_try_lock, recmutex_unlock, shared_read, shared_try_read, shared_try_write, shared_unlock_read, shared_unlock_write, shared_write};
