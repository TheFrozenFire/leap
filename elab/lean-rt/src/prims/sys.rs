//! References, thunks, tasks, `IO` and the rest of the runtime the meta code reaches.
//!
//! Tasks run to completion when created, so a task is a cell holding its value. `IO` actions take the
//! world token (an erased argument) and return `EST.Out.ok a` (tag 0) or `EST.Out.error e` (tag 1);
//! `BaseIO` actions, which cannot fail, return their value directly.
use super::num::mk_nat_u64;
use crate::interp::{Host, Own, R, Rt};
use crate::obj::*;

fn o(x: O) -> R<u64> {
    Ok(x as u64)
}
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

// `ST.Ref`: `(σ α : erased) (r : @& Ref) ... (world)`.
fn ref_mk<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { alloc_cell(REF, a[2] as O, bx(0)) })
}
fn ref_get<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = unsafe { *cell_val(a[2] as O) };
    inc(v);
    o(v)
}
fn ref_put<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let p = cell_val(a[2] as O);
        let old = *p;
        *p = a[3] as O;
        dec(old);
    }
    o(bx(0))
}
fn ref_swap<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let p = cell_val(a[2] as O);
        let old = *p;
        *p = a[3] as O;
        o(old)
    }
}
fn ref_take<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let p = cell_val(a[2] as O);
        let old = *p;
        *p = bx(0);
        o(old)
    }
}
fn ref_ptr_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok((unsafe { *cell_val(a[2] as O) == *cell_val(a[3] as O) }) as u64)
}

// Thunks: the value, or null while the closure (taking `Unit`) has not run.
fn thunk_mk<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { alloc_cell(THUNK, std::ptr::null_mut(), a[1] as O) })
}
fn thunk_pure<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { alloc_cell(THUNK, a[1] as O, bx(0)) })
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
        if is_persistent(t) {
            mark_persistent(v);
        }
        *cell_val(t) = v;
        Ok(v)
    }
}
fn thunk_get<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = thunk_force(rt, a[1] as O)?;
    inc(v);
    o(v)
}

// Tasks, run eagerly.
fn task_pure<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { alloc_cell(TASK, a[1] as O, bx(0)) })
}
/// `Task.get (t)`, consuming `t`.
fn task_get_own<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let t = a[1] as O;
    let v = unsafe { *cell_val(t) };
    inc(v);
    dec(t);
    o(v)
}
fn task_value(t: O) -> O {
    let v = unsafe { *cell_val(t) };
    inc(v);
    dec(t);
    v
}
/// `Task.map (f) (t) (prio) (sync)`.
fn task_map<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = task_value(a[3] as O);
    let r = rt.apply(a[2] as O, &[v])?;
    dec(a[4] as O);
    o(unsafe { alloc_cell(TASK, r, bx(0)) })
}
/// `Task.bind (t) (f) (prio) (sync)`.
fn task_bind<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = task_value(a[2] as O);
    let r = rt.apply(a[3] as O, &[v])?;
    dec(a[4] as O);
    o(r)
}
/// `BaseIO.asTask (act) (prio) (world)`: the task of `act`'s `Except` result.
fn io_as_task<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let r = rt.apply(a[1] as O, &[bx(0)])?;
    dec(a[2] as O);
    o(unsafe { alloc_cell(TASK, est_to_except(r), bx(0)) })
}
/// `EST.Out` to `Except`: `ok a` is `Except.ok a` (tag 1), `error e` is `Except.error e` (tag 0).
fn est_to_except(r: O) -> O {
    unsafe {
        let v = ctor_get(r, 0);
        inc(v);
        let t = if tag(r) == 0 { 1 } else { 0 };
        dec(r);
        let e = alloc_ctor(t, 1, 0);
        ctor_set(e, 0, v);
        e
    }
}
/// `BaseIO.mapTask (f) (t) (prio) (sync) (world)`.
fn io_map_task<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = task_value(a[3] as O);
    let r = rt.apply(a[2] as O, &[v, bx(0)])?;
    dec(a[4] as O);
    o(unsafe { alloc_cell(TASK, est_to_except(r), bx(0)) })
}
/// `BaseIO.bindTask (t) (f) (prio) (sync) (world)`: `f` returns the task.
fn io_bind_task<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = task_value(a[2] as O);
    let r = rt.apply(a[3] as O, &[v, bx(0)])?;
    dec(a[4] as O);
    unsafe {
        // `f : α → BaseIO (Task (Except ε β))` returns the task directly.
        if !is_scalar(r) && tag(r) == TASK {
            return o(r);
        }
        o(alloc_cell(TASK, est_to_except(r), bx(0)))
    }
}
fn io_wait<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(task_value(a[1] as O))
}
fn io_task_state<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(2)
}
fn io_cancel<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(0))
}
fn io_check_canceled<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(0)
}
/// A promise is the task of its `Option` result: `none` until resolved. Tasks run eagerly, so a promise still
/// unresolved when its result is read is one stock would drop, and reads as `none`.
fn promise_new<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(unsafe { alloc_cell(TASK, bx(0), bx(0)) })
}
/// `IO.Promise.resolve (v) (p : @&) (world)`: the first resolution wins.
fn promise_resolve<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let p = a[2] as O;
        if *cell_val(p) != bx(0) {
            dec(a[1] as O);
            return o(bx(0));
        }
        let r = alloc_ctor(1, 1, 0);
        ctor_set(r, 0, a[1] as O);
        *cell_val(p) = r;
    }
    o(bx(0))
}
/// `IO.Promise.result? (p : @&)`: the promise itself.
fn promise_result_opt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let p = a[1] as O;
    inc(p);
    o(p)
}

// Mutexes: one thread runs, so a mutex is a placeholder that is always free.
fn mutex_new<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(0))
}
fn mutex_lock<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(0))
}
fn mutex_try_lock<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(1)
}
/// `IO.getRandomBytes (n)`: deterministic bytes (they seed `IO.stdGenRef`), so that runs repeat.
fn random_bytes<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let n = a[0] as usize;
    let bytes: Vec<u8> = (0..n).map(|i| (i as u8).wrapping_mul(151).wrapping_add(17)).collect();
    o(io_ok(super::string::mk_byte_array(&bytes)))
}
/// Lean 4.35.0's version.
fn version_major<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(4))
}
fn version_minor<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(35))
}
/// The defaults of a Lean built without memory or heartbeat limits, verbose.
fn zero_nat<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(0))
}
fn true_<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(1)
}
// `IO`.
fn heartbeats<H: Host>(rt: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(mk_nat_u64(rt.calls))
}
fn set_heartbeats<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    dec(a[0] as O);
    o(bx(0))
}
fn mono_nanos<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    use std::sync::OnceLock;
    static START: OnceLock<std::time::Instant> = OnceLock::new();
    o(mk_nat_u64(START.get_or_init(std::time::Instant::now).elapsed().as_nanos() as u64))
}
fn mono_ms<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let n = mono_nanos(rt, a)? as O;
    o(mk_nat_u64(unbx(n) as u64 / 1_000_000))
}
fn get_tid<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(0)
}
/// `IO.setStdout (s) (world)` and friends return the previous stream; output is not redirected.
fn set_stream<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(a[0] as O)
}
fn panic_fn<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let msg = a[2] as O;
    eprintln!("PANIC: {}", unsafe { str_ref(msg) });
    dec(msg);
    let d = a[1] as O;
    inc(d);
    o(d)
}
fn dbg_trace<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let msg = a[1] as O;
    eprintln!("{}", unsafe { str_ref(msg) });
    dec(msg);
    o(rt.apply(a[2] as O, &[bx(0)])?)
}
fn dbg_trace_if_shared<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(a[2])
}
fn dbg_stack_trace<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(rt.apply(a[1] as O, &[bx(0)])?)
}
fn dbg_sleep<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(rt.apply(a[2] as O, &[bx(0)])?)
}
fn ptr_addr<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(a[1])
}
fn share_common_quick<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    inc(a[1] as O);
    Ok(a[1])
}
/// `ShareCommon.State.shareCommon (factory : @&) (s) (a)`: `(a, s)`.
fn share_common_state<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let r = alloc_ctor(0, 2, 0);
        ctor_set(r, 0, a[3] as O);
        ctor_set(r, 1, a[2] as O);
        o(r)
    }
}
fn share_common_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok((a[0] == a[1]) as u64)
}
fn share_common_hash<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(a[0])
}
fn void_mk<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    dec(a[1] as O);
    o(bx(0))
}
fn name_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(unsafe { crate::name::name_eq(a[0] as O, a[1] as O) } as u64)
}
fn konst_nat<const N: u64, H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(mk_nat_u64(N))
}
fn initializing<H: Host>(rt: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok((rt.initializing > 0) as u64)
}
fn konst_false<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(0)
}
fn githash<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(mk_string("eb6cafb7290e8bd5f2937522d8d804f58f02bafc"))
}
fn empty_string<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(mk_string(""))
}
fn max_small_nat<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(super::num::MAX_SMALL_NAT as usize))
}
/// `Lean.profileit (category : @&) (opts : @&) (fn : Unit → α) (decl)`: run `fn`.
fn profileit<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    dec(a[4] as O);
    o(rt.apply(a[3] as O, &[bx(0)])?)
}

pub fn register<H: Host>(rt: &mut Rt<H>) {
    let b = Own::Borrow;
    let d = Own::Decl;
    let ps: &[(&str, crate::interp::Prim<H>, Own)] = &[
        ("ST.Prim.mkRef", ref_mk, d),
        ("ST.Prim.Ref.get", ref_get, d),
        ("ST.Prim.Ref.put", ref_put, d),
        ("ST.Prim.Ref.swap", ref_swap, d),
        ("ST.Prim.Ref.take", ref_take, d),
        ("ST.Prim.Ref.ptrEq", ref_ptr_eq, b),
        ("Thunk.mk", thunk_mk, d),
        ("Thunk.pure", thunk_pure, d),
        ("Thunk.get", thunk_get, d),
        ("Task.pure", task_pure, d),
        ("Task.get", task_get_own, d),
        ("Task.map", task_map, d),
        ("Task.bind", task_bind, d),
        ("BaseIO.asTask", io_as_task, d),
        ("BaseIO.mapTask", io_map_task, d),
        ("BaseIO.bindTask", io_bind_task, d),
        ("IO.wait", io_wait, d),
        ("IO.getTaskState", io_task_state, b),
        ("IO.cancel", io_cancel, b),
        ("IO.checkCanceled", io_check_canceled, b),
        ("IO.Promise.new", promise_new, d),
        ("Std.BaseMutex.new", mutex_new, b),
        ("Std.BaseMutex.lock", mutex_lock, b),
        ("Std.BaseMutex.tryLock", mutex_try_lock, b),
        ("Std.BaseMutex.unlock", mutex_lock, b),
        ("IO.getRandomBytes", random_bytes, b),
        ("_private.Lean.Shell.0.Lean.Internal.getDefaultMaxMemory", zero_nat, b),
        ("_private.Lean.Shell.0.Lean.Internal.getDefaultMaxHeartbeat", zero_nat, b),
        ("_private.Lean.Shell.0.Lean.Internal.getDefaultVerbose", true_, b),
        ("Lean.Internal.getDefaultMaxMemory", zero_nat, b),
        ("Lean.Internal.getDefaultMaxHeartbeat", zero_nat, b),
        ("Lean.Internal.getDefaultVerbose", true_, b),
        ("_private.Init.Meta.Defs.0.Lean.version.getPatch", zero_nat, b),
        ("_private.Init.Meta.Defs.0.Lean.version.getMajor", version_major, b),
        ("_private.Init.Meta.Defs.0.Lean.version.getMinor", version_minor, b),
        ("_private.Lean.DocString.Links.0.Lean.getManualRoot", empty_string, b),
        ("IO.Promise.resolve", promise_resolve, d),
        ("IO.Promise.result?", promise_result_opt, b),
        ("IO.getNumHeartbeats", heartbeats, b),
        ("IO.setNumHeartbeats", set_heartbeats, d),
        ("IO.monoNanosNow", mono_nanos, b),
        ("IO.monoMsNow", mono_ms, b),
        ("IO.getTID", get_tid, b),
        ("IO.initializing", initializing, b),
        ("IO.setStdout", set_stream, d),
        ("IO.setStderr", set_stream, d),
        ("IO.setStdin", set_stream, d),
        ("panicCore", panic_fn, d),
        ("dbgTrace", dbg_trace, d),
        ("dbgTraceIfShared", dbg_trace_if_shared, d),
        ("dbgStackTrace", dbg_stack_trace, d),
        ("dbgSleep", dbg_sleep, d),
        ("ptrAddrUnsafe", ptr_addr, b),
        ("ShareCommon.shareCommon'", share_common_quick, b),
        ("ShareCommon.State.shareCommon", share_common_state, d),
        ("ShareCommon.Object.eq", share_common_eq, b),
        ("ShareCommon.Object.hash", share_common_hash, b),
        ("Void.mk", void_mk, d),
        ("Lean.Name.beq", name_eq, b),
        ("Lean.closureMaxArgsFn", konst_nat::<16, H>, b),
        ("Lean.getMaxCtorFields", konst_nat::<256, H>, b),
        ("Lean.getMaxCtorScalarsSize", konst_nat::<1024, H>, b),
        ("Lean.getMaxCtorTag", konst_nat::<243, H>, b),
        ("Lean.getUSizeSize", konst_nat::<64, H>, b),
        ("System.Platform.getNumBits", konst_nat::<64, H>, b),
        ("System.Platform.getIsWindows", konst_false, b),
        ("System.Platform.getIsOSX", konst_false, b),
        ("System.Platform.getIsEmscripten", konst_false, b),
        ("Lean.maxSmallNatFn", max_small_nat, b),
        ("Lean.Internal.isStage0", konst_false, b),
        ("Lean.version.getIsRelease", konst_false, b),
        ("Lean.version.getSpecialDesc", empty_string, b),
        ("Lean.getGithash", githash, b),
        ("Lean.profileit", profileit, d),
    ];
    for (n, f, own) in ps {
        rt.prim(n, *f, *own);
    }
}
