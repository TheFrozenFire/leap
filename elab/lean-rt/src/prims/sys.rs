//! References, thunks, tasks, `IO` and the rest of the runtime the meta code reaches.
//!
//! Tasks run to completion when created, so a task is a cell holding its value. `IO` actions take the
//! world token (an erased argument) and return `EST.Out.ok a` (tag 0) or `EST.Out.error e` (tag 1);
//! `BaseIO` actions, which cannot fail, return their value directly.
use super::num::mk_nat_u64;
use crate::interp::{Host, R, Rt};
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
pub(crate) fn ref_mk<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { alloc_cell(REF, a[2] as O, bx(0)) })
}
pub(crate) fn ref_get<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = unsafe { *cell_val(a[2] as O) };
    inc(v);
    o(v)
}
pub(crate) fn ref_put<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let p = cell_val(a[2] as O);
        let old = *p;
        *p = a[3] as O;
        dec(old);
    }
    o(bx(0))
}
pub(crate) fn ref_swap<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let p = cell_val(a[2] as O);
        let old = *p;
        *p = a[3] as O;
        o(old)
    }
}
pub(crate) fn ref_take<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let p = cell_val(a[2] as O);
        let old = *p;
        *p = bx(0);
        o(old)
    }
}
pub(crate) fn ref_ptr_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok((unsafe { *cell_val(a[2] as O) == *cell_val(a[3] as O) }) as u64)
}

// Thunks: the value, or null while the closure (taking `Unit`) has not run.
pub(crate) fn thunk_mk<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { alloc_cell(THUNK, std::ptr::null_mut(), a[1] as O) })
}
pub(crate) fn thunk_pure<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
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
pub(crate) fn thunk_get<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = thunk_force(rt, a[1] as O)?;
    inc(v);
    o(v)
}

// Tasks, run eagerly.
pub(crate) fn task_pure<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { alloc_cell(TASK, a[1] as O, bx(0)) })
}
/// `Task.get (t)`, consuming `t`.
pub(crate) fn task_get_own<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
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
pub(crate) fn task_map<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = task_value(a[3] as O);
    let r = rt.apply(a[2] as O, &[v])?;
    dec(a[4] as O);
    o(unsafe { alloc_cell(TASK, r, bx(0)) })
}
/// `Task.bind (t) (f) (prio) (sync)`.
pub(crate) fn task_bind<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = task_value(a[2] as O);
    let r = rt.apply(a[3] as O, &[v])?;
    dec(a[4] as O);
    o(r)
}
/// `BaseIO.asTask (act) (prio) (world)`: the task of `act`'s result (a `BaseIO` action returns its value).
pub(crate) fn io_as_task<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    H::task_begin(rt);
    let r = rt.apply(a[1] as O, &[bx(0)]);
    H::task_end(rt);
    let r = r?;
    dec(a[2] as O);
    o(unsafe { alloc_cell(TASK, r, bx(0)) })
}
/// `BaseIO.mapTask (f) (t) (prio) (sync) (world)`.
pub(crate) fn io_map_task<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = task_value(a[3] as O);
    H::task_begin(rt);
    let r = rt.apply(a[2] as O, &[v, bx(0)]);
    H::task_end(rt);
    let r = r?;
    dec(a[4] as O);
    o(unsafe { alloc_cell(TASK, r, bx(0)) })
}
/// `BaseIO.bindTask (t) (f) (prio) (sync) (world)`: `f` returns the task.
pub(crate) fn io_bind_task<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let v = task_value(a[2] as O);
    H::task_begin(rt);
    let r = rt.apply(a[3] as O, &[v, bx(0)]);
    H::task_end(rt);
    let r = r?;
    dec(a[4] as O);
    o(r)
}
pub(crate) fn io_wait<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(task_value(a[1] as O))
}
pub(crate) fn io_task_state<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(2)
}
pub(crate) fn io_cancel<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(0))
}
pub(crate) fn io_check_canceled<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(0)
}
/// A promise is the task of its `Option` result: `none` until resolved. Tasks run eagerly, so a promise still
/// unresolved when its result is read is one stock would drop, and reads as `none`.
pub(crate) fn promise_new<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(unsafe { alloc_cell(TASK, bx(0), bx(0)) })
}
/// `IO.Promise.resolve (v) (p : @&) (world)`: the first resolution wins.
pub(crate) fn promise_resolve<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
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
pub(crate) fn promise_result_opt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let p = a[1] as O;
    inc(p);
    o(p)
}

// Mutexes: one thread runs, so a mutex is a placeholder that is always free.
pub(crate) fn mutex_new<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(0))
}
pub(crate) fn mutex_lock<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(0))
}
pub(crate) fn mutex_try_lock<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(1)
}
/// `IO.getRandomBytes (n)`: deterministic bytes (they seed `IO.stdGenRef`), so that runs repeat.
pub(crate) fn random_bytes<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let n = a[0] as usize;
    let bytes: Vec<u8> = (0..n).map(|i| (i as u8).wrapping_mul(151).wrapping_add(17)).collect();
    o(io_ok(super::string::mk_byte_array(&bytes)))
}
/// Lean 4.35.0's version.
pub(crate) fn version_major<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(4))
}
pub(crate) fn version_minor<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(35))
}
/// The defaults of a Lean built without memory or heartbeat limits, verbose.
pub(crate) fn zero_nat<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(0))
}
pub(crate) fn true_<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(1)
}
// `IO`.
pub(crate) fn heartbeats<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(mk_nat_u64(crate::obj::heartbeats()))
}
pub(crate) fn set_heartbeats<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let n = a[0] as O;
    crate::obj::set_heartbeats(if is_scalar(n) { unbx(n) as u64 } else { u64::MAX });
    dec(n);
    o(bx(0))
}
pub(crate) fn mono_nanos<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    use std::sync::OnceLock;
    static START: OnceLock<std::time::Instant> = OnceLock::new();
    o(mk_nat_u64(START.get_or_init(std::time::Instant::now).elapsed().as_nanos() as u64))
}
pub(crate) fn mono_ms<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let n = mono_nanos(rt, a)? as O;
    o(mk_nat_u64(unbx(n) as u64 / 1_000_000))
}
pub(crate) fn get_tid<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(0)
}
/// `IO.setStdout (s) (world)` and friends return the previous stream; output is not redirected.
pub(crate) fn set_stream<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(a[0] as O)
}
pub(crate) fn panic_fn<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let msg = a[2] as O;
    eprintln!("PANIC: {}", unsafe { str_ref(msg) });
    dec(msg);
    let d = a[1] as O;
    inc(d);
    o(d)
}
pub(crate) fn dbg_trace<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let msg = a[1] as O;
    eprintln!("{}", unsafe { str_ref(msg) });
    dec(msg);
    o(rt.apply(a[2] as O, &[bx(0)])?)
}
pub(crate) fn dbg_trace_if_shared<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(a[2])
}
pub(crate) fn dbg_stack_trace<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(rt.apply(a[1] as O, &[bx(0)])?)
}
/// `dbgSleep (ms) (f)`: `IO.sleep`'s implementation, which polling loops such as bv_decide's wait on a solver measure time by.
pub(crate) fn dbg_sleep<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    std::thread::sleep(std::time::Duration::from_millis(a[1] as u32 as u64));
    o(rt.apply(a[2] as O, &[bx(0)])?)
}
pub(crate) fn ptr_addr<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(a[1])
}
pub(crate) fn share_common_quick<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    inc(a[1] as O);
    Ok(a[1])
}
/// `ShareCommon.State.shareCommon (factory : @&) (s) (a)`: `(a, s)`.
pub(crate) fn share_common_state<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let r = alloc_ctor(0, 2, 0);
        ctor_set(r, 0, a[3] as O);
        ctor_set(r, 1, a[2] as O);
        o(r)
    }
}
pub(crate) fn share_common_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok((a[0] == a[1]) as u64)
}
pub(crate) fn share_common_hash<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(a[0])
}
pub(crate) fn void_mk<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    dec(a[1] as O);
    o(bx(0))
}
pub(crate) fn name_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(unsafe { crate::name::name_eq(a[0] as O, a[1] as O) } as u64)
}
pub(crate) fn konst_nat<const N: u64, H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(mk_nat_u64(N))
}
pub(crate) fn initializing<H: Host>(rt: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok((rt.initializing > 0) as u64)
}
pub(crate) fn konst_false<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    Ok(0)
}
pub(crate) fn githash<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(mk_string("eb6cafb7290e8bd5f2937522d8d804f58f02bafc"))
}
pub(crate) fn empty_string<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(mk_string(""))
}
pub(crate) fn max_small_nat<H: Host>(_: &mut Rt<H>, _: &[u64]) -> R<u64> {
    o(bx(super::num::MAX_SMALL_NAT as usize))
}
/// `Lean.profileit (category : @&) (opts : @&) (fn : Unit → α) (decl)`: run `fn`.
pub(crate) fn profileit<H: Host>(rt: &mut Rt<H>, a: &[u64]) -> R<u64> {
    dec(a[4] as O);
    o(rt.apply(a[3] as O, &[bx(0)])?)
}

