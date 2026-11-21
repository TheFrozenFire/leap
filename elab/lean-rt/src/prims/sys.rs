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

// Tasks, run eagerly.
/// A scheduled task has its own thread-local heartbeat count. Synchronous continuations keep the caller's.
pub(crate) fn with_task<H: Host, T>(rt: &mut Rt<H>, isolated: bool, action: impl FnOnce(&mut Rt<H>) -> R<T>) -> R<T> {
    H::task_begin(rt, isolated);
    let saved = isolated.then(|| {
        let saved = crate::obj::heartbeats();
        crate::obj::set_heartbeats(0);
        saved
    });
    let result = action(rt);
    H::task_end(rt);
    if let Some(saved) = saved { crate::obj::set_heartbeats(saved); }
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

fn task_force<H: Host>(rt: &mut Rt<H>, t: O) -> R<O> {
    unsafe {
        if !(*cell_val(t)).is_null() { return Ok(*cell_val(t)); }
        let continuation = *cell_fun(t);
        if is_scalar(continuation) { return crate::interp::trap("waiting on an unresolved promise"); }
        let source = ctor_get(continuation, 0);
        let f = ctor_get(continuation, 1);
        let kind = tag(continuation);
        let value = task_force(rt, source)?;
        inc(value); inc(f);
        let result = with_task(rt, true, |rt| {
            if kind >= 2 { rt.apply(f, &[value, bx(0)]) } else { rt.apply(f, &[value]) }
        });
        let mut result = result?;
        if kind & 1 != 0 { result = task_value(rt, result)?; }
        let result = stored(rt, t, result)?;
        if is_persistent(t) { mark_persistent(result); }
        if !(*cell_val(t)).is_null() { dec(*cell_val(t)); }
        *cell_val(t) = result;
        let continuation = *cell_fun(t);
        *cell_fun(t) = bx(0);
        dec(continuation);
        Ok(result)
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
        let action = alloc_ctor(kind, 2, 0);
        ctor_set(action, 0, source.into_raw());
        ctor_set(action, 1, f.into_raw());
        o(cell(rt, TASK, std::ptr::null_mut(), action))
    }
}

crate::prim! {
    /// `Task.map (f) (t) (prio) (sync)`.
    pub(crate) fn task_map(rt, _a: Erased, _b: Erased, f: Obj, t: Obj, _prio: Obj, sync: u8) -> Obj {
        if pending(t.borrow()) { return continuation(rt, t, f, 0); }
        let v = task_value(rt, t.into_raw())?;
        let r = if sync != 0 { rt.apply(f.into_raw(), &[v]) }
            else { with_task(rt, true, |rt| rt.apply(f.into_raw(), &[v])) }?;
        o(cell(rt, TASK, r, bx(0)))
    }
}
crate::prim! {
    /// `Task.bind (t) (f) (prio) (sync)`.
    pub(crate) fn task_bind(rt, _a: Erased, _b: Erased, t: Obj, f: Obj, _prio: Obj, sync: u8) -> Obj {
        if pending(t.borrow()) { return continuation(rt, t, f, 1); }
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
        if pending(t.borrow()) { return continuation(rt, t, f, 2); }
        let v = task_value(rt, t.into_raw())?;
        let r = with_task(rt, sync == 0, |rt| rt.apply(f.into_raw(), &[v, bx(0)]))?;
        o(cell(rt, TASK, r, bx(0)))
    }
}
crate::prim! {
    /// `BaseIO.bindTask (t) (f) (prio) (sync) (world)`: `f` returns the task.
    pub(crate) fn io_bind_task(rt, _a: Erased, _b: Erased, t: Obj, f: Obj, _prio: Obj, sync: u8, _w: Erased) -> Obj {
        if pending(t.borrow()) { return continuation(rt, t, f, 3); }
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
crate::prim! {
    /// A promise owns its pending result task. Dropping the promise resolves an unfulfilled result to `none`.
    pub(crate) fn promise_new(rt, _t: Erased, _h: Erased, _w: Erased) -> Obj {
        let task = cell(rt, TASK, std::ptr::null_mut(), bx(0));
        o(cell(rt, PROMISE, task, bx(0)))
    }
}
crate::prim! {
    /// `IO.Promise.resolve (v) (p : @&) (world)`: the first resolution wins.
    pub(crate) fn promise_resolve(rt, _t: Erased, v: Obj, p: Ref, _w: Erased) -> Obj {
        unsafe {
            let task = *cell_val(p.raw());
            if !(*cell_val(task)).is_null() {
                return Ok(Obj::scalar(0));
            }
            let r = alloc_ctor(1, 1, 0);
            ctor_set(r, 0, v.into_raw());
            *cell_val(task) = stored(rt, task, r)?;
        }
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

// Mutexes: one thread runs, so a mutex is a placeholder that is always free.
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
    /// `panicCore [@& Inhabited α] (msg)`.
    pub(crate) fn panic_fn(rt, _t: Erased, default: Ref, msg: Obj) -> Obj {
        super::io::eprintln(rt, msg.borrow().str())?;
        drop(msg);
        Ok(default.to_owned())
    }
}
crate::prim! {
    pub(crate) fn dbg_trace(rt, _t: Erased, msg: Obj, f: Obj) -> Obj {
        super::io::eprintln(rt, msg.borrow().str())?;
        drop(msg);
        o(rt.apply(f.into_raw(), &[bx(0)])?)
    }
}
crate::prim! {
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
