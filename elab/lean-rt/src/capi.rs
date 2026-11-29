//! The C ABI of Lean's runtime (`lean.h`) for C code compiled against stock's header and linked into a build's native
//! library: the out-of-line functions its inline code calls. lean-rt's objects are `lean.h`'s ([`crate::layout`]), so
//! the inline functions read and write them as they are. The executable exports these, and mimalloc's `mi_malloc` and
//! `mi_free`, which `lean.h` calls inline, for the library to resolve when it is loaded.
use crate::obj::*;
use crate::prims::{array, num, string};
use num_bigint::BigInt;
use std::ffi::{c_char, c_void, CStr};

/// `lean_external_class`: the finalizer and the traversal of a C external object's data.
#[repr(C)]
pub struct ExternalClass {
    pub finalize: unsafe extern "C" fn(*mut c_void),
    pub foreach: unsafe extern "C" fn(*mut c_void, O),
}

/// The registered C classes, at most [`CLASS_SLOTS`]: a C external object's kind is a slot's address, which tells it
/// from a host's kind word (an index below 256, or a handle's word of `lean_meta`, whose low byte is no multiple of 8).
static CLASSES: [ClassSlot; CLASS_SLOTS] = [const { ClassSlot(std::cell::UnsafeCell::new(std::mem::MaybeUninit::uninit())) }; CLASS_SLOTS];
static REGISTERED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
const CLASS_SLOTS: usize = 256;

#[repr(transparent)]
struct ClassSlot(std::cell::UnsafeCell<std::mem::MaybeUninit<ExternalClass>>);
// A slot is written once, by the registration that claims it, before its address is handed out.
unsafe impl Sync for ClassSlot {}

/// The C class of external object `o`, made by `lean_alloc_external` with a registered class.
pub fn c_class(o: O) -> Option<&'static ExternalClass> {
    let offset = unsafe { external_kind(o) }.wrapping_sub(CLASSES.as_ptr() as usize);
    let i = offset / size_of::<ClassSlot>();
    (offset % size_of::<ClassSlot>() == 0 && i < REGISTERED.load(std::sync::atomic::Ordering::Acquire).min(CLASS_SLOTS))
        .then(|| unsafe { (*CLASSES[i].0.get()).assume_init_ref() })
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_register_external_class(
    finalize: unsafe extern "C" fn(*mut c_void),
    foreach: unsafe extern "C" fn(*mut c_void, O),
) -> *const ExternalClass {
    static CLAIMED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let i = CLAIMED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    assert!(i < CLASS_SLOTS, "more than {CLASS_SLOTS} C external classes");
    let class = unsafe { (*CLASSES[i].0.get()).write(ExternalClass { finalize, foreach }) as *const ExternalClass };
    while REGISTERED.compare_exchange_weak(i, i + 1, std::sync::atomic::Ordering::Release, std::sync::atomic::Ordering::Relaxed).is_err() {
        std::hint::spin_loop();
    }
    class
}

/// An object of `sz` bytes whose header the caller sets (`lean_set_st_header`), with its size in `m_cs_sz` as `lean.h`
/// under mimalloc keeps it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_alloc_object(sz: usize) -> O {
    let sz = sz.next_multiple_of(8);
    unsafe {
        let o = raw_alloc(sz);
        (*o).cs_sz = u16::try_from(sz).unwrap_or(0);
        o
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_alloc_small_object_core(sz: u32) -> O {
    unsafe { lean_alloc_object(sz as usize) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_free_object(o: O) {
    unsafe { free_cell(o) }
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_inc_ref_cold(o: O) {
    inc(o)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_dec_ref_cold(o: O) {
    dec(o)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_inc_heartbeat() {}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_mk_string(s: *const c_char) -> O {
    string::mk_string_from_bytes(unsafe { CStr::from_ptr(s) }.to_bytes())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_mk_string_from_bytes(s: *const c_char, n: usize) -> O {
    string::mk_string_from_bytes(unsafe { std::slice::from_raw_parts(s as *const u8, n) })
}

/// `s ++ t`: `s` owned, `t` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_string_append(s: O, t: O) -> O {
    unsafe {
        let b = str_bytes(t).to_vec();
        string::append_bytes(s, &b, str_len(t), b.len())
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_array_push(a: O, v: O) -> O {
    unsafe { array::push(Obj::from_raw(a), Obj::from_raw(v)).into_raw() }
}

/// `Array.get!` out of bounds: the default, `d`, owned, as stock's panic returns it with panics not aborting.
#[unsafe(no_mangle)]
pub extern "C" fn lean_array_get_panic(d: O) -> O {
    eprintln!("PANIC: index out of bounds");
    d
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_notify_assert(file: *const c_char, line: i32, condition: *const c_char) {
    let s = |p: *const c_char| unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned();
    panic!("{}:{line}: assertion violation: {}", s(file), s(condition));
}

fn parse(s: *const c_char) -> BigInt {
    let s = unsafe { CStr::from_ptr(s) }.to_str().expect("a decimal numeral");
    s.parse().unwrap_or_else(|_| panic!("not a decimal numeral: {s}"))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_cstr_to_nat(s: *const c_char) -> O {
    num::mk_nat(parse(s))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_cstr_to_int(s: *const c_char) -> O {
    num::mk_int(parse(s))
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_big_usize_to_nat(n: usize) -> O {
    num::mk_nat(BigInt::from(n))
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_big_uint64_to_nat(n: u64) -> O {
    num::mk_nat(BigInt::from(n))
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_big_int_to_int(n: i32) -> O {
    num::mk_int(BigInt::from(n))
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_big_int64_to_int(n: i64) -> O {
    num::mk_int(BigInt::from(n))
}

/// The low bits of a big `Nat`, borrowed, as `lean_usize_of_nat` takes them.
#[unsafe(no_mangle)]
pub extern "C" fn lean_usize_of_big_nat(o: O) -> usize {
    num::nat_u64(o) as usize
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_uint64_of_big_nat(o: O) -> u64 {
    num::nat_u64(o)
}

#[unsafe(no_mangle)]
pub extern "C" fn lean_uint32_of_big_nat(o: O) -> u32 {
    num::nat_u64(o) as u32
}

/// The runtime that called the C code running on this thread, for the Lean functions it applies, and the first trap
/// one of them raised: C frames cannot unwind, so the application returns a dummy and the call into C reports it.
pub struct Current {
    previous: Option<(*mut (), Apply)>,
}

type Apply = unsafe fn(*mut (), O, &[O]) -> crate::interp::R<O>;

thread_local! {
    static CURRENT: std::cell::Cell<Option<(*mut (), Apply)>> = const { std::cell::Cell::new(None) };
    static TRAPPED: std::cell::RefCell<Option<crate::interp::Trap>> = const { std::cell::RefCell::new(None) };
}

impl Current {
    pub fn enter(rt: *mut (), apply: Apply) -> Current {
        Current { previous: CURRENT.with(|c| c.replace(Some((rt, apply)))) }
    }
    /// End the call into C: its trap, if Lean code it applied raised one.
    pub fn leave(self) -> crate::interp::R<()> {
        CURRENT.with(|c| c.set(self.previous));
        match TRAPPED.with(|t| t.borrow_mut().take()) {
            Some(t) => Err(t),
            None => Ok(()),
        }
    }
}

unsafe fn apply(f: O, args: &[O]) -> O {
    let (rt, apply) = CURRENT.with(|c| c.get()).expect("lean_apply from C code no Lean runtime called");
    match unsafe { apply(rt, f, args) } {
        Ok(r) => r,
        Err(t) => {
            TRAPPED.with(|cell| { cell.borrow_mut().get_or_insert(t); });
            bx(0)
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_apply_1(f: O, a1: O) -> O { unsafe { apply(f, &[a1]) } }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_apply_2(f: O, a1: O, a2: O) -> O { unsafe { apply(f, &[a1, a2]) } }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_apply_3(f: O, a1: O, a2: O, a3: O) -> O { unsafe { apply(f, &[a1, a2, a3]) } }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_apply_4(f: O, a1: O, a2: O, a3: O, a4: O) -> O { unsafe { apply(f, &[a1, a2, a3, a4]) } }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_apply_n(f: O, n: u32, args: *const O) -> O {
    unsafe { apply(f, std::slice::from_raw_parts(args, n as usize)) }
}

/// Call the C function at `p` with integer-class arguments `a` (unboxed scalars and object pointers in 64-bit
/// registers and stack slots, as the System V ABI passes them), returning its 64-bit result; none for more than 16.
pub unsafe fn call_c(p: usize, a: &[u64]) -> Option<u64> {
    use std::mem::transmute as t;
    type W = u64;
    unsafe {
        Some(match *a {
            [] => t::<usize, extern "C" fn() -> W>(p)(),
            [a0] => t::<usize, extern "C" fn(W) -> W>(p)(a0),
            [a0, a1] => t::<usize, extern "C" fn(W, W) -> W>(p)(a0, a1),
            [a0, a1, a2] => t::<usize, extern "C" fn(W, W, W) -> W>(p)(a0, a1, a2),
            [a0, a1, a2, a3] => t::<usize, extern "C" fn(W, W, W, W) -> W>(p)(a0, a1, a2, a3),
            [a0, a1, a2, a3, a4] => t::<usize, extern "C" fn(W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4),
            [a0, a1, a2, a3, a4, a5] => t::<usize, extern "C" fn(W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5),
            [a0, a1, a2, a3, a4, a5, a6] => t::<usize, extern "C" fn(W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6),
            [a0, a1, a2, a3, a4, a5, a6, a7] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14),
            [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] => t::<usize, extern "C" fn(W, W, W, W, W, W, W, W, W, W, W, W, W, W, W, W) -> W>(p)(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15),
            _ => return None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    unsafe extern "C" fn finalize(_: *mut c_void) {}
    unsafe extern "C" fn foreach(_: *mut c_void, _: O) {}

    #[test]
    fn only_registered_classes_are_c_classes() {
        let class = lean_register_external_class(finalize, foreach);
        let c = unsafe { alloc_external(class as usize, 0) };
        assert!(c_class(c).is_some_and(|k| std::ptr::eq(k, class)));
        // A handle's kind word: its kind, owner and store id.
        let handle = unsafe { alloc_external(1 | 3 << 8 | 5 << 32, 0) };
        assert!(c_class(handle).is_none());
        let host = unsafe { alloc_external(73, 0) };
        assert!(c_class(host).is_none());
    }
}
