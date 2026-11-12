//! `Array`: `lean.h`'s array functions. Updates are in place when the array is unshared.
use crate::interp::{Host, Own, R, Rt};
use crate::obj::*;

fn o(x: O) -> R<u64> {
    Ok(x as u64)
}
fn idx(p: O) -> usize {
    if is_scalar(p) { unbx(p) } else { usize::MAX }
}

/// `Array.binSearchAux` on inclusive bounds, returning the borrowed entry selected by Lean's midpoint order.
pub unsafe fn bin_search(a: O, mut lo: usize, mut hi: usize, mut compare: impl FnMut(O) -> std::cmp::Ordering) -> Option<O> {
    loop {
        let mid = lo + (hi - lo) / 2;
        let entry = unsafe { array_get(a, mid) };
        match compare(entry) {
            std::cmp::Ordering::Less => {
                if mid == hi { return None; }
                lo = mid + 1;
            }
            std::cmp::Ordering::Greater => {
                if mid == lo { return None; }
                hi = mid - 1;
            }
            std::cmp::Ordering::Equal => return Some(entry),
        }
    }
}

/// `a` unshared with room for `extra` more elements (consumes `a`).
pub unsafe fn exclusive(a: O, extra: usize) -> O {
    unsafe {
        let n = array_size(a);
        if is_exclusive(a) {
            if array_cap(a) >= n + extra {
                return a;
            }
            // Move the elements into a larger cell.
            let r = alloc_array(n, (n + extra).max(2 * n + 1));
            std::ptr::copy_nonoverlapping(array_data(a), array_data(r), n);
            set_array_size(a, 0);
            free_cell(a);
            return r;
        }
        let r = copy_array(a, if extra == 0 { n } else { (n + extra).max(2 * n + 1) });
        dec(a);
        r
    }
}

pub fn mk_array(v: &[O]) -> O {
    unsafe {
        let r = alloc_array(v.len(), v.len());
        for (i, x) in v.iter().enumerate() {
            *array_data(r).add(i) = *x;
        }
        r
    }
}

fn a_empty<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { alloc_array(0, idx(a[1] as O).min(1 << 24)) })
}
fn a_size<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(bx(unsafe { array_size(a[1] as O) }))
}
fn a_usize<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(unsafe { array_size(a[1] as O) } as u64)
}
/// `Array.get (a : @& Array α) (i : @& Nat)`: the element, owned.
fn a_fget<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = unsafe { array_get(a[1] as O, unbx(a[2] as O)) };
    inc(x);
    o(x)
}
fn a_fget_borrowed<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { array_get(a[1] as O, unbx(a[2] as O)) })
}
fn a_uget<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = unsafe { array_get(a[1] as O, a[2] as usize) };
    inc(x);
    o(x)
}
fn a_uget_borrowed<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { array_get(a[1] as O, a[2] as usize) })
}
/// `Array.get!Internal (default : @&) (a : @&) (i : @&)`.
fn a_get<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let (d, arr, i) = (a[1] as O, a[2] as O, idx(a[3] as O));
    unsafe {
        let x = if i < array_size(arr) {
            array_get(arr, i)
        } else {
            eprintln!("PANIC: index out of bounds");
            d
        };
        inc(x);
        o(x)
    }
}
fn a_get_borrowed<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let (d, arr, i) = (a[1] as O, a[2] as O, idx(a[3] as O));
    unsafe { o(if i < array_size(arr) { array_get(arr, i) } else { d }) }
}
fn a_push<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let r = exclusive(a[1] as O, 1);
        let n = array_size(r);
        *array_data(r).add(n) = a[2] as O;
        set_array_size(r, n + 1);
        o(r)
    }
}
unsafe fn set_core(arr: O, i: usize, v: O) -> O {
    unsafe {
        if i >= array_size(arr) {
            dec(v);
            return arr;
        }
        let r = exclusive(arr, 0);
        let p = array_data(r).add(i);
        dec(*p);
        *p = v;
        r
    }
}
/// `Array.set (a) (i : @& Nat) (v) (h)` and `Array.set!`.
fn a_set<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { set_core(a[1] as O, idx(a[2] as O), a[3] as O) })
}
fn a_uset<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(unsafe { set_core(a[1] as O, a[2] as usize, a[3] as O) })
}
fn a_pop<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let x = a[1] as O;
        if array_size(x) == 0 {
            return o(x);
        }
        let r = exclusive(x, 0);
        let n = array_size(r) - 1;
        dec(array_get(r, n));
        set_array_size(r, n);
        o(r)
    }
}
pub fn swap_core(arr: O, i: usize, j: usize) -> O {
    unsafe {
        let n = array_size(arr);
        if i >= n || j >= n {
            return arr;
        }
        let r = exclusive(arr, 0);
        std::ptr::swap(array_data(r).add(i), array_data(r).add(j));
        r
    }
}
fn a_swap<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(swap_core(a[1] as O, idx(a[2] as O), idx(a[3] as O)))
}
/// `Array.toList` consumes the array.
fn a_to_list<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = a[1] as O;
    unsafe {
        let mut l = bx(0);
        for i in (0..array_size(x)).rev() {
            let e = array_get(x, i);
            inc(e);
            let c = alloc_ctor(1, 2, 0);
            ctor_set(c, 0, e);
            ctor_set(c, 1, l);
            l = c;
        }
        dec(x);
        o(l)
    }
}
/// `Array.mk` consumes the list.
fn a_mk<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let mut l = a[1] as O;
    let mut v = Vec::new();
    unsafe {
        while !is_scalar(l) {
            let e = ctor_get(l, 0);
            inc(e);
            v.push(e);
            l = ctor_get(l, 1);
        }
    }
    dec(a[1] as O);
    o(mk_array(&v))
}
/// `Array.replicate n v` consumes both.
fn a_replicate<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let n = idx(a[1] as O);
    let v = a[2] as O;
    unsafe {
        let r = alloc_array(n, n);
        for i in 0..n {
            *array_data(r).add(i) = v;
        }
        if n == 0 {
            dec(v);
        } else {
            inc_n(v, n as u32 - 1);
        }
        dec(a[1] as O);
        o(r)
    }
}
fn a_propagate_mark<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(a[3])
}
/// `Array.extract (a : @&) (start stop : @& Nat)`.
fn a_extract<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = a[1] as O;
    unsafe {
        let n = array_size(x);
        let e = idx(a[3] as O).min(n);
        let s = idx(a[2] as O).min(e);
        let r = alloc_array(e - s, e - s);
        for i in s..e {
            let y = array_get(x, i);
            inc(y);
            *array_data(r).add(i - s) = y;
        }
        o(r)
    }
}

pub fn register<H: Host>(rt: &mut Rt<H>) {
    let b = Own::Borrow;
    let d = Own::Decl;
    let ps: &[(&str, crate::interp::Prim<H>, Own)] = &[
        ("Array.mkEmpty", a_empty, b),
        ("Array.emptyWithCapacity", a_empty, b),
        ("Array.size", a_size, b),
        ("Array.usize", a_usize, b),
        ("Array.getInternal", a_fget, b),
        ("Array.getInternalBorrowed", a_fget_borrowed, b),
        ("Array.uget", a_uget, b),
        ("Array.ugetBorrowed", a_uget_borrowed, b),
        ("Array.get!Internal", a_get, b),
        ("Array.get!InternalBorrowed", a_get_borrowed, b),
        ("Array.push", a_push, d),
        ("Array.set", a_set, d),
        ("Array.set!", a_set, d),
        ("Array.setIfInBounds", a_set, d),
        ("Array.uset", a_uset, d),
        ("Array.pop", a_pop, d),
        ("Array.swap", a_swap, d),
        ("Array.swapIfInBounds", a_swap, d),
        ("Array.toList", a_to_list, d),
        ("Array.mk", a_mk, d),
        ("Array.replicate", a_replicate, d),
        ("Array.propagateMark", a_propagate_mark, d),
        ("Array.extract", a_extract, b),
    ];
    for (n, f, own) in ps {
        rt.prim(n, *f, *own);
    }
}
