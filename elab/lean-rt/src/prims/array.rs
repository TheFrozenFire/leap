//! `Array`: `lean.h`'s array functions. Updates are in place when the array is unshared.
use crate::interp::{Host, R, Rt};
use crate::obj::*;
use crate::typed::{Erased, Lent};
use crate::view::Array;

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
            carry_linear_mark(a, r);
            std::ptr::copy_nonoverlapping(array_data(a), array_data(r), n);
            set_array_size(a, 0);
            free_cell(a);
            return r;
        }
        check_linear(a, "array marked by `Array.markLinear`");
        let r = copy_array(a, if extra == 0 { n } else { (n + extra).max(2 * n + 1) });
        dec(a);
        r
    }
}

/// `a` unshared (consumed), as [`exclusive`] with no room added.
pub fn unshared(a: Obj) -> Obj {
    unsafe { Obj::from_raw(exclusive(a.into_raw(), 0)) }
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

crate::prim! {
    /// `Array.mkEmpty`/`Array.emptyWithCapacity {α} (c : @& Nat)`.
    pub(crate) fn a_empty(rt, _t: Erased, c: Ref) -> Obj {
        Ok(unsafe { Obj::from_raw(alloc_array(0, c.index().min(1 << 24))) })
    }
}
crate::prim! {
    pub(crate) fn a_size(rt, _t: Erased, a: Ref<Array<Any>>) -> Obj {
        Ok(Obj::scalar(a.len()))
    }
}
crate::prim! {
    pub(crate) fn a_usize(rt, _t: Erased, a: Ref<Array<Any>>) -> usize {
        Ok(a.len())
    }
}
crate::prim! {
    /// `Array.getInternal (a : @& Array α) (i : @& Nat) (h)`: the element, owned.
    pub(crate) fn a_fget(rt, _t: Erased, a: Ref<Array<Any>>, i: Ref, _h: Erased) -> Obj {
        Ok(a.get(i.index()).expect("an index its proof bounds").to_owned())
    }
}
crate::prim! {
    pub(crate) fn a_fget_borrowed(rt, _t: Erased, a: Ref<Array<Any>>, i: Ref, _h: Erased) -> Lent {
        Ok(Lent::of(a.get(i.index()).expect("an index its proof bounds")))
    }
}
crate::prim! {
    pub(crate) fn a_uget(rt, _t: Erased, a: Ref<Array<Any>>, i: usize, _h: Erased) -> Obj {
        Ok(a.get(i).expect("an index its proof bounds").to_owned())
    }
}
crate::prim! {
    pub(crate) fn a_uget_borrowed(rt, _t: Erased, a: Ref<Array<Any>>, i: usize, _h: Erased) -> Lent {
        Ok(Lent::of(a.get(i).expect("an index its proof bounds")))
    }
}
/// Stock's message of an `Array.get!`/`Array.set!` out of bounds (`lean_array_get_panic`, `lean_array_set_panic`).
const OUT_OF_BOUNDS: &str = "Error: index out of bounds";
/// `Array.get!Internal`'s element `i` of `arr`, or `default` out of bounds.
fn get_or<'a, H: Host>(rt: &mut Rt<H>, default: Ref<'a>, arr: Ref<'a, Array<Any>>, i: Ref<'_>) -> R<Ref<'a>> {
    if let Some(v) = arr.get(i.index()) {
        Ok(v)
    } else {
        super::io::eprintln(rt, OUT_OF_BOUNDS)?;
        Ok(default)
    }
}
crate::prim! {
    /// `Array.get!Internal {α} [@& Inhabited α] (a : @& Array α) (i : @& Nat)`.
    pub(crate) fn a_get(rt, _t: Erased, default: Ref, arr: Ref<Array<Any>>, i: Ref) -> Obj {
        Ok(get_or(rt, default, arr, i)?.to_owned())
    }
}
crate::prim! {
    pub(crate) fn a_get_borrowed(rt, _t: Erased, default: Ref, arr: Ref<Array<Any>>, i: Ref) -> Lent {
        Ok(Lent::of(get_or(rt, default, arr, i)?))
    }
}
crate::prim! {
    pub(crate) fn a_push(rt, _t: Erased, a: Obj, v: Obj) -> Obj {
        Ok(push(a, v))
    }
}
/// `a` with `v` appended (both consumed).
pub fn push(a: Obj, v: Obj) -> Obj {
    unsafe {
        let r = exclusive(a.into_raw(), 1);
        let n = array_size(r);
        *array_data(r).add(n) = v.into_raw();
        set_array_size(r, n + 1);
        Obj::from_raw(r)
    }
}
/// `Array.insertIdx`: insert `v` at `i`, moving the suffix right (both consumed).
pub fn insert_core(arr: Obj, i: usize, v: Obj) -> Obj {
    assert!(i <= arr.borrow().array_size(), "an insertion index of the array");
    unsafe {
        let r = exclusive(arr.into_raw(), 1);
        let n = array_size(r);
        let data = array_data(r);
        if i < n { std::ptr::copy(data.add(i), data.add(i + 1), n - i); }
        *data.add(i) = v.into_raw();
        set_array_size(r, n + 1);
        Obj::from_raw(r)
    }
}
/// `Array.eraseIdx`: remove element `i` and hand its reference to the caller (consumes `arr`).
pub fn remove_core(arr: Obj, i: usize) -> (Obj, Obj) {
    assert!(i < arr.borrow().array_size(), "an element of the array");
    unsafe {
        let r = exclusive(arr.into_raw(), 0);
        let n = array_size(r);
        let data = array_data(r);
        let value = *data.add(i);
        if i + 1 < n { std::ptr::copy(data.add(i + 1), data.add(i), n - i - 1); }
        *data.add(n - 1) = bx(0);
        set_array_size(r, n - 1);
        (Obj::from_raw(r), Obj::from_raw(value))
    }
}
/// `arr` with element `i` replaced by `v` (all consumed), or as it is when out of bounds.
pub fn set_core(arr: Obj, i: usize, v: Obj) -> Obj {
    if i >= arr.borrow().array_size() {
        return arr;
    }
    unsafe {
        let r = exclusive(arr.into_raw(), 0);
        let p = array_data(r).add(i);
        dec(*p);
        *p = v.into_raw();
        Obj::from_raw(r)
    }
}
crate::prim! {
    /// `Array.set (xs) (i : @& Nat) (v) (h)`.
    pub(crate) fn a_fset(rt, _t: Erased, arr: Obj, i: Ref, v: Obj, _h: Erased) -> Obj {
        Ok(set_core(arr, i.index(), v))
    }
}
crate::prim! {
    /// `Array.set! (xs) (i : @& Nat) (v)`.
    pub(crate) fn a_set(rt, _t: Erased, arr: Obj, i: Ref, v: Obj) -> Obj {
        if i.index() >= arr.borrow().array_size() {
            super::io::eprintln(rt, OUT_OF_BOUNDS)?;
        }
        Ok(set_core(arr, i.index(), v))
    }
}
crate::prim! {
    pub(crate) fn a_uset(rt, _t: Erased, arr: Obj, i: usize, v: Obj, _h: Erased) -> Obj {
        Ok(set_core(arr, i, v))
    }
}
crate::prim! {
    pub(crate) fn a_pop(rt, _t: Erased, x: Obj) -> Obj {
        if x.borrow().array_size() == 0 {
            return Ok(x);
        }
        unsafe {
            let r = exclusive(x.into_raw(), 0);
            let n = array_size(r) - 1;
            dec(array_get(r, n));
            set_array_size(r, n);
            Ok(Obj::from_raw(r))
        }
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
crate::prim! {
    /// `Array.swap (xs) (i j : @& Nat) (hi) (hj)`.
    pub(crate) fn a_fswap(rt, _t: Erased, arr: Obj, i: Ref, j: Ref, _hi: Erased, _hj: Erased) -> Obj {
        Ok(unsafe { Obj::from_raw(swap_core(arr.into_raw(), i.index(), j.index())) })
    }
}
crate::prim! {
    /// `Array.swapIfInBounds (xs) (i j : @& Nat)`.
    pub(crate) fn a_swap(rt, _t: Erased, arr: Obj, i: Ref, j: Ref) -> Obj {
        Ok(unsafe { Obj::from_raw(swap_core(arr.into_raw(), i.index(), j.index())) })
    }
}
crate::prim! {
    /// `Array.toList` consumes the array.
    pub(crate) fn a_to_list(rt, _t: Erased, x: Obj) -> Obj {
        let x = x.borrow();
        let mut l = Obj::scalar(0);
        for i in (0..x.array_size()).rev() {
            unsafe {
                let c = alloc_ctor(1, 2, 0);
                ctor_set(c, 0, x.array_get(i).to_owned().into_raw());
                ctor_set(c, 1, l.into_raw());
                l = Obj::from_raw(c);
            }
        }
        Ok(l)
    }
}
crate::prim! {
    /// `Array.mk` consumes the list.
    pub(crate) fn a_mk(rt, _t: Erased, l: Obj) -> Obj {
        let mut v = Vec::new();
        let mut c = l.borrow();
        while !c.is_scalar() {
            v.push(c.field(0).to_owned().into_raw());
            c = c.field(1);
        }
        Ok(unsafe { Obj::from_raw(mk_array(&v)) })
    }
}
crate::prim! {
    /// `Array.replicate n v` consumes both.
    pub(crate) fn a_replicate(rt, _t: Erased, n: Obj, v: Obj) -> Obj {
        let n = n.borrow().index();
        unsafe {
            let r = alloc_array(n, n);
            for i in 0..n {
                *array_data(r).add(i) = v.clone().into_raw();
            }
            Ok(Obj::from_raw(r))
        }
    }
}
crate::prim! {
    /// `Array.propagateMark (xs : @& Array α) (ys : Array β)`: `ys`, marked linear when `xs` is.
    pub(crate) fn a_propagate_mark(rt, _a: Erased, _b: Erased, xs: Ref, ys: Obj) -> Obj {
        if !unsafe { is_marked_linear(xs.raw()) } {
            return Ok(ys);
        }
        Ok(unsafe { Obj::from_raw(super::string::mark_linear(ys.into_raw(), exclusive)) })
    }
}
crate::prim! {
    /// `Array.markLinear (xs : Array α)`.
    pub(crate) fn a_mark_linear(rt, _a: Erased, xs: Obj) -> Obj {
        Ok(unsafe { Obj::from_raw(super::string::mark_linear(xs.into_raw(), exclusive)) })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::view::Array;

    #[test]
    fn insert_remove_moves_shared_elements_once() {
        let first = Obj::ctor(0, [Obj::scalar(1)], 0);
        let last = Obj::ctor(0, [Obj::scalar(2)], 0);
        let array = Obj::<Array<Any>>::array_of([first.clone(), last.clone()].into_iter());
        let shared = array.clone();
        let array = array.insert(1, first.clone());
        assert_eq!(array.borrow().len(), 3);
        assert_eq!(array.borrow().get(1).unwrap().raw(), first.borrow().raw());
        assert_eq!(array.borrow().get(2).unwrap().raw(), last.borrow().raw());
        assert_eq!(unsafe { ref_count(first.borrow().raw()) }, 4);
        let (array, removed) = array.remove(1);
        assert_eq!(removed.borrow().raw(), first.borrow().raw());
        assert_eq!(array.borrow().len(), 2);
        assert_eq!(array.borrow().get(1).unwrap().raw(), last.borrow().raw());
        drop((array, removed, shared));
        assert_eq!(unsafe { ref_count(first.borrow().raw()) }, 1);
        assert_eq!(unsafe { ref_count(last.borrow().raw()) }, 1);
    }

    #[test]
    fn insert_respects_linear_mark() {
        if std::env::var_os("LEAP_ARRAY_LINEAR_CHILD").is_some() {
            let array = Obj::<Array<Any>>::array_of([Obj::scalar(1)].into_iter());
            let marked: Obj<Array<Any>> = unsafe { Obj::from_raw(super::super::string::mark_linear(array.into_raw(), exclusive)).cast() };
            let shared = marked.clone();
            let _ = marked.insert(0, Obj::scalar(2));
            std::hint::black_box(shared);
            panic!("shared linear array was inserted into");
        }
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .arg("insert_respects_linear_mark")
            .env("LEAP_ARRAY_LINEAR_CHILD", "1")
            .env("LEAN_ABORT_ON_NONLINEAR", "1")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&output.stderr).contains("array marked by `Array.markLinear` was used non-linearly"));
    }
}
