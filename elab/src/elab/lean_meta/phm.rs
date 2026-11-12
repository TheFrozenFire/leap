//! Lean's persistent hash maps (`PersistentHashMap`, and `PersistentHashSet` over one), read in place: the
//! entries one map has that another lacks, skipping the subtrees the two share. A map is its root node:
//! `entries` (tag 0: an array of `entry k v` (tag 0), `ref node` (tag 1) or `null` (a scalar)) or `collision`
//! (tag 1: keys, values).
use lean_rt::obj::*;

/// A borrowed entry along Lean's five-bit hash path, with collision keys compared in array order.
pub unsafe fn phm_find<E>(mut node: O, mut hash: u64, mut equal: impl FnMut(O) -> Result<bool, E>) -> Result<Option<(O, O)>, E> {
    unsafe {
        loop {
            if tag(node) == 0 {
                let entries = ctor_get(node, 0);
                let i = (hash & 31) as usize;
                assert!(i < array_size(entries));
                let entry = array_get(entries, i);
                if is_scalar(entry) { return Ok(None); }
                if tag(entry) == 0 {
                    let key = ctor_get(entry, 0);
                    return Ok(if equal(key)? { Some((key, ctor_get(entry, 1))) } else { None });
                }
                node = ctor_get(entry, 0);
                hash >>= 5;
            } else {
                let (keys, values) = (ctor_get(node, 0), ctor_get(node, 1));
                for i in 0..array_size(keys) {
                    let key = array_get(keys, i);
                    if equal(key)? { return Ok(Some((key, array_get(values, i)))); }
                }
                return Ok(None);
            }
        }
    }
}

pub unsafe fn phm_empty(n: O) -> bool {
    let mut v = Vec::new();
    unsafe { phm_all(n, &mut v) };
    v.is_empty()
}

pub unsafe fn phm_all(n: O, out: &mut Vec<(O, O)>) {
    unsafe {
        if tag(n) == 0 {
            let es = ctor_get(n, 0);
            for i in 0..array_size(es) {
                let e = array_get(es, i);
                if is_scalar(e) {
                    continue;
                }
                if tag(e) == 0 {
                    out.push((ctor_get(e, 0), ctor_get(e, 1)));
                } else {
                    phm_all(ctor_get(e, 0), out);
                }
            }
        } else {
            let (ks, vs) = (ctor_get(n, 0), ctor_get(n, 1));
            for i in 0..array_size(ks) {
                out.push((array_get(ks, i), array_get(vs, i)));
            }
        }
    }
}

/// The entries of node `new` that node `old` lacks or maps to another value (`(key, new value, old value)`),
/// skipping subtrees the two share; `removed` when `old` has keys `new` lacks.
pub unsafe fn phm_diff(old: Option<O>, new: O, eq: &impl Fn(O, O) -> bool, out: &mut Vec<(O, O, Option<O>)>, removed: &mut bool) {
    unsafe {
        if old == Some(new) {
            return;
        }
        if let Some(o) = old
            && tag(o) == 0
            && tag(new) == 0
            && array_size(ctor_get(o, 0)) == array_size(ctor_get(new, 0))
        {
            let (eo, en) = (ctor_get(o, 0), ctor_get(new, 0));
            for i in 0..array_size(en) {
                let (a, b) = (array_get(eo, i), array_get(en, i));
                if a == b {
                    continue;
                }
                if !is_scalar(a) && !is_scalar(b) && tag(a) == 1 && tag(b) == 1 {
                    phm_diff(Some(ctor_get(a, 0)), ctor_get(b, 0), eq, out, removed);
                    continue;
                }
                let (mut xa, mut xb) = (Vec::new(), Vec::new());
                entry_all(a, &mut xa);
                entry_all(b, &mut xb);
                diff_lists(&xa, &xb, eq, out, removed);
            }
            return;
        }
        let (mut xa, mut xb) = (Vec::new(), Vec::new());
        if let Some(o) = old {
            phm_all(o, &mut xa);
        }
        phm_all(new, &mut xb);
        diff_lists(&xa, &xb, eq, out, removed);
    }
}

unsafe fn entry_all(e: O, out: &mut Vec<(O, O)>) {
    unsafe {
        if is_scalar(e) {
            return;
        }
        if tag(e) == 0 {
            out.push((ctor_get(e, 0), ctor_get(e, 1)));
        } else {
            phm_all(ctor_get(e, 0), out);
        }
    }
}

fn diff_lists(a: &[(O, O)], b: &[(O, O)], eq: &impl Fn(O, O) -> bool, out: &mut Vec<(O, O, Option<O>)>, removed: &mut bool) {
    for &(k, v) in b {
        match a.iter().find(|(k2, _)| eq(*k2, k)) {
            Some(&(_, w)) if w == v => {}
            Some(&(_, w)) => out.push((k, v, Some(w))),
            None => out.push((k, v, None)),
        }
    }
    if a.iter().any(|(k, _)| !b.iter().any(|(k2, _)| eq(*k2, *k))) {
        *removed = true;
    }
}

