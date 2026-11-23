//! Lean `Name`s as objects: `anonymous` is the scalar 0, `str p s` and `num p n` are constructors 1 and 2
//! with the fields `p` and `s`/`n` and the cached hash (a computed field) as an 8-byte scalar.
use crate::obj::*;
use std::hash::{Hash, Hasher};

/// A `Name.str` or `Name.num` node, consuming its parent and component, with Lean's computed hash.
pub fn name_node(parent: O, component: O, kind: u8) -> O {
    unsafe {
        let h = if kind == 1 { string_hash(str_bytes(component)) }
            else if is_scalar(component) { unbx(component) as u64 }
            else {
                let n = mpz_value(component);
                if n.bits() <= 64 { n.iter_u64_digits().next().unwrap_or(0) } else { 17 }
            };
        let result = alloc_ctor(kind, 2, 8);
        ctor_set(result, 0, parent);
        ctor_set(result, 1, component);
        *(ctor_scalar(result, 2, 0) as *mut u64) = mix_hash(name_hash_raw(parent), h);
        result
    }
}

/// `Name.appendCore`, borrowing both names. The suffix's components retain their exact Nat values.
pub fn name_append(prefix: O, mut suffix: O) -> O {
    let mut components = Vec::new();
    unsafe {
        while !is_scalar(suffix) {
            components.push((tag(suffix), ctor_get(suffix, 1)));
            suffix = ctor_get(suffix, 0);
        }
    }
    inc(prefix);
    let mut result = prefix;
    for (kind, component) in components.into_iter().rev() {
        inc(component);
        result = name_node(result, component, kind);
    }
    result
}

/// Lean's `Name.hash` of `n`.
pub fn name_hash(n: Ref<'_>) -> u64 {
    unsafe { name_hash_raw(n.raw()) }
}

/// Lean's `Name.beq`.
#[inline(always)]
pub fn name_eq(a: Ref<'_>, b: Ref<'_>) -> bool {
    unsafe { name_eq_raw(a.raw(), b.raw()) }
}

/// Lean's `Name.quickCmp`: hash first, then components from the last component to the prefix.
pub fn name_quick_cmp(a: Ref<'_>, b: Ref<'_>) -> std::cmp::Ordering {
    unsafe { name_quick_cmp_raw(a.raw(), b.raw()) }
}

pub(crate) unsafe fn name_hash_raw(n: O) -> u64 {
    if is_scalar(n) {
        1723
    } else {
        unsafe { *(ctor_scalar(n, 2, 0) as *const u64) }
    }
}

#[inline(always)]
pub(crate) unsafe fn name_eq_raw(a: O, b: O) -> bool {
    if a == b { return true; }
    if is_scalar(a) || is_scalar(b) { return false; }
    unsafe {
        if name_hash_raw(a) != name_hash_raw(b) { return false; }
        name_eq_same_hash(a, b)
    }
}

#[inline(never)]
unsafe fn name_eq_same_hash(mut a: O, mut b: O) -> bool {
    unsafe {
        loop {
            if tag(a) != tag(b) { return false; }
            let (x, y) = (ctor_get(a, 1), ctor_get(b, 1));
            if tag(a) == 1 {
                if str_bytes(x) != str_bytes(y) {
                    return false;
                }
            } else if !nat_eq(x, y) {
                return false;
            }
            a = ctor_get(a, 0);
            b = ctor_get(b, 0);
            if a == b { return true; }
            if is_scalar(a) || is_scalar(b) || name_hash_raw(a) != name_hash_raw(b) { return false; }
        }
    }
}

unsafe fn nat_eq(x: O, y: O) -> bool {
    if is_scalar(x) || is_scalar(y) { x == y } else { unsafe { mpz_value(x) == mpz_value(y) } }
}

pub(crate) unsafe fn name_quick_cmp_raw(mut a: O, mut b: O) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    unsafe {
        if a == b { return Equal; }
        let cmp = name_hash_raw(a).cmp(&name_hash_raw(b));
        if cmp != Equal { return cmp; }
        loop {
            if a == b { return Equal; }
            if is_scalar(a) { return Less; }
            if is_scalar(b) { return Greater; }
            let cmp = match (tag(a), tag(b)) {
                (2, 2) => {
                    let (a, b) = (ctor_get(a, 1), ctor_get(b, 1));
                    if is_scalar(a) && is_scalar(b) { a.cmp(&b) }
                    else { crate::prims::num::big(a).cmp(&crate::prims::num::big(b)) }
                }
                (2, 1) => Less,
                (1, 2) => Greater,
                (1, 1) => str_bytes(ctor_get(a, 1)).cmp(str_bytes(ctor_get(b, 1))),
                _ => unreachable!("a name component"),
            };
            if cmp != Equal { return cmp; }
            a = ctor_get(a, 0);
            b = ctor_get(b, 0);
        }
    }
}

/// Lean's `Name.cmp`: equal constructor kinds compare their prefixes before their components.
/// A deeper unequal prefix replaces the component's ordering, so no traversal stack is needed.
pub unsafe fn name_cmp(mut a: O, mut b: O) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    let mut order = Equal;
    unsafe {
        loop {
            if a == b { return order; }
            if is_scalar(a) { return Less; }
            if is_scalar(b) { return Greater; }
            let next = match (tag(a), tag(b)) {
                (1, 1) => str_bytes(ctor_get(a, 1)).cmp(str_bytes(ctor_get(b, 1))),
                (2, 2) => {
                    let (x, y) = (ctor_get(a, 1), ctor_get(b, 1));
                    if is_scalar(x) && is_scalar(y) { x.cmp(&y) }
                    else { crate::prims::num::big(x).cmp(&crate::prims::num::big(y)) }
                }
                (2, 1) => return Less,
                (1, 2) => return Greater,
                _ => unreachable!("a name component"),
            };
            if next != Equal { order = next; }
            a = ctor_get(a, 0);
            b = ctor_get(b, 0);
        }
    }
}

/// The components of a name, outermost last.
pub enum Comp<'a> {
    Str(&'a str),
    Num(u64),
}
pub unsafe fn components<'a>(mut n: O) -> Vec<Comp<'a>> {
    let mut v = Vec::new();
    unsafe {
        while !is_scalar(n) {
            let c = ctor_get(n, 1);
            v.push(if tag(n) == 1 { Comp::Str(str_ref(c)) } else { Comp::Num(if is_scalar(c) { unbx(c) as u64 } else { u64::MAX }) });
            n = ctor_get(n, 0);
        }
    }
    v.reverse();
    v
}

/// The name as Lean prints it without escaping: components joined by dots.
pub fn name_string(n: O) -> String {
    let mut size = 0;
    let mut node = n;
    unsafe {
        while !is_scalar(node) {
            let c = ctor_get(node, 1);
            size += 1 + if tag(node) == 1 { str_bytes(c).len() }
                else { (if is_scalar(c) { unbx(c) as u64 } else { u64::MAX }).max(1).ilog10() as usize + 1 };
            node = ctor_get(node, 0);
        }
    }
    if size <= 1 { return "[anonymous]".into(); }
    // Names link from the last component to the first. Fill one allocation in that order.
    let mut bytes = vec![0; size - 1];
    let mut end = bytes.len();
    node = n;
    unsafe {
        while !is_scalar(node) {
            let c = ctor_get(node, 1);
            if tag(node) == 1 {
                let part = str_bytes(c);
                end -= part.len();
                bytes[end..end + part.len()].copy_from_slice(part);
            } else {
                let mut k = if is_scalar(c) { unbx(c) as u64 } else { u64::MAX };
                loop {
                    end -= 1;
                    bytes[end] = b'0' + (k % 10) as u8;
                    k /= 10;
                    if k == 0 { break; }
                }
            }
            node = ctor_get(node, 0);
            if !is_scalar(node) { end -= 1; bytes[end] = b'.'; }
        }
    }
    // Components are UTF-8 strings or decimal numerals, separated by ASCII dots.
    unsafe { String::from_utf8_unchecked(bytes) }
}

/// A name as a hash-map key, compared structurally.
#[derive(Clone, Copy)]
pub struct NameKey(pub O);
impl Hash for NameKey {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(unsafe { name_hash_raw(self.0) })
    }
}
impl PartialEq for NameKey {
    fn eq(&self, o: &Self) -> bool {
        unsafe { name_eq_raw(self.0, o.0) }
    }
}
impl Eq for NameKey {}

/// Lean's `String.hash` (`lean_string_hash`, MurmurHash64A with seed 11).
pub fn string_hash(s: &[u8]) -> u64 {
    murmur_hash_64a(s, 11)
}

pub fn murmur_hash_64a(key: &[u8], seed: u64) -> u64 {
    let m: u64 = 0xc6a4a7935bd1e995;
    let r = 47;
    let len = key.len();
    let mut h: u64 = seed ^ (len as u64).wrapping_mul(m);
    let nblocks = len / 8;
    for i in 0..nblocks {
        let mut k = u64::from_le_bytes(key[i * 8..i * 8 + 8].try_into().unwrap());
        k = k.wrapping_mul(m);
        k ^= k >> r;
        k = k.wrapping_mul(m);
        h ^= k;
        h = h.wrapping_mul(m);
    }
    let tail = &key[nblocks * 8..];
    let rem = len & 7;
    if rem >= 7 { h ^= (tail[6] as u64) << 48; }
    if rem >= 6 { h ^= (tail[5] as u64) << 40; }
    if rem >= 5 { h ^= (tail[4] as u64) << 32; }
    if rem >= 4 { h ^= (tail[3] as u64) << 24; }
    if rem >= 3 { h ^= (tail[2] as u64) << 16; }
    if rem >= 2 { h ^= (tail[1] as u64) << 8; }
    if rem >= 1 {
        h ^= tail[0] as u64;
        h = h.wrapping_mul(m);
    }
    h ^= h >> r;
    h = h.wrapping_mul(m);
    h ^= h >> r;
    h
}

/// Lean's `mixHash` (`lean_uint64_mix_hash`, `hash(u64, u64)` of `runtime/hash.h`).
pub fn mix_hash(mut h: u64, mut k: u64) -> u64 {
    let m: u64 = 0xc6a4a7935bd1e995;
    let r = 47;
    k = k.wrapping_mul(m);
    k ^= k >> r;
    k ^= m;
    h ^= k;
    h = h.wrapping_mul(m);
    h
}

/// `Name.str p s` (consumes `p`), with Lean's hash: `mixHash p.hash s.hash`.
pub fn mk_name_str(p: O, s: &str) -> O {
    unsafe {
        let o = alloc_ctor(1, 2, 8);
        let h = mix_hash(name_hash_raw(p), string_hash(s.as_bytes()));
        ctor_set(o, 0, p);
        ctor_set(o, 1, mk_string(s));
        *(ctor_scalar(o, 2, 0) as *mut u64) = h;
        o
    }
}

/// `Name.num p k` (consumes `p`).
pub fn mk_name_num(p: O, k: usize) -> O {
    unsafe {
        let o = alloc_ctor(2, 2, 8);
        let h = mix_hash(name_hash_raw(p), k as u64);
        ctor_set(o, 0, p);
        ctor_set(o, 1, bx(k));
        *(ctor_scalar(o, 2, 0) as *mut u64) = h;
        o
    }
}

/// `Name.str` in immutable-cache storage, consuming its prefix.
pub fn mk_cached_name_str(p: O, s: &str) -> O {
    unsafe {
        let o = alloc_cached_ctor(1, 2, 8);
        let h = mix_hash(name_hash_raw(p), string_hash(s.as_bytes()));
        ctor_set(o, 0, p);
        ctor_set(o, 1, mk_cached_string(s));
        *(ctor_scalar(o, 2, 0) as *mut u64) = h;
        o
    }
}

/// `Name.num` in immutable-cache storage, consuming its prefix.
pub fn mk_cached_name_num(p: O, k: usize) -> O {
    unsafe {
        let o = alloc_cached_ctor(2, 2, 8);
        let h = mix_hash(name_hash_raw(p), k as u64);
        ctor_set(o, 0, p);
        ctor_set(o, 1, bx(k));
        *(ctor_scalar(o, 2, 0) as *mut u64) = h;
        o
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefix_comparison_matches_recursive_lean_order() {
        unsafe fn reference(a: O, b: O) -> std::cmp::Ordering {
            use std::cmp::Ordering::*;
            unsafe {
                if is_scalar(a) { return if is_scalar(b) { Equal } else { Less }; }
                if is_scalar(b) { return Greater; }
                match (tag(a), tag(b)) {
                    (1, 2) => Greater,
                    (2, 1) => Less,
                    (kind, _) => reference(ctor_get(a, 0), ctor_get(b, 0)).then_with(|| {
                        let (x, y) = (ctor_get(a, 1), ctor_get(b, 1));
                        if kind == 1 { str_bytes(x).cmp(str_bytes(y)) }
                        else { crate::prims::num::big(x).cmp(&crate::prims::num::big(y)) }
                    }),
                }
            }
        }
        let mut names = vec![bx(0)];
        for i in 0..128 {
            let parent = names[i / 4];
            inc(parent);
            names.push(match i % 4 {
                0 => mk_name_str(parent, "α"),
                1 => mk_name_str(parent, "a"),
                2 => mk_name_num(parent, i),
                _ => name_node(parent, crate::prims::num::mk_nat(num_bigint::BigInt::from(i) << 96), 2),
            });
        }
        for &a in &names {
            for &b in &names { assert_eq!(unsafe { name_cmp(a, b) }, unsafe { reference(a, b) }); }
        }
        for name in names { dec(name); }
    }

    #[test]
    fn name_text_matches_component_formatting() {
        fn reference(n: O) -> String {
            let parts: Vec<String> = unsafe { components(n) }.iter().map(|part| match part {
                Comp::Str(s) => (*s).into(), Comp::Num(n) => n.to_string(),
            }).collect();
            let text = parts.join(".");
            if text.is_empty() { "[anonymous]".into() } else { text }
        }
        let mut n = bx(0);
        assert_eq!(name_string(n), reference(n));
        for k in 0..256 {
            n = match k % 5 {
                0 => mk_name_str(n, ""),
                1 => mk_name_str(n, "α.日本語"),
                2 => mk_name_num(n, 0),
                3 => mk_name_num(n, usize::MAX >> 1),
                _ => mk_name_str(n, "component"),
            };
            assert_eq!(name_string(n), reference(n));
        }
        n = name_node(n, crate::prims::num::mk_nat(num_bigint::BigInt::from(1u64) << 96), 2);
        assert_eq!(name_string(n), reference(n));
        dec(n);
    }

    #[test]
    fn equality_checks_components_after_hash_collisions() {
        unsafe {
            let a = mk_name_str(mk_name_num(bx(0), 17), "a");
            let same = mk_name_str(mk_name_num(bx(0), 17), "a");
            let different_parent = mk_name_str(mk_name_num(bx(0), 18), "a");
            let different_component = mk_name_str(mk_name_num(bx(0), 17), "b");
            let different_tag = mk_name_num(mk_name_num(bx(0), 17), 1);
            for n in [different_parent, different_component, different_tag] {
                *(ctor_scalar(n, 2, 0) as *mut u64) = name_hash_raw(a);
            }
            let names = [bx(0), a, same, different_parent, different_component, different_tag];
            for (i, &left) in names.iter().enumerate() {
                for (j, &right) in names.iter().enumerate() {
                    let expected = i == j || (i == 1 && j == 2) || (i == 2 && j == 1);
                    assert_eq!(name_eq_raw(left, right), expected, "{i}, {j}");
                }
            }
            for n in names { dec(n); }
        }
    }
}
