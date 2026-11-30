//! `String`, `Char` lists and `ByteArray`: `runtime/object.cpp`'s string functions and `lean.h`'s inline
//! ones. Positions are byte offsets.
use super::num::{big, mk_nat_u64};
use crate::interp::R;
use crate::name::string_hash;
use crate::obj::*;
use crate::typed::Erased;
use std::ptr;

const DEFAULT_CHAR: u32 = 'A' as u32;

/// A new value, owned by the caller.
fn o(x: O) -> R<Obj> {
    Ok(unsafe { Obj::from_raw(x) })
}

pub fn mk_string_bytes(s: &[u8]) -> O {
    let n = String::from_utf8_lossy(s).chars().count();
    unsafe { alloc_string_cap(s, s.len() + 1, n) }
}

/// `lean_mk_string_from_bytes`: a string of `s`, each invalid UTF-8 sequence (a byte that starts no valid character,
/// with the continuation bytes after it) replaced by U+FFFD.
pub fn mk_string_from_bytes(s: &[u8]) -> O {
    let (mut v, mut n, mut i) = (Vec::with_capacity(s.len()), 0, 0);
    while i < s.len() {
        match char_len(s, i) {
            Some(k) => {
                v.extend_from_slice(&s[i..i + k]);
                i += k;
            }
            None => {
                v.extend_from_slice("\u{fffd}".as_bytes());
                i += 1;
                while i < s.len() && s[i] & 0xc0 == 0x80 {
                    i += 1;
                }
            }
        }
        n += 1;
    }
    unsafe { alloc_string_cap(&v, v.len() + 1, n) }
}
/// `validate_utf8_one`: the length of the valid character at byte `i` of `s`, if one starts there.
fn char_len(s: &[u8], i: usize) -> Option<usize> {
    let c = s[i];
    let k = if c & 0x80 == 0 { 1 } else if c & 0xe0 == 0xc0 { 2 } else if c & 0xf0 == 0xe0 { 3 } else if c & 0xf8 == 0xf0 { 4 } else { return None };
    if k == 1 { Some(1) } else if i + k <= s.len() && s[i + 1..i + k].iter().all(|b| b & 0xc0 == 0x80) && get_at(s, i).is_some() { Some(k) } else { None }
}
fn first_byte(c: u8) -> bool {
    c & 0x80 == 0 || c & 0xe0 == 0xc0 || c & 0xf0 == 0xe0 || c & 0xf8 == 0xf0
}

/// `lean_string_utf8_get_core`: the character at byte `i`, if it decodes.
fn get_at(s: &[u8], i: usize) -> Option<u32> {
    let size = s.len();
    let c = s[i] as u32;
    if c & 0x80 == 0 {
        return Some(c);
    }
    if c & 0xe0 == 0xc0 && i + 1 < size {
        let r = ((c & 0x1f) << 6) | (s[i + 1] as u32 & 0x3f);
        if r >= 0x80 {
            return Some(r);
        }
    }
    if c & 0xf0 == 0xe0 && i + 2 < size {
        let r = ((c & 0x0f) << 12) | ((s[i + 1] as u32 & 0x3f) << 6) | (s[i + 2] as u32 & 0x3f);
        if r >= 0x800 && !(0xd800..=0xdfff).contains(&r) {
            return Some(r);
        }
    }
    if c & 0xf8 == 0xf0 && i + 3 < size {
        let r = ((c & 0x07) << 18) | ((s[i + 1] as u32 & 0x3f) << 12) | ((s[i + 2] as u32 & 0x3f) << 6) | (s[i + 3] as u32 & 0x3f);
        if (0x10000..=0x10ffff).contains(&r) {
            return Some(r);
        }
    }
    None
}

fn push_char(v: &mut Vec<u8>, c: u32) {
    let ch = char::from_u32(c).unwrap_or('\u{fffd}');
    let mut buf = [0u8; 4];
    v.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
}

/// `s` with room for `extra` more bytes, unshared (consumes `s`).
unsafe fn exclusive_with_room(s: O, extra: usize) -> O {
    unsafe {
        let required = str_size(s) + extra;
        if is_exclusive(s) {
            let capacity = str_cap(s);
            if capacity >= required {
                return s;
            }
            copy_string(s, capacity + required)
        } else {
            // A copy of a shared string sizes its storage from its contents.
            copy_shared_string(s, 2 * required)
        }
    }
}

unsafe fn copy_string(s: O, capacity: usize) -> O {
    unsafe {
        let r = alloc_string_cap(str_bytes(s), capacity, str_len(s));
        carry_linear_mark(s, r);
        dec(s);
        r
    }
}

unsafe fn copy_shared_string(s: O, capacity: usize) -> O {
    unsafe {
        check_linear(s, "string marked by `String.markLinear`");
        copy_string(s, capacity)
    }
}

/// Append `t`'s bytes (`n` characters) to `s` (consumed).
pub(crate) unsafe fn append_bytes(s: O, t: &[u8], n: usize, reserve: usize) -> O {
    unsafe {
        let r = exclusive_with_room(s, reserve);
        let p = r as *mut u8;
        let size = str_size(r);
        ptr::copy_nonoverlapping(t.as_ptr(), p.add(32 + size - 1), t.len());
        *p.add(32 + size - 1 + t.len()) = 0;
        *(p.add(8) as *mut usize) = size + t.len();
        *(p.add(24) as *mut usize) = str_len(r) + n;
        r
    }
}

/// The bytes of a borrowed string.
fn bytes<'a>(s: Ref<'a>) -> &'a [u8] {
    unsafe { str_bytes(s.raw()) }
}

crate::prim! {
    pub(crate) fn s_push(rt, s: Obj, c: u32) -> Obj {
        let mut v = Vec::new();
        push_char(&mut v, c);
        o(unsafe { append_bytes(s.into_raw(), &v, 1, 5) })
    }
}
crate::prim! {
    /// `String.append (s) (t : @& String)`.
    pub(crate) fn s_append(rt, s: Obj, t: Ref) -> Obj {
        let (b, n) = (bytes(t).to_vec(), unsafe { str_len(t.raw()) });
        o(unsafe { append_bytes(s.into_raw(), &b, n, b.len()) })
    }
}
crate::prim! {
    /// `String.pushn (s) (c) (n)`.
    pub(crate) fn s_pushn(rt, s: Obj, c: u32, n: Obj) -> Obj {
        let n = big(n.borrow().raw()).try_into().unwrap_or(0usize);
        let mut v = Vec::new();
        for _ in 0..n {
            push_char(&mut v, c);
        }
        o(unsafe { append_bytes(s.into_raw(), &v, n, v.len()) })
    }
}
crate::prim! {
    pub(crate) fn s_byte_size(rt, s: Ref) -> Obj {
        o(bx(bytes(s).len()))
    }
}
crate::prim! {
    pub(crate) fn s_length(rt, s: Ref) -> Obj {
        o(bx(unsafe { str_len(s.raw()) }))
    }
}
/// The character at byte `i` of `s`, or the default character.
fn get(s: Ref, i: Ref) -> R<u32> {
    let s = bytes(s);
    let i = i.index();
    Ok(if i >= s.len() { DEFAULT_CHAR } else { get_at(s, i).unwrap_or(DEFAULT_CHAR) })
}
crate::prim! {
    /// `String.Pos.Raw.get (s : @& String) (p : @& Pos.Raw)`.
    pub(crate) fn s_get(rt, s: Ref, i: Ref) -> u32 {
        get(s, i)
    }
}
crate::prim! {
    /// `String.Pos.Raw.get' (s : @& String) (p : @& Pos.Raw) (h)` and `String.decodeChar`.
    pub(crate) fn s_get_h(rt, s: Ref, i: Ref, _h: Erased) -> u32 {
        get(s, i)
    }
}
crate::prim! {
    pub(crate) fn s_get_opt(rt, s: Ref, i: Ref) -> Obj {
        let s = bytes(s);
        let i = i.index();
        if i >= s.len() {
            return o(bx(0));
        }
        match get_at(s, i) {
            Some(c) => unsafe {
                let r = alloc_ctor(1, 1, 0);
                ctor_set(r, 0, bx(c as usize));
                o(r)
            },
            None => o(bx(0)),
        }
    }
}
/// The position after the character at `p` in `s`.
fn next(s: Ref, p: Ref) -> R<Obj> {
    let s = bytes(s);
    let p = p.raw();
    if !is_scalar(p) {
        return o(super::num::mk_nat(big(p) + 1));
    }
    let i = unbx(p);
    if i >= s.len() {
        return o(mk_nat_u64(i as u64 + 1));
    }
    let c = s[i];
    let k = if c & 0x80 == 0 { 1 } else if c & 0xe0 == 0xc0 { 2 } else if c & 0xf0 == 0xe0 { 3 } else if c & 0xf8 == 0xf0 { 4 } else { 1 };
    o(bx(i + k))
}
crate::prim! {
    /// `String.Pos.Raw.next (s : @& String) (p : @& Pos.Raw)`.
    pub(crate) fn s_next(rt, s: Ref, p: Ref) -> Obj {
        next(s, p)
    }
}
crate::prim! {
    /// `String.Pos.Raw.next' (s : @& String) (p : @& Pos.Raw) (h)` and `String.Pos.next`.
    pub(crate) fn s_next_h(rt, s: Ref, p: Ref, _h: Erased) -> Obj {
        next(s, p)
    }
}
crate::prim! {
    pub(crate) fn s_prev(rt, s: Ref, p: Ref) -> Obj {
        let s = bytes(s);
        let p = p.raw();
        if !is_scalar(p) {
            return o(super::num::mk_nat(big(p) - 1));
        }
        let mut i = unbx(p);
        if i == 0 {
            return o(bx(0));
        }
        if i > s.len() {
            return o(bx(i - 1));
        }
        i -= 1;
        while !first_byte(s[i]) {
            i -= 1;
        }
        o(bx(i))
    }
}
crate::prim! {
    pub(crate) fn s_at_end(rt, s: Ref, p: Ref) -> bool {
        Ok(p.index() >= bytes(s).len())
    }
}
crate::prim! {
    pub(crate) fn s_is_valid_pos(rt, s: Ref, p: Ref) -> bool {
        let s = bytes(s);
        if !p.is_scalar() {
            return Ok(false);
        }
        let i = p.unbox();
        Ok(i == s.len() || (i < s.len() && first_byte(s[i])))
    }
}
crate::prim! {
    pub(crate) fn s_extract(rt, s: Ref, b: Ref, e: Ref) -> Obj {
        let s = bytes(s);
        let (bb, mut e) = (b.index(), e.index());
        let sz = s.len();
        if bb >= e || bb >= sz || !first_byte(s[bb]) {
            return o(mk_string(""));
        }
        if e > sz {
            e = sz;
        }
        if e < sz && !first_byte(s[e]) {
            e = sz;
        }
        o(mk_string_bytes(&s[bb..e]))
    }
}
crate::prim! {
    pub(crate) fn s_extract_fast(rt, s: Ref, b: Ref, e: Ref) -> Obj {
        let s = bytes(s);
        let (bb, e) = (b.unbox(), e.unbox());
        if bb >= e { o(mk_string("")) } else { o(mk_string_bytes(&s[bb..e])) }
    }
}
/// `s` with the character at byte `p` replaced by `c` (`s` consumed), or `s` when `p` is no character's start.
fn set(s: Obj, p: Ref, c: u32) -> R<Obj> {
    let b = bytes(s.borrow());
    if !p.is_scalar() || p.unbox() >= b.len() || !first_byte(b[p.unbox()]) {
        return Ok(s);
    }
    let i = p.unbox();
    let k = match b[i] {
        c if c & 0x80 == 0 => 1,
        c if c & 0xe0 == 0xc0 => 2,
        c if c & 0xf0 == 0xe0 => 3,
        _ => 4,
    };
    let mut v = b[..i].to_vec();
    push_char(&mut v, c);
    v.extend_from_slice(&b[(i + k).min(b.len())..]);
    let s = s.into_raw();
    unsafe {
        if !is_exclusive(s) {
            check_linear(s, "string marked by `String.markLinear`");
        }
        let r = mk_string_bytes(&v);
        carry_linear_mark(s, r);
        dec(s);
        o(r)
    }
}
crate::prim! {
    /// `String.Pos.Raw.set (s) (p : @& Pos.Raw) (c)`.
    pub(crate) fn s_set(rt, s: Obj, p: Ref, c: u32) -> Obj {
        set(s, p, c)
    }
}
crate::prim! {
    /// `String.Pos.set (s) (p : s.Pos) (c) (h)`.
    pub(crate) fn s_pos_set(rt, s: Obj, p: Obj, c: u32, _h: Erased) -> Obj {
        set(s, p.borrow(), c)
    }
}
crate::prim! {
    /// `String.getUTF8Byte (s : @& String) (p) (h)`.
    pub(crate) fn s_get_byte(rt, s: Ref, p: Obj, _h: Erased) -> u8 {
        Ok(bytes(s)[p.borrow().unbox()])
    }
}
crate::prim! {
    pub(crate) fn s_eq(rt, s: Ref, t: Ref) -> bool {
        Ok(bytes(s) == bytes(t))
    }
}
crate::prim! {
    pub(crate) fn s_lt(rt, s: Ref, t: Ref) -> bool {
        Ok(bytes(s) < bytes(t))
    }
}
crate::prim! {
    pub(crate) fn s_compare(rt, s: Ref, t: Ref) -> u8 {
        Ok(match bytes(s).cmp(bytes(t)) {
            std::cmp::Ordering::Less => 0,
            std::cmp::Ordering::Equal => 1,
            std::cmp::Ordering::Greater => 2,
        })
    }
}
crate::prim! {
    pub(crate) fn s_hash(rt, s: Ref) -> u64 {
        Ok(string_hash(bytes(s)))
    }
}
crate::prim! {
    /// `memcmpStr (x y : @& String) (l r n : @& Pos.Raw) (h₁) (h₂)`.
    pub(crate) fn s_memcmp(rt, x: Ref, y: Ref, l: Ref, r: Ref, n: Ref, _h1: Erased, _h2: Erased) -> bool {
        let (x, y) = (bytes(x), bytes(y));
        let (l, r, n) = (l.unbox(), r.unbox(), n.unbox());
        Ok(x[l..l + n] == y[r..r + n])
    }
}
crate::prim! {
    /// `String.toList` consumes the string.
    pub(crate) fn s_data(rt, s: Obj) -> Obj {
        let chars: Vec<char> = s.borrow().str().chars().collect();
        drop(s);
        let mut l = bx(0);
        for c in chars.into_iter().rev() {
            unsafe {
                let n = alloc_ctor(1, 2, 0);
                ctor_set(n, 0, bx(c as usize));
                ctor_set(n, 1, l);
                l = n;
            }
        }
        o(l)
    }
}
crate::prim! {
    /// `String.ofList` consumes the list.
    pub(crate) fn s_mk(rt, l: Obj) -> Obj {
        let mut c = l.borrow();
        let mut v = Vec::new();
        while !c.is_scalar() {
            push_char(&mut v, c.field(0).unbox() as u32);
            c = c.field(1);
        }
        o(mk_string_bytes(&v))
    }
}
crate::prim! {
    pub(crate) fn s_of_usize(rt, n: usize) -> Obj {
        o(mk_string(&n.to_string()))
    }
}
crate::prim! {
    pub(crate) fn s_to_utf8(rt, s: Ref) -> Obj {
        o(mk_byte_array(bytes(s)))
    }
}
crate::prim! {
    /// `String.ofByteArray (b) (h)` consumes the byte array.
    pub(crate) fn s_from_utf8(rt, b: Obj, _h: Erased) -> Obj {
        o(mk_string_bytes(unsafe { byte_array(b.borrow().raw()) }))
    }
}
crate::prim! {
    pub(crate) fn s_validate_utf8(rt, b: Ref) -> bool {
        Ok(std::str::from_utf8(unsafe { byte_array(b.raw()) }).is_ok())
    }
}
crate::prim! {
    /// `String.Internal.isEmpty (s)`.
    pub(crate) fn s_is_empty(rt, s: Obj) -> bool {
        Ok(bytes(s.borrow()).is_empty())
    }
}

pub fn mk_byte_array(s: &[u8]) -> O {
    unsafe {
        let r = alloc_sarray(1, s.len(), s.len());
        ptr::copy_nonoverlapping(s.as_ptr(), sarray_data(r), s.len());
        r
    }
}
pub unsafe fn byte_array<'a>(o: O) -> &'a [u8] {
    unsafe { std::slice::from_raw_parts(sarray_data(o), array_size(o)) }
}
/// A copy of the scalar array `o` (consumed) with capacity `cap`, carrying its linearity mark.
unsafe fn sarray_copy(o: O, cap: usize) -> O {
    unsafe {
        if !is_exclusive(o) {
            check_linear(o, "scalar array marked by `markLinear`");
        }
        let (n, elem) = (array_size(o), sarray_elem(o));
        let r = alloc_sarray(elem, n, cap.max(n));
        carry_linear_mark(o, r);
        ptr::copy_nonoverlapping(sarray_data(o), sarray_data(r), elem * n);
        dec(o);
        r
    }
}
/// The scalar array `o` unshared with room for `extra` more elements (consumes `o`).
unsafe fn sarray_exclusive(o: O, extra: usize) -> O {
    unsafe {
        let (n, cap) = (array_size(o), array_cap(o));
        if is_exclusive(o) && cap >= n + extra {
            return o;
        }
        sarray_copy(o, if cap >= n + extra { cap } else { (n + extra).max(2 * cap).max(8) })
    }
}
crate::prim! {
    pub(crate) fn ba_size(rt, b: Ref) -> Obj {
        o(bx(b.array_size()))
    }
}
crate::prim! {
    pub(crate) fn ba_usize(rt, b: Ref) -> usize {
        Ok(b.array_size())
    }
}
/// Byte `i` of `b`, or `0` out of bounds.
fn get_byte(b: Ref, i: Ref) -> R<u8> {
    let s = unsafe { byte_array(b.raw()) };
    let i = i.index();
    Ok(if i < s.len() { s[i] } else { 0 })
}
crate::prim! {
    /// `ByteArray.get! (a : @& ByteArray) (i : @& Nat)`.
    pub(crate) fn ba_get(rt, b: Ref, i: Ref) -> u8 {
        get_byte(b, i)
    }
}
crate::prim! {
    /// `ByteArray.get (a : @& ByteArray) (i : @& Nat) (h)`.
    pub(crate) fn ba_fget(rt, b: Ref, i: Ref, _h: Erased) -> u8 {
        get_byte(b, i)
    }
}
crate::prim! {
    pub(crate) fn ba_uget(rt, b: Ref, i: usize, _h: Erased) -> u8 {
        Ok(unsafe { byte_array(b.raw()) }[i])
    }
}
crate::prim! {
    pub(crate) fn ba_empty(rt, c: Ref) -> Obj {
        let cap = c.index().min(1 << 30);
        o(unsafe { alloc_sarray(1, 0, cap) })
    }
}
crate::prim! {
    pub(crate) fn ba_push(rt, b: Obj, v: u8) -> Obj {
        unsafe {
            let r = sarray_exclusive(b.into_raw(), 1);
            let n = array_size(r);
            *sarray_data(r).add(n) = v;
            set_array_size(r, n + 1);
            o(r)
        }
    }
}
/// `b` with byte `i` replaced by `v` (`b` consumed), or as it is out of bounds.
fn set_byte(b: Obj, i: Ref, v: u8) -> R<Obj> {
    let i = i.index();
    if i >= b.borrow().array_size() {
        return Ok(b);
    }
    unsafe {
        let r = sarray_exclusive(b.into_raw(), 0);
        *sarray_data(r).add(i) = v;
        o(r)
    }
}
crate::prim! {
    /// `ByteArray.set! (a) (i : @& Nat) (v)`.
    pub(crate) fn ba_set(rt, b: Obj, i: Ref, v: u8) -> Obj {
        set_byte(b, i, v)
    }
}
crate::prim! {
    /// `ByteArray.set (a) (i : @& Nat) (v) (h)`.
    pub(crate) fn ba_fset(rt, b: Obj, i: Ref, v: u8, _h: Erased) -> Obj {
        set_byte(b, i, v)
    }
}
crate::prim! {
    pub(crate) fn ba_uset(rt, b: Obj, i: usize, v: u8, _h: Erased) -> Obj {
        unsafe {
            let r = sarray_exclusive(b.into_raw(), 0);
            *sarray_data(r).add(i) = v;
            o(r)
        }
    }
}
crate::prim! {
    /// `ByteArray.copySlice (src : @& ByteArray) (srcOff) (dest) (destOff) (len) (exact)`: `dest` with `len` bytes of
    /// `src` from `srcOff` on written at `destOff`, both clamped to the arrays; `exact` asks for no spare capacity
    /// when `dest` grows.
    pub(crate) fn ba_copy_slice(rt, src: Ref, src_off: Obj, dest: Obj, dest_off: Obj, len: Obj, exact: u8) -> Obj {
        let ssz = src.array_size();
        let so = src_off.borrow().index();
        if so > ssz {
            return Ok(dest);
        }
        let len = len.borrow().index().min(ssz - so);
        let dsz = dest.borrow().array_size();
        let doff = dest_off.borrow().index().min(dsz);
        let n = dsz.max(doff + len);
        unsafe {
            let d = dest.into_raw();
            let r = if array_cap(d) < n { sarray_copy(d, if exact != 0 { n } else { 2 * n }) } else { sarray_exclusive(d, 0) };
            ptr::copy(sarray_data(src.raw()).add(so), sarray_data(r).add(doff), len);
            set_array_size(r, n);
            o(r)
        }
    }
}
crate::prim! {
    pub(crate) fn ba_hash(rt, b: Ref) -> u64 {
        Ok(string_hash(unsafe { byte_array(b.raw()) }))
    }
}
crate::prim! {
    /// `ByteArray.mk` consumes an `Array UInt8`.
    pub(crate) fn ba_mk(rt, a: Obj) -> Obj {
        let a = a.borrow();
        let v: Vec<u8> = (0..a.array_size()).map(|i| a.array_get(i).unbox() as u8).collect();
        o(mk_byte_array(&v))
    }
}
crate::prim! {
    /// `ByteArray.data` consumes the byte array.
    pub(crate) fn ba_data(rt, b: Obj) -> Obj {
        unsafe {
            let s = byte_array(b.borrow().raw());
            let r = alloc_array(s.len(), s.len());
            for (i, c) in s.iter().enumerate() {
                *array_data(r).add(i) = bx(*c as usize);
            }
            o(r)
        }
    }
}
crate::prim! {
    /// `String.getUtf8Byte (s) (p) (h)` consumes the string.
    pub(crate) fn s_get_byte_own(rt, s: Obj, p: Obj, _h: Erased) -> u8 {
        Ok(bytes(s.borrow())[p.borrow().unbox()])
    }
}
crate::prim! {
    /// `String.Internal.ugetUTF8Byte (s : @& String) (i : USize) (h)`.
    pub(crate) fn s_uget_byte(rt, s: Ref, i: usize, _h: Erased) -> u8 {
        Ok(bytes(s)[i])
    }
}
crate::prim! {
    /// `String.get!`: the character at byte `i`, or a panic and the default character when `i` is no character's
    /// start.
    pub(crate) fn s_get_bang(rt, s: Ref, i: Ref) -> u32 {
        let s = bytes(s);
        let c = if i.is_scalar() && i.unbox() < s.len() { get_at(s, i.unbox()) } else { None };
        match c {
            Some(c) => Ok(c),
            None => {
                super::io::eprintln(rt, "Error: invalid `String.Pos` at `String.get!`")?;
                Ok(DEFAULT_CHAR)
            }
        }
    }
}
crate::prim! {
    /// `String.toByteArray` consumes the string.
    pub(crate) fn s_to_utf8_own(rt, s: Obj) -> Obj {
        o(mk_byte_array(bytes(s.borrow())))
    }
}
crate::prim! {
    /// `String.markLinear`.
    pub(crate) fn s_mark_linear(rt, s: Obj) -> Obj {
        o(unsafe { mark_string_linear(s.into_raw()) })
    }
}
crate::prim! {
    /// `String.propagateMark (src : @& String) (dst)`: `dst`, marked linear when `src` is.
    pub(crate) fn s_propagate_mark(rt, src: Ref, dst: Obj) -> Obj {
        if !unsafe { is_marked_linear(src.raw()) } {
            return Ok(dst);
        }
        o(unsafe { mark_string_linear(dst.into_raw()) })
    }
}

unsafe fn mark_string_linear(s: O) -> O {
    unsafe {
        let r = if is_exclusive(s) { s } else { copy_shared_string(s, str_cap(s)) };
        set_linear_mark(r);
        r
    }
}

/// `x` (consumed) made exclusive by `exclusive` and marked linear.
pub(crate) unsafe fn mark_linear(x: O, exclusive: unsafe fn(O, usize) -> O) -> O {
    unsafe {
        let r = exclusive(x, 0);
        set_linear_mark(r);
        r
    }
}
/// A `String.Slice`'s bytes: fields `str`, `startInclusive` and `endExclusive`.
fn slice_bytes<'a>(s: Ref<'a>) -> &'a [u8] {
    &bytes(s.field(0))[s.field(1).unbox()..s.field(2).unbox()]
}
crate::prim! {
    /// `String.Slice.hash (s : @& Slice)`.
    pub(crate) fn slice_hash(rt, s: Ref) -> u64 {
        Ok(string_hash(slice_bytes(s)))
    }
}
crate::prim! {
    /// `String.Slice.instDecidableLt (s t : @& Slice)`: lexicographic order of the bytes.
    pub(crate) fn slice_lt(rt, s: Ref, t: Ref) -> bool {
        Ok(slice_bytes(s) < slice_bytes(t))
    }
}

crate::prim! {
    /// `ByteArray.beq (a b : @& ByteArray)` and `ByteArray.decEq`.
    pub(crate) fn ba_eq(rt, a: Ref, b: Ref) -> bool {
        Ok(unsafe { byte_array(a.raw()) == byte_array(b.raw()) })
    }
}
/// A `ByteSlice`'s bytes: fields `byteArray`, `start` and `stop`.
fn byteslice_bytes<'a>(s: Ref<'a>) -> &'a [u8] {
    let b = unsafe { byte_array(s.field(0).raw()) };
    &b[s.field(1).unbox()..s.field(2).unbox()]
}
crate::prim! {
    /// `ByteSlice.beq (a b : @& ByteSlice)`.
    pub(crate) fn byteslice_eq(rt, a: Ref, b: Ref) -> bool {
        Ok(a.raw() == b.raw() || byteslice_bytes(a) == byteslice_bytes(b))
    }
}
crate::prim! {
    /// `ByteArray.markLinear` and `FloatArray.markLinear`.
    pub(crate) fn sarray_mark_linear(rt, a: Obj) -> Obj {
        o(unsafe { mark_linear(a.into_raw(), sarray_exclusive) })
    }
}
crate::prim! {
    /// `ByteArray.propagateMark (src : @& ByteArray) (dst)` and `FloatArray.propagateMark`.
    pub(crate) fn sarray_propagate_mark(rt, src: Ref, dst: Obj) -> Obj {
        if !unsafe { is_marked_linear(src.raw()) } {
            return Ok(dst);
        }
        o(unsafe { mark_linear(dst.into_raw(), sarray_exclusive) })
    }
}

/// A `FloatArray`'s elements.
unsafe fn floats<'a>(a: O) -> &'a mut [f64] {
    unsafe { std::slice::from_raw_parts_mut(sarray_data(a) as *mut f64, array_size(a)) }
}
fn box_float(x: f64) -> O {
    unsafe {
        let o = alloc_ctor(0, 0, 8);
        *(ctor_scalar(o, 0, 0) as *mut f64) = x;
        o
    }
}
crate::prim! {
    /// `FloatArray.emptyWithCapacity (c : @& Nat)`.
    pub(crate) fn fa_empty(rt, c: Ref) -> Obj {
        let cap = c.index().min(1 << 27);
        o(unsafe { alloc_sarray(8, 0, cap) })
    }
}
crate::prim! {
    /// `FloatArray.mk` consumes an `Array Float`.
    pub(crate) fn fa_mk(rt, a: Obj) -> Obj {
        let a = a.borrow();
        let n = a.array_size();
        unsafe {
            let r = alloc_sarray(8, n, n);
            for (i, x) in floats(r).iter_mut().enumerate() {
                *x = *(ctor_scalar(a.array_get(i).raw(), 0, 0) as *const f64);
            }
            o(r)
        }
    }
}
crate::prim! {
    /// `FloatArray.data` consumes the float array.
    pub(crate) fn fa_data(rt, a: Obj) -> Obj {
        unsafe {
            let s = floats(a.borrow().raw());
            let r = alloc_array(s.len(), s.len());
            for (i, x) in s.iter().enumerate() {
                *array_data(r).add(i) = box_float(*x);
            }
            o(r)
        }
    }
}
crate::prim! {
    pub(crate) fn fa_size(rt, a: Ref) -> Obj {
        o(bx(a.array_size()))
    }
}
/// Element `i` of `a`, or `0` out of bounds.
fn get_float(a: Ref, i: Ref) -> R<f64> {
    let s = unsafe { floats(a.raw()) };
    Ok(s.get(i.index()).copied().unwrap_or(0.0))
}
crate::prim! {
    /// `FloatArray.get! (a : @& FloatArray) (i : @& Nat)`.
    pub(crate) fn fa_get(rt, a: Ref, i: Ref) -> f64 {
        get_float(a, i)
    }
}
crate::prim! {
    /// `FloatArray.get (a : @& FloatArray) (i : @& Nat) (h)`.
    pub(crate) fn fa_fget(rt, a: Ref, i: Ref, _h: Erased) -> f64 {
        get_float(a, i)
    }
}
crate::prim! {
    pub(crate) fn fa_uget(rt, a: Ref, i: usize, _h: Erased) -> f64 {
        Ok(unsafe { floats(a.raw()) }[i])
    }
}
crate::prim! {
    pub(crate) fn fa_push(rt, a: Obj, x: f64) -> Obj {
        unsafe {
            let r = sarray_exclusive(a.into_raw(), 1);
            let n = array_size(r);
            *(sarray_data(r) as *mut f64).add(n) = x;
            set_array_size(r, n + 1);
            o(r)
        }
    }
}
/// `a` with element `i` replaced by `x` (`a` consumed), or as it is out of bounds.
fn set_float(a: Obj, i: usize, x: f64) -> R<Obj> {
    if i >= a.borrow().array_size() {
        return Ok(a);
    }
    unsafe {
        let r = sarray_exclusive(a.into_raw(), 0);
        floats(r)[i] = x;
        o(r)
    }
}
crate::prim! {
    /// `FloatArray.set! (a) (i : @& Nat) (x)`.
    pub(crate) fn fa_set(rt, a: Obj, i: Ref, x: f64) -> Obj {
        set_float(a, i.index(), x)
    }
}
crate::prim! {
    /// `FloatArray.set (a) (i : @& Nat) (x) (h)`.
    pub(crate) fn fa_fset(rt, a: Obj, i: Ref, x: f64, _h: Erased) -> Obj {
        set_float(a, i.index(), x)
    }
}
crate::prim! {
    pub(crate) fn fa_uset(rt, a: Obj, i: usize, x: f64, _h: Erased) -> Obj {
        set_float(a, i, x)
    }
}
