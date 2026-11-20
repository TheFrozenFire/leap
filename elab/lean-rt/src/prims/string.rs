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
        let size = str_size(s);
        if is_exclusive(s) && str_cap(s) >= size + extra {
            return s;
        }
        let cap = (size + extra).max(2 * str_cap(s)).max(16);
        let r = alloc_string_cap(str_bytes(s), cap, str_len(s));
        dec(s);
        r
    }
}

/// Append `t`'s bytes (`n` characters) to `s` (consumed).
unsafe fn append_bytes(s: O, t: &[u8], n: usize) -> O {
    unsafe {
        let r = exclusive_with_room(s, t.len());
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
        o(unsafe { append_bytes(s.into_raw(), &v, 1) })
    }
}
crate::prim! {
    /// `String.append (s) (t : @& String)`.
    pub(crate) fn s_append(rt, s: Obj, t: Ref) -> Obj {
        let (b, n) = (bytes(t).to_vec(), unsafe { str_len(t.raw()) });
        o(unsafe { append_bytes(s.into_raw(), &b, n) })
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
        o(unsafe { append_bytes(s.into_raw(), &v, n) })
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
    o(mk_string_bytes(&v))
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
unsafe fn ba_exclusive(o: O, extra: usize) -> O {
    unsafe {
        let n = array_size(o);
        if is_exclusive(o) && array_cap(o) >= n + extra {
            return o;
        }
        let cap = (n + extra).max(2 * array_cap(o)).max(8);
        let r = alloc_sarray(1, n, cap);
        ptr::copy_nonoverlapping(sarray_data(o), sarray_data(r), n);
        dec(o);
        r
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
            let r = ba_exclusive(b.into_raw(), 1);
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
        let r = ba_exclusive(b.into_raw(), 0);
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
            let r = ba_exclusive(b.into_raw(), 0);
            *sarray_data(r).add(i) = v;
            o(r)
        }
    }
}
crate::prim! {
    /// `ByteArray.copySlice (src : @& ByteArray) (srcOff) (dest) (destOff) (len) (exact)`.
    pub(crate) fn ba_copy_slice(rt, src: Ref, src_off: Obj, dest: Obj, dest_off: Obj, len: Obj, _exact: u8) -> Obj {
        let src = unsafe { byte_array(src.raw()) }.to_vec();
        let so = src_off.borrow().index().min(src.len());
        let d = unsafe { byte_array(dest.borrow().raw()) }.to_vec();
        let doff = dest_off.borrow().index().min(d.len());
        let len = len.borrow().index().min(src.len() - so);
        let mut v = d[..doff].to_vec();
        v.extend_from_slice(&src[so..so + len]);
        if doff + len < d.len() {
            v.extend_from_slice(&d[doff + len..]);
        }
        o(mk_byte_array(&v))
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
