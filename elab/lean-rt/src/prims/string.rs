//! `String`, `Char` lists and `ByteArray`: `runtime/object.cpp`'s string functions and `lean.h`'s inline
//! ones. Positions are byte offsets.
use super::num::{big, mk_nat_u64};
use crate::interp::{Host, Own, R, Rt};
use crate::name::string_hash;
use crate::obj::*;
use std::ptr;

const DEFAULT_CHAR: u64 = 'A' as u64;

fn o(x: O) -> R<u64> {
    Ok(x as u64)
}
fn b(x: bool) -> R<u64> {
    Ok(x as u64)
}
/// A position argument: out-of-range big numbers behave like `usize::MAX`.
fn pos(p: O) -> usize {
    if is_scalar(p) { unbx(p) } else { usize::MAX }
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

fn s_push<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let mut v = Vec::new();
    push_char(&mut v, a[1] as u32);
    o(unsafe { append_bytes(a[0] as O, &v, 1) })
}
fn s_append<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let t = a[1] as O;
    let (bytes, n) = unsafe { (str_bytes(t).to_vec(), str_len(t)) };
    o(unsafe { append_bytes(a[0] as O, &bytes, n) })
}
fn s_pushn<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let n = big(a[2] as O).try_into().unwrap_or(0usize);
    let mut v = Vec::new();
    for _ in 0..n {
        push_char(&mut v, a[1] as u32);
    }
    dec(a[2] as O);
    o(unsafe { append_bytes(a[0] as O, &v, n) })
}
fn s_byte_size<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(bx(unsafe { str_bytes(a[0] as O) }.len()))
}
fn s_length<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(bx(unsafe { str_len(a[0] as O) }))
}
fn s_get<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = unsafe { str_bytes(a[0] as O) };
    let i = pos(a[1] as O);
    Ok(if i >= s.len() { DEFAULT_CHAR } else { get_at(s, i).map_or(DEFAULT_CHAR, |c| c as u64) })
}
fn s_get_opt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = unsafe { str_bytes(a[0] as O) };
    let i = pos(a[1] as O);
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
fn s_next<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = unsafe { str_bytes(a[0] as O) };
    let p = a[1] as O;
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
fn s_prev<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = unsafe { str_bytes(a[0] as O) };
    let p = a[1] as O;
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
fn s_at_end<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = unsafe { str_bytes(a[0] as O) };
    b(pos(a[1] as O) >= s.len())
}
fn s_is_valid_pos<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = unsafe { str_bytes(a[0] as O) };
    let p = a[1] as O;
    if !is_scalar(p) {
        return b(false);
    }
    let i = unbx(p);
    b(i == s.len() || (i < s.len() && first_byte(s[i])))
}
fn s_extract<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = unsafe { str_bytes(a[0] as O) };
    let (bb, mut e) = (pos(a[1] as O), pos(a[2] as O));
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
fn s_extract_fast<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = unsafe { str_bytes(a[0] as O) };
    let (bb, e) = (unbx(a[1] as O), unbx(a[2] as O));
    if bb >= e { o(mk_string("")) } else { o(mk_string_bytes(&s[bb..e])) }
}
fn s_set<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = a[0] as O;
    let p = a[1] as O;
    let bytes = unsafe { str_bytes(s) };
    if !is_scalar(p) || unbx(p) >= bytes.len() || !first_byte(bytes[unbx(p)]) {
        return o(s);
    }
    let i = unbx(p);
    let k = match bytes[i] {
        c if c & 0x80 == 0 => 1,
        c if c & 0xe0 == 0xc0 => 2,
        c if c & 0xf0 == 0xe0 => 3,
        _ => 4,
    };
    let mut v = bytes[..i].to_vec();
    push_char(&mut v, a[2] as u32);
    v.extend_from_slice(&bytes[(i + k).min(bytes.len())..]);
    let r = mk_string_bytes(&v);
    dec(s);
    o(r)
}
fn s_get_byte<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = unsafe { str_bytes(a[0] as O) };
    let r = s[unbx(a[1] as O)] as u64;
    dec(a[1] as O);
    Ok(r)
}
fn s_eq<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(unsafe { str_bytes(a[0] as O) == str_bytes(a[1] as O) })
}
fn s_lt<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(unsafe { str_bytes(a[0] as O) < str_bytes(a[1] as O) })
}
fn s_compare<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(match unsafe { str_bytes(a[0] as O).cmp(str_bytes(a[1] as O)) } {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    })
}
fn s_hash<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(string_hash(unsafe { str_bytes(a[0] as O) }))
}
fn s_memcmp<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let (x, y) = unsafe { (str_bytes(a[0] as O), str_bytes(a[1] as O)) };
    let (l, r, n) = (unbx(a[2] as O), unbx(a[3] as O), unbx(a[4] as O));
    b(x[l..l + n] == y[r..r + n])
}
/// `String.toList` consumes the string.
fn s_data<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = a[0] as O;
    let chars: Vec<char> = unsafe { str_ref(s) }.chars().collect();
    dec(s);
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
/// `String.ofList` consumes the list.
fn s_mk<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let mut l = a[0] as O;
    let mut v = Vec::new();
    unsafe {
        while !is_scalar(l) {
            push_char(&mut v, unbx(ctor_get(l, 0)) as u32);
            l = ctor_get(l, 1);
        }
    }
    dec(a[0] as O);
    o(mk_string_bytes(&v))
}
fn s_of_usize<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(mk_string(&a[0].to_string()))
}
fn s_to_utf8<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = unsafe { str_bytes(a[0] as O) };
    o(mk_byte_array(s))
}
/// `String.fromUTF8` consumes the byte array.
fn s_from_utf8<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let ba = a[0] as O;
    let r = mk_string_bytes(unsafe { byte_array(ba) });
    dec(ba);
    o(r)
}
fn s_validate_utf8<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    b(std::str::from_utf8(unsafe { byte_array(a[0] as O) }).is_ok())
}
fn s_is_empty<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let r = unsafe { str_bytes(a[0] as O) }.is_empty();
    b(r)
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
fn ba_size<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    o(bx(unsafe { array_size(a[0] as O) }))
}
fn ba_usize<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(unsafe { array_size(a[0] as O) } as u64)
}
fn ba_get<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let s = unsafe { byte_array(a[0] as O) };
    let i = pos(a[1] as O);
    Ok(if i < s.len() { s[i] as u64 } else { 0 })
}
fn ba_uget<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(unsafe { byte_array(a[0] as O) }[a[1] as usize] as u64)
}
fn ba_empty<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let cap = pos(a[0] as O).min(1 << 30);
    o(unsafe { alloc_sarray(1, 0, cap) })
}
fn ba_push<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let r = ba_exclusive(a[0] as O, 1);
        let n = array_size(r);
        *sarray_data(r).add(n) = a[1] as u8;
        set_array_size(r, n + 1);
        o(r)
    }
}
fn ba_set<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let x = a[0] as O;
        let i = pos(a[1] as O);
        if i >= array_size(x) {
            return o(x);
        }
        let r = ba_exclusive(x, 0);
        *sarray_data(r).add(i) = a[2] as u8;
        o(r)
    }
}
fn ba_uset<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let r = ba_exclusive(a[0] as O, 0);
        *sarray_data(r).add(a[1] as usize) = a[2] as u8;
        o(r)
    }
}
/// `ByteArray.copySlice src srcOff dest destOff len exact`.
fn ba_copy_slice<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    unsafe {
        let src = byte_array(a[0] as O).to_vec();
        let so = pos(a[1] as O).min(src.len());
        let dest = a[2] as O;
        let d = byte_array(dest).to_vec();
        let doff = pos(a[3] as O).min(d.len());
        let len = pos(a[4] as O).min(src.len() - so);
        let mut v = d[..doff].to_vec();
        v.extend_from_slice(&src[so..so + len]);
        if doff + len < d.len() {
            v.extend_from_slice(&d[doff + len..]);
        }
        dec(a[1] as O);
        dec(dest);
        dec(a[3] as O);
        dec(a[4] as O);
        o(mk_byte_array(&v))
    }
}
fn ba_hash<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    Ok(string_hash(unsafe { byte_array(a[0] as O) }))
}
/// `ByteArray.mk` consumes an `Array UInt8`.
fn ba_mk<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = a[0] as O;
    let v: Vec<u8> = unsafe { (0..array_size(x)).map(|i| unbx(array_get(x, i)) as u8).collect() };
    dec(x);
    o(mk_byte_array(&v))
}
/// `ByteArray.data` consumes the byte array.
fn ba_data<H: Host>(_: &mut Rt<H>, a: &[u64]) -> R<u64> {
    let x = a[0] as O;
    unsafe {
        let s = byte_array(x);
        let r = alloc_array(s.len(), s.len());
        for (i, c) in s.iter().enumerate() {
            *array_data(r).add(i) = bx(*c as usize);
        }
        dec(x);
        o(r)
    }
}

pub fn register<H: Host>(rt: &mut Rt<H>) {
    let b = Own::Borrow;
    let d = Own::Decl;
    let ps: &[(&str, crate::interp::Prim<H>, Own)] = &[
        ("String.push", s_push, d),
        ("String.append", s_append, d),
        ("String.Internal.append", s_append, d),
        ("String.Internal.pushn", s_pushn, d),
        ("String.utf8ByteSize", s_byte_size, b),
        ("String.length", s_length, b),
        ("String.Internal.length", s_length, b),
        ("String.Pos.Raw.get", s_get, b),
        ("String.Internal.get", s_get, b),
        ("String.Pos.Raw.get'", s_get, b),
        ("String.decodeChar", s_get, b),
        ("String.Pos.Raw.get?", s_get_opt, b),
        ("String.Pos.Raw.next", s_next, b),
        ("String.Internal.next", s_next, b),
        ("String.Pos.Raw.next'", s_next, b),
        ("String.Pos.next", s_next, b),
        ("String.Pos.Raw.prev", s_prev, b),
        ("String.Internal.prev", s_prev, b),
        ("String.Pos.Raw.atEnd", s_at_end, b),
        ("String.Internal.atEnd", s_at_end, b),
        ("String.Pos.Raw.isValid", s_is_valid_pos, b),
        ("String.Pos.Raw.extract", s_extract, b),
        ("String.Internal.extract", s_extract, b),
        ("String.extract", s_extract_fast, b),
        ("String.Pos.Raw.set", s_set, d),
        ("String.getUTF8Byte", s_get_byte, d),
        ("String.Internal.getUTF8Byte", s_get_byte, d),
        ("String.decEq", s_eq, b),
        ("String.decidableLT", s_lt, b),
        ("String.decLt", s_lt, b),
        ("String.compare", s_compare, b),
        ("String.hash", s_hash, b),
        ("String.Slice.Pattern.Internal.memcmpStr", s_memcmp, b),
        ("String.toList", s_data, d),
        ("String.ofList", s_mk, d),
        ("String.mk", s_mk, d),
        ("USize.repr", s_of_usize, b),
        ("String.toUTF8", s_to_utf8, b),
        ("String.ofByteArray", s_from_utf8, d),
        ("String.fromUTF8", s_from_utf8, d),
        ("ByteArray.validateUTF8", s_validate_utf8, b),
        ("String.Internal.isEmpty", s_is_empty, b),
        ("ByteArray.size", ba_size, b),
        ("ByteArray.usize", ba_usize, b),
        ("ByteArray.get!", ba_get, b),
        ("ByteArray.get", ba_get, b),
        ("ByteArray.uget", ba_uget, b),
        ("ByteArray.emptyWithCapacity", ba_empty, b),
        ("ByteArray.mkEmpty", ba_empty, b),
        ("ByteArray.push", ba_push, d),
        ("ByteArray.set!", ba_set, d),
        ("ByteArray.set", ba_set, d),
        ("ByteArray.uset", ba_uset, d),
        ("ByteArray.copySlice", ba_copy_slice, d),
        ("ByteArray.hash", ba_hash, b),
        ("ByteArray.mk", ba_mk, d),
        ("ByteArray.data", ba_data, d),
    ];
    for (n, f, own) in ps {
        rt.prim(n, *f, *own);
    }
}
