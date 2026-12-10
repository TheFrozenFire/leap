#!/usr/bin/env python3
"""Refuse a kernel whose opaque in-house items differ from the reviewed source.

Usage: check-opaque-sources.py KERNEL_DIR

translate.sh keeps these items opaque; each is modelled by a row or a definition reviewed against exactly this source
(w3-opaque-inventory). A file is read as Rust lexemes: string and char literals byte for byte, identifiers and numbers
whole, every other character alone, whitespace and `//` comments outside literals dropped; a block comment is refused.
An item is found by its header's lexemes, which occur once in its file, and runs to its first `;` or to the `}`
matching its first `{`, braces inside literals not counted. Its lexemes must be the reviewed ones. `flat::mapped` has
its own check (check-opaque-mapped.py).
"""
import re
import sys

ITEMS = [
    ('leap_kernel::limits::NEVER', 'limits.rs', 'static NEVER : AtomicBool',
     'static NEVER : AtomicBool = AtomicBool : : new ( false ) ;'),
    ('leap_kernel::limits::DECLARING', 'limits.rs', 'thread_local ! {',
     'thread_local ! { static DECLARING : Cell < Limits > = const { Cell : : new ( Limits : : none ( ) ) } ; }'),
    ('leap_kernel::limits::with_limits', 'limits.rs', 'pub fn with_limits <',
     "pub fn with_limits < T > ( heartbeats : u64 , max_rec_depth : u32 , cancel : & 'static AtomicBool , f : impl FnOnce ( ) - > T ) - > T { struct Restore ( Limits ) ; impl Drop for Restore { fn drop ( & mut self ) { DECLARING . set ( self . 0 ) } } let limits = Limits { heartbeats : if heartbeats = = 0 { u64 : : MAX } else { heartbeats } , max_rec_depth , cancel : CancelToken ( cancel ) } ; let _restore = Restore ( DECLARING . replace ( limits ) ) ; f ( ) }"),
    ('leap_kernel::limits::CancelToken and its Clone', 'limits.rs', '# [ derive ( Clone , Copy ) ] pub ( crate ) struct CancelToken (',
     "# [ derive ( Clone , Copy ) ] pub ( crate ) struct CancelToken ( & 'static AtomicBool ) ;"),
    ('leap_kernel::limits::_::never and _::poll', 'limits.rs', 'impl CancelToken {',
     'impl CancelToken { pub ( crate ) const fn never ( ) - > Self { CancelToken ( & NEVER ) } pub ( crate ) fn poll ( & mut self ) - > bool { self . 0 . load ( Ordering : : Relaxed ) } }'),
    ('leap_kernel::limits::_::declaring', 'limits.rs', 'pub ( crate ) fn declaring ( ) - > Self {',
     'pub ( crate ) fn declaring ( ) - > Self { DECLARING . get ( ) }'),
    ('leap_kernel::parse::catch_worker', 'parse.rs', 'fn catch_worker <',
     'fn catch_worker < S , O , R , F : FnOnce ( S , & mut O ) - > R > ( state : S , out : & mut O , f : F ) - > std : : result : : Result < R , ( ) > { std : : panic : : catch_unwind ( std : : panic : : AssertUnwindSafe ( move | | f ( state , out ) ) ) . map_err ( | _ | ( ) ) }'),
    ('leap_kernel::parse::claim_range', 'parse.rs', 'fn claim_range (',
     'fn claim_range ( queues : & [ std : : sync : : Mutex < ( usize , usize ) > ] , worker_id : usize , ) - > Option < ( usize , usize ) > { { let mut own = queues [ worker_id ] . lock ( ) . unwrap ( ) ; if own . 0 < own . 1 { let take = ( own . 1 - own . 0 ) . min ( LOCAL_CHUNK ) ; let s = own . 0 ; own . 0 + = take ; return Some ( ( s , s + take ) ) ; } } let mut best_idx = 0usize ; let mut best_rem = 0usize ; let mut idx = 0usize ; while idx < queues . len ( ) { if idx ! = worker_id { let guard = queues [ idx ] . lock ( ) . unwrap ( ) ; let rem = guard . 1 - guard . 0 ; if rem > best_rem { best_idx = idx ; best_rem = rem ; } } idx + = 1 ; } if best_rem = = 0 { return None ; } let mut q = queues [ best_idx ] . lock ( ) . unwrap ( ) ; let rem = q . 1 - q . 0 ; if rem = = 0 { return None ; } let steal = ( rem / 2 ) . clamp ( 1 , STEAL_MAX ) . min ( rem ) ; let e = q . 1 ; q . 1 - = steal ; Some ( ( e - steal , e ) ) }'),
    ('leap_kernel::parse::artifact::io::section_hash', 'artifact/io.rs', 'pub ( super ) fn section_hash (',
     'pub ( super ) fn section_hash ( bytes : & [ u8 ] ) - > Digest { * blake3 : : hash ( bytes ) . as_bytes ( ) }'),
    ('leap_kernel::snapshot::thaw::refused', 'snapshot/thaw.rs', 'pub ( crate ) fn refused (',
     'pub ( crate ) fn refused ( message : & str ) - > io : : Error { io : : Error : : other ( message ) }'),
    ('leap_kernel::flat::bad', 'flat.rs', 'pub ( crate ) fn bad (',
     'pub ( crate ) fn bad ( message : & str ) - > io : : Error { io : : Error : : new ( io : : ErrorKind : : InvalidData , message ) }'),
    ('leap_kernel::flat::fingerprint', 'flat.rs', 'fn fingerprint ( ) - > u64 {',
     'fn fingerprint ( ) - > u64 { u64 : : from_str_radix ( env ! ( "KERNEL_BASE_ABI" ) , 16 ) . expect ( "kernel ABI fingerprint" ) }'),
]

RAW = re.compile(r'(?:b|c)?r(#*)"')
PLAIN = re.compile(r'(?:b|c)?"')
BYTE_CHAR = re.compile(r"b'")


def lexemes(source, name):
    """`source` as Rust lexemes: string and char literals verbatim, identifiers and numbers whole, each other
    character alone; whitespace and `//` comments dropped. A block comment is refused."""
    out, i, n = [], 0, len(source)
    while i < n:
        c = source[i]
        if source.startswith("//", i):
            j = source.find("\n", i)
            i = n if j < 0 else j
        elif source.startswith("/*", i):
            raise SystemExit(f"{name} has a block comment")
        elif c.isspace():
            i += 1
        elif (m := RAW.match(source, i)) and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] == "_")):
            end = source.index('"' + m.group(1), m.end()) + 1 + len(m.group(1))
            out.append(source[i:end])
            i = end
        elif (m := PLAIN.match(source, i)) and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] == "_")):
            j = m.end()
            while source[j] != '"':
                j += 2 if source[j] == "\\" else 1
            out.append(source[i:j + 1])
            i = j + 1
        elif c == "'" or BYTE_CHAR.match(source, i) and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] == "_")):
            start = i
            i += 1 if c == "'" else 2
            if source[i] == "\\":
                j = i + 1
                while source[j] != "'":
                    j += 1
                out.append(source[start:j + 1])
                i = j + 1
            elif i + 1 < n and source[i + 1] == "'":
                out.append(source[start:i + 2])
                i += 2
            else:
                j = i
                while j < n and (source[j].isalnum() or source[j] == "_"):
                    j += 1
                out.append(source[start:j])
                i = j
        elif c.isalnum() or c == "_":
            j = i
            while j < n and (source[j].isalnum() or source[j] == "_"):
                j += 1
            out.append(source[i:j])
            i = j
        else:
            out.append(c)
            i += 1
    return out


def item(lexemes_, header, name):
    """The lexemes of the item `header` starts."""
    head = header.split(" ")
    starts = [i for i in range(len(lexemes_) - len(head) + 1) if lexemes_[i:i + len(head)] == head]
    if len(starts) != 1:
        raise SystemExit(f"{name}: its header `{header}` occurs {len(starts)} times")
    start = i = starts[0]
    while lexemes_[i] not in ("{", ";"):
        i += 1
    if lexemes_[i] == ";":
        return lexemes_[start:i + 1]
    depth, i = 1, i + 1
    while depth:
        depth += {"{": 1, "}": -1}.get(lexemes_[i], 0)
        i += 1
    return lexemes_[start:i]


def main(kernel):
    for name, path, header, expected in ITEMS:
        text = " ".join(item(lexemes(open(f"{kernel}/src/{path}").read(), path), header, name))
        if text != expected:
            raise SystemExit(f"{name} differs from its reviewed source:\n  {text}\nexpected:\n  {expected}")
    print(f"check-opaque-sources: {len(ITEMS)} opaque items hold exactly their reviewed source")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: check-opaque-sources.py KERNEL_DIR")
    main(sys.argv[1])
