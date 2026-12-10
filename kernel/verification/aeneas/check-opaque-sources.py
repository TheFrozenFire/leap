#!/usr/bin/env python3
"""Refuse a kernel whose opaque in-house items differ from the reviewed source text.

Usage: check-opaque-sources.py KERNEL_DIR

translate.sh keeps these items opaque; each is modelled by a row or a definition reviewed against exactly this text
(w3-opaque-inventory). An item is found by its header in its file, after `//` comments are removed and whitespace is
collapsed: the header occurs once, and the item runs from it to its first `;` or to the brace matching its first `{`.
Its text must equal the reviewed one. Block comments are refused, since the brace count would not see through them.
`flat::mapped` has its own check (check-opaque-mapped.py).
"""
import sys

ITEMS = [
    ('leap_kernel::limits::NEVER', 'limits.rs', 'static NEVER: AtomicBool',
     'static NEVER: AtomicBool = AtomicBool::new(false);'),
    ('leap_kernel::limits::DECLARING', 'limits.rs', 'thread_local! {',
     'thread_local! { static DECLARING: Cell<Limits> = const { Cell::new(Limits::none()) }; }'),
    ('leap_kernel::limits::with_limits', 'limits.rs', 'pub fn with_limits<T>(',
     "pub fn with_limits<T>(heartbeats: u64, max_rec_depth: u32, cancel: &'static AtomicBool, f: impl FnOnce() -> T) -> T { struct Restore(Limits); impl Drop for Restore { fn drop(&mut self) { DECLARING.set(self.0) } } let limits = Limits { heartbeats: if heartbeats == 0 { u64::MAX } else { heartbeats }, max_rec_depth, cancel: CancelToken(cancel) }; let _restore = Restore(DECLARING.replace(limits)); f() }"),
    ('leap_kernel::limits::CancelToken and its Clone', 'limits.rs', '#[derive(Clone, Copy)] pub(crate) struct CancelToken(',
     "#[derive(Clone, Copy)] pub(crate) struct CancelToken(&'static AtomicBool);"),
    ('leap_kernel::limits::_::never and _::poll', 'limits.rs', 'impl CancelToken {',
     'impl CancelToken { pub(crate) const fn never() -> Self { CancelToken(&NEVER) } pub(crate) fn poll(&mut self) -> bool { self.0.load(Ordering::Relaxed) } }'),
    ('leap_kernel::limits::_::declaring', 'limits.rs', 'pub(crate) fn declaring() -> Self {',
     'pub(crate) fn declaring() -> Self { DECLARING.get() }'),
    ('leap_kernel::parse::catch_worker', 'parse.rs', 'fn catch_worker<',
     'fn catch_worker<S, O, R, F: FnOnce(S, &mut O) -> R>(state: S, out: &mut O, f: F) -> std::result::Result<R, ()> { std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || f(state, out))).map_err(|_| ()) }'),
    ('leap_kernel::parse::claim_range', 'parse.rs', 'fn claim_range(',
     'fn claim_range( queues: &[std::sync::Mutex<(usize, usize)>], worker_id: usize, ) -> Option<(usize, usize)> { { let mut own = queues[worker_id].lock().unwrap(); if own.0 < own.1 { let take = (own.1 - own.0).min(LOCAL_CHUNK); let s = own.0; own.0 += take; return Some((s, s + take)); } } let mut best_idx = 0usize; let mut best_rem = 0usize; let mut idx = 0usize; while idx < queues.len() { if idx != worker_id { let guard = queues[idx].lock().unwrap(); let rem = guard.1 - guard.0; if rem > best_rem { best_idx = idx; best_rem = rem; } } idx += 1; } if best_rem == 0 { return None; } let mut q = queues[best_idx].lock().unwrap(); let rem = q.1 - q.0; if rem == 0 { return None; } let steal = (rem / 2).clamp(1, STEAL_MAX).min(rem); let e = q.1; q.1 -= steal; Some((e - steal, e)) }'),
    ('leap_kernel::parse::artifact::io::section_hash', 'artifact/io.rs', 'pub(super) fn section_hash(',
     'pub(super) fn section_hash(bytes: &[u8]) -> Digest { *blake3::hash(bytes).as_bytes() }'),
    ('leap_kernel::snapshot::thaw::refused', 'snapshot/thaw.rs', 'pub(crate) fn refused(',
     'pub(crate) fn refused(message: &str) -> io::Error { io::Error::other(message) }'),
    ('leap_kernel::flat::bad', 'flat.rs', 'pub(crate) fn bad(',
     'pub(crate) fn bad(message: &str) -> io::Error { io::Error::new(io::ErrorKind::InvalidData, message) }'),
    ('leap_kernel::flat::fingerprint', 'flat.rs', 'fn fingerprint() -> u64 {',
     'fn fingerprint() -> u64 { u64::from_str_radix(env!("KERNEL_BASE_ABI"), 16).expect("kernel ABI fingerprint") }'),
    ('leap_kernel::flat::_::into_io', 'flat.rs', 'fn into_io(self) -> io::Error {',
     'fn into_io(self) -> io::Error { let message = match self { Self::Eof => return (&[][..]).read_exact(&mut [0]).unwrap_err(), Self::Format => "unsupported kernel base format", Self::HashOrAbi => "kernel base hash or ABI mismatch", Self::Identity => "kernel base export identity mismatch", Self::DeclarationCount => "declaration count too large", Self::Size => "kernel base size mismatch", Self::SectionSize => "section size overflow", Self::Directory => "invalid section directory", Self::SectionOffset => "section offset overflow", Self::SectionBounds => "section exceeds file bounds", Self::SectionCount => "section count too large", Self::Counts => "inconsistent kernel base counts", Self::HintIndex => "inconsistent kernel base hint index", Self::TableCapacity => "invalid base table capacity", }; bad(message) }'),
]


def normalized(source, name):
    if "/*" in source:
        raise SystemExit(f"{name} has a block comment, which the brace count would not see through")
    return " ".join(" ".join(line.split("//")[0] for line in source.splitlines()).split())


def item(code, header, name):
    """The text of the item `header` starts in `code`."""
    count = code.count(header)
    if count != 1:
        raise SystemExit(f"{name}: its header `{header}` occurs {count} times")
    start = i = code.index(header)
    while code[i] not in "{;":
        i += 1
    if code[i] == ";":
        return code[start:i + 1]
    depth, i = 1, i + 1
    while depth:
        depth += {"{": 1, "}": -1}.get(code[i], 0)
        i += 1
    return code[start:i]


def main(kernel):
    for name, path, header, expected in ITEMS:
        text = item(normalized(open(f"{kernel}/src/{path}").read(), path), header, name)
        if text != expected:
            raise SystemExit(f"{name} differs from its reviewed source:\n  {text}\nexpected:\n  {expected}")
    print(f"check-opaque-sources: {len(ITEMS)} opaque items hold exactly their reviewed source")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: check-opaque-sources.py KERNEL_DIR")
    main(sys.argv[1])
