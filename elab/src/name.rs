//! Interned hierarchical names. The names of a snapshot are a memory-mapped base with prebuilt hash tables
//! (see [`Names::save`]); names made later are kept in maps above it.
mod set;
pub use set::NameSet;

use hashbrown::HashTable;
use rustc_hash::FxHashMap;
use std::hash::BuildHasher;
use std::path::Path;
use std::sync::Arc;

/// A name: an index into [`Names`]; 0 is the anonymous name.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default, serde::Serialize, serde::Deserialize, bytemuck::Pod, bytemuck::Zeroable)]
pub struct Name(pub u32);

impl Name {
    pub const ANON: Name = Name(0);
    pub fn is_anon(self) -> bool {
        self.0 == 0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Part {
    Str(u32),
    Num(u64),
}

/// A base name as stored: its prefix, whether its last component is a number, and the number or symbol.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct BNode {
    pre: u32,
    num: u32,
    val: u64,
}

impl BNode {
    fn part(self) -> Part {
        if self.num != 0 { Part::Num(self.val) } else { Part::Str(self.val as u32) }
    }

    fn matches(self, pre: Name, p: Part) -> bool {
        self.pre == pre.0 && self.part() == p
    }
}

/// Symbol bytes are appended from UTF-8 strings and indexed by their cumulative lengths.
fn symbol<'a>(bytes: &'a [u8], ends: &[u32], id: u32) -> &'a str {
    let start = if id == 0 { 0 } else { ends[id as usize - 1] };
    let range = start as usize..ends[id as usize] as usize;
    unsafe { std::str::from_utf8_unchecked(&bytes[range]) }
}

/// The hash tables of a snapshot's names and symbols, mapped from its files: open addressing over one more than
/// each id (0 for an empty slot); the anonymous name is not in its table.
#[derive(Default)]
struct Base {
    name_table: &'static [u32],
    sym_table: &'static [u32],
    names: usize,
    symbols: usize,
}

/// A growable array of plain values in one reserved mapping, starting with a snapshot file's values mapped
/// copy-on-write: the file is not copied, and appending never moves the values.
pub(crate) struct MapVec<T: Copy, const CAP: usize = MAPVEC_CAP> {
    mapping: Arc<MapAllocation<T>>,
    ptr: *mut T,
    len: std::cell::Cell<usize>,
    /// High-water mark of elements published via [`Self::publish_prefix`]: cells below this index stay immutable.
    published: std::cell::Cell<usize>,
}

struct MapAllocation<T: Copy> {
    ptr: *mut T,
    bytes: usize,
    file: Option<memmap2::Mmap>,
}

// SAFETY: owning a reservation confers no access. An array or slab writes its own cells,
// and a published prefix or read-only file mapping only borrows immutable initialized cells.
unsafe impl<T: Copy + Send> Send for MapAllocation<T> {}
unsafe impl<T: Copy + Sync> Sync for MapAllocation<T> {}

impl<T: Copy> Drop for MapAllocation<T> {
    fn drop(&mut self) {
        if self.bytes > 0 {
            unsafe { libc::munmap(self.ptr.cast(), self.bytes); }
        }
    }
}

#[inline(always)]
fn slice_at<'a, T>(ptr: *const T, start: usize, len: usize) -> &'a [T] {
    // SAFETY: callers maintain that `start..start + len` lies inside a live reservation and is initialized.
    unsafe { std::slice::from_raw_parts(ptr.add(start), len) }
}

#[inline(always)]
fn write_slice_at<T: Copy>(ptr: *mut T, start: usize, xs: &[T]) {
    // SAFETY: callers maintain that `start..start + xs.len()` lies inside a live reservation with no overlapping borrows.
    unsafe { std::ptr::copy_nonoverlapping(xs.as_ptr(), ptr.add(start), xs.len()) };
}

impl<T: Copy> MapAllocation<T> {
    fn reserve(cap: usize) -> Arc<Self> {
        let bytes = cap.checked_mul(size_of::<T>()).expect("mapped array size");
        // SAFETY: an anonymous private mapping, owned by the allocation; pages are committed when written.
        let p = unsafe {
            libc::mmap(std::ptr::null_mut(), bytes, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0)
        };
        assert!(p != libc::MAP_FAILED, "reserving a mapped array");
        Arc::new(Self { ptr: p.cast(), bytes, file: None })
    }

    fn map_file(&self, file: &std::fs::File, cap: usize) -> usize where T: bytemuck::Pod {
        let bytes = file.metadata().expect("snapshot file").len() as usize;
        assert!(bytes % size_of::<T>() == 0 && bytes / size_of::<T>() <= cap, "bad mapped array length");
        if bytes > 0 {
            // SAFETY: replaces the start of the reservation by a private copy-on-write mapping of the file, which
            // is only ever replaced (`env::replace`), never modified in place.
            let p = unsafe {
                libc::mmap(self.ptr as *mut libc::c_void, bytes, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_FIXED, std::os::fd::AsRawFd::as_raw_fd(file), 0)
            };
            assert!(p == self.ptr as *mut libc::c_void, "mapping a snapshot array");
        }
        bytes / size_of::<T>()
    }

    #[inline(always)]
    fn slice(&self, start: usize, len: usize) -> &[T] {
        slice_at(self.ptr, start, len)
    }

    /// Return whole pages in `[min_byte, end_byte)` of this private mapping to the OS; returns the OS page size.
    fn release_pages(&self, min_byte: usize, end_byte: usize) -> usize {
        // SAFETY: `sysconf` queries the OS page size; `madvise` operates on whole pages of this private mapping
        // strictly beyond the live prefix (`T: Copy`, no drop glue).
        unsafe {
            let page = libc::sysconf(libc::_SC_PAGESIZE);
            assert!(page > 0, "the OS page size");
            let page = page as usize;
            let begin = min_byte.div_ceil(page) * page;
            let end = end_byte.div_ceil(page) * page;
            if begin < end {
                let result = libc::madvise((self.ptr as *mut u8).add(begin).cast(), end - begin, libc::MADV_DONTNEED);
                assert_eq!(result, 0, "release unused term pages: {}", std::io::Error::last_os_error());
            }
            page
        }
    }
}

/// Release clean pages of an immutable read-only file mapping back to the OS (`MADV_DONTNEED`),
/// dropping them from this process's page tables while keeping the pages in the kernel page cache.
pub(crate) fn release_mmap_pages(image: &memmap2::Mmap) -> std::io::Result<()> {
    // SAFETY: callers only pass read-only mappings of immutable files (written atomically by rename,
    // never mutated in place), so `MADV_DONTNEED` only unmaps clean file-backed PTEs and subsequent
    // reads fault the identical immutable bytes back from the page cache.
    unsafe { image.unchecked_advise(memmap2::UncheckedAdvice::DontNeed) }
}

#[derive(Clone)]
pub(crate) struct MapPrefix<T: Copy> {
    mapping: Arc<MapAllocation<T>>,
    len: usize,
}

impl<T: Copy> MapPrefix<T> {
    pub(crate) fn from_static(xs: &'static [T]) -> Self {
        let mapping = Arc::new(MapAllocation { ptr: xs.as_ptr().cast_mut(), bytes: 0, file: None });
        Self { mapping, len: xs.len() }
    }

    pub(crate) fn from_mmap(image: memmap2::Mmap, prefix: Option<usize>) -> Self where T: bytemuck::Pod {
        let slice = bytemuck::cast_slice::<u8, T>(&image[..]);
        let len = prefix.unwrap_or(slice.len());
        assert!(len <= slice.len(), "snapshot slice prefix {len} exceeds {}", slice.len());
        let ptr = slice.as_ptr().cast_mut();
        let mapping = Arc::new(MapAllocation { ptr, bytes: 0, file: Some(image) });
        Self { mapping, len }
    }

    pub(crate) fn release_file_pages(&self) -> std::io::Result<()> {
        if let Some(image) = &self.mapping.file {
            release_mmap_pages(image)?;
        }
        Ok(())
    }

    #[inline(always)]
    pub(crate) fn as_slice(&self) -> &[T] {
        self.mapping.slice(0, self.len)
    }
}

/// The number of values a [`MapVec`] holds at most.
const MAPVEC_CAP: usize = 1 << 30;

impl<T: Copy, const CAP: usize> MapVec<T, CAP> {
    /// The values of the file at `path`, then room for more.
    pub(crate) fn of_file(path: &Path) -> Self where T: bytemuck::Pod {
        let file = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        Self::from_file(&file)
    }

    pub(crate) fn from_file(file: &std::fs::File) -> Self where T: bytemuck::Pod {
        let mapping = MapAllocation::reserve(CAP);
        let ptr = mapping.ptr;
        let len = mapping.map_file(file, CAP);
        Self { mapping, ptr, len: std::cell::Cell::new(len), published: std::cell::Cell::new(0) }
    }
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len.get()
    }
    #[inline]
    pub(crate) fn push(&mut self, x: T) {
        self.push_shared(x);
    }
    /// Append `x` through a shared reference. Sound because the backing mmap reservation never moves
    /// and appending only writes past the previous length without invalidating existing slices.
    #[inline]
    pub(crate) fn push_shared(&self, x: T) {
        let len = self.len.get();
        assert!(len < CAP, "mapped array exceeds its capacity of {CAP}");
        write_slice_at(self.ptr, len, std::slice::from_ref(&x));
        self.len.set(len + 1);
    }
    pub(crate) fn extend_from_slice(&mut self, xs: &[T]) {
        self.extend_from_slice_shared(xs);
    }
    pub(crate) fn extend_from_slice_shared(&self, xs: &[T]) {
        let len = self.len.get();
        let next = len.checked_add(xs.len()).expect("mapped array length overflow");
        assert!(next <= CAP, "mapped array exceeds its capacity of {CAP}");
        write_slice_at(self.ptr, len, xs);
        self.len.set(next);
    }
    #[inline(always)]
    pub(crate) fn as_slice(&self) -> &[T] {
        slice_at(self.ptr, 0, self.len.get())
    }
    /// Keep a prefix initialized and immutable for the lifetime of the returned view.
    pub(crate) fn publish_prefix(&self, len: usize) -> MapPrefix<T> {
        assert!(len <= self.len.get());
        self.published.set(self.published.get().max(len));
        MapPrefix { mapping: self.mapping.clone(), len }
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        assert!(len >= self.published.get() && len <= self.len.get(), "truncating past published prefix or length");
        self.len.set(len);
    }

    /// Replace the `i`-th value (a mapped file's page is copied on the first write).
    pub(crate) fn set(&mut self, i: usize, x: T) {
        assert!(i >= self.published.get() && i < self.len.get(), "setting published or past the end");
        write_slice_at(self.ptr, i, std::slice::from_ref(&x));
    }
}

impl<T: Copy, const CAP: usize> Default for MapVec<T, CAP> {
    fn default() -> Self {
        let mapping = MapAllocation::reserve(CAP);
        let ptr = mapping.ptr;
        Self { mapping, ptr, len: std::cell::Cell::new(0), published: std::cell::Cell::new(0) }
    }
}

/// A two-segment reserved mapping: a local segment at `0..LOCAL_CAP` that can be truncated and
/// reclaimed, and an append-only persistent segment starting at `LOCAL_CAP`, so one index space
/// covers both.
pub(crate) struct Slab<T: Copy, const LOCAL_CAP: usize> {
    mapping: Arc<MapAllocation<T>>,
    ptr: *mut T,
    len: usize,
    plen: std::cell::Cell<usize>,
    persistent_capacity: usize,
    /// Largest local prefix truncated since unused pages were returned to the OS.
    truncated: usize,
}

/// A read-only prefix of the entries persisted at the time it was taken.
pub(crate) struct PersistedSlab<T: Copy, const LOCAL_CAP: usize> {
    mapping: Arc<MapAllocation<T>>,
    len: usize,
}

impl<T: Copy, const LOCAL_CAP: usize> PersistedSlab<T, LOCAL_CAP> {
    #[inline(always)]
    pub(crate) fn as_slice(&self) -> &[T] {
        self.mapping.slice(LOCAL_CAP, self.len)
    }
}

impl<T: Copy, const LOCAL_CAP: usize> Slab<T, LOCAL_CAP> {
    pub(crate) fn new(persistent_capacity: usize) -> Self {
        let cap = LOCAL_CAP.checked_add(persistent_capacity).expect("slab capacity overflow");
        let mapping = MapAllocation::reserve(cap);
        let ptr = mapping.ptr;
        Self { mapping, ptr, len: 0, plen: std::cell::Cell::new(0), persistent_capacity, truncated: 0 }
    }
    #[inline(always)]
    pub(crate) fn at(&self, i: usize) -> &T {
        debug_assert!(i < self.len || (i >= LOCAL_CAP && i < LOCAL_CAP + self.plen.get()));
        &slice_at(self.ptr, i, 1)[0]
    }
    pub(crate) fn len(&self) -> usize {
        self.len
    }
    #[inline(always)]
    pub(crate) fn plen(&self) -> usize {
        self.plen.get()
    }
    #[inline(always)]
    pub(crate) fn persistent_capacity(&self) -> usize {
        self.persistent_capacity
    }
    #[inline(always)]
    pub(crate) fn push(&mut self, x: T) {
        assert!(self.len < LOCAL_CAP, "a declaration made more than {LOCAL_CAP} terms");
        write_slice_at(self.ptr, self.len, std::slice::from_ref(&x));
        self.len += 1;
    }
    pub(crate) fn truncate(&mut self, n: usize) {
        self.truncated = self.truncated.max(self.len);
        self.len = self.len.min(n);
    }
    pub(crate) fn release_unused(&mut self) -> usize {
        let size = size_of::<T>();
        // Keep a small reusable prefix; persistent entries live beyond the local address range.
        let min_byte = (self.len * size).max(1 << 20);
        let end_byte = self.truncated * size;
        let page = self.mapping.release_pages(min_byte, end_byte);
        self.truncated = self.len;
        page
    }
    #[inline(always)]
    pub(crate) fn local(&self) -> &[T] {
        slice_at(self.ptr, 0, self.len)
    }
    #[inline(always)]
    pub(crate) fn persisted(&self) -> &[T] {
        slice_at(self.ptr, LOCAL_CAP, self.plen.get())
    }
    pub(crate) fn persisted_prefix(&self) -> PersistedSlab<T, LOCAL_CAP> {
        PersistedSlab { mapping: self.mapping.clone(), len: self.plen.get() }
    }
    pub(crate) fn persist(&mut self, x: T) {
        self.persist_shared(x);
    }
    /// Append `x` to the persistent segment through `&self`. Sound because the slab is a fixed
    /// mmap reservation and writes occur strictly past `LOCAL_CAP + plen`.
    #[inline(always)]
    pub(crate) fn persist_shared(&self, x: T) {
        let plen = self.plen.get();
        debug_assert!(plen < self.persistent_capacity);
        write_slice_at(self.ptr, LOCAL_CAP + plen, std::slice::from_ref(&x));
        self.plen.set(plen + 1);
    }
}

impl<T: Copy, const CAP: usize> std::ops::Index<usize> for MapVec<T, CAP> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T {
        &self.as_slice()[i]
    }
}

/// A reader's view of the names and their symbol bytes at one elaboration boundary.
pub(crate) struct PublishedNames {
    nodes: MapPrefix<BNode>,
    bytes: MapPrefix<u8>,
    ends: MapPrefix<u32>,
}

pub(crate) enum NameComponent<'a> {
    Str(&'a str),
    Num(u64),
}

impl PublishedNames {
    pub(crate) fn component(&self, name: Name) -> Option<(Name, NameComponent<'_>)> {
        if name.is_anon() { return None; }
        let node = *self.nodes.as_slice().get(name.0 as usize)?;
        let part = match node.part() {
            Part::Str(id) => NameComponent::Str(symbol(self.bytes.as_slice(), self.ends.as_slice(), id)),
            Part::Num(value) => NameComponent::Num(value),
        };
        Some((Name(node.pre), part))
    }
}

#[derive(Default)]
pub struct Names {
    base: Base,
    /// Every name: its prefix and last component.
    nodes: MapVec<BNode>,
    /// Number of components of each name.
    depth: MapVec<u32>,
    /// Names after the base, and in a lane those after the zygote's (`zygote_map`).
    map: std::cell::RefCell<HashTable<Name>>,
    /// In a lane, the names after the base the zygote had when it forked the lane: read, never written, so the lane
    /// does not copy the zygote's pages of the table ([`Names::layer_for_lane`]).
    zygote_map: HashTable<Name>,
    /// Every symbol: symbol `i` is `sym_bytes[sym_end[i - 1]..sym_end[i]]`.
    sym_bytes: MapVec<u8>,
    sym_end: MapVec<u32>,
    /// Symbols after the base, and in a lane those after the zygote's (`zygote_str_map`).
    str_map: std::cell::RefCell<HashTable<u32>>,
    /// In a lane, the zygote's symbols after the base, read only.
    zygote_str_map: HashTable<u32>,
    /// The names `of` made, by their dotted strings, layered for lanes.
    of_map: crate::shared::LaneMap<Box<str>, Name>,
    /// Lean computed hashes for the immutable names whose hash has been read (layered for lanes).
    zygote_lean_hashes: FxHashMap<Name, u64>,
    lean_hashes: std::cell::RefCell<FxHashMap<Name, u64>>,
}

fn part_hash(pre: Name, p: Part) -> u64 {
    let (num, val) = match p {
        Part::Str(s) => (0u64, s as u64),
        Part::Num(k) => (1, k),
    };
    ((pre.0 as u64) << 1 | num).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ val.wrapping_mul(0xC2B2_AE3D_27D4_EB4F)
}
fn str_hash(s: &str) -> u64 {
    // FNV-1a: fixed, as the tables are written to disk.
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in s.as_bytes() {
        h = (h ^ b as u64).wrapping_mul(0x0100_0000_01b3);
    }
    h
}
fn slot(h: u64, len: usize) -> usize {
    (h.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as usize & (len - 1)
}

#[repr(align(64))]
struct AlignedEmpty([u8; 64]);
static ALIGNED_EMPTY: AlignedEmpty = AlignedEmpty([0; 64]);

fn map(path: &Path) -> &'static [u8] {
    let f = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    if f.metadata().unwrap_or_else(|e| panic!("{}: {e}", path.display())).len() == 0 {
        return &ALIGNED_EMPTY.0[..0];
    }
    let m = crate::artifact::map_immutable(&f).expect("mmap");
    m.advise(memmap2::Advice::Random).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let m: &'static memmap2::Mmap = Box::leak(Box::new(m));
    &m[..]
}

impl Names {
    /// The structure census's bytes of an entry: its node and its depth.
    pub fn census_entry_bytes() -> usize { std::mem::size_of::<BNode>() + 4 }

    pub fn new() -> Self {
        let mut n = Names::default();
        n.nodes.push(BNode { pre: 0, num: 1, val: 0 });
        n.depth.push(0);
        n
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    /// In a lane just forked from the zygote: the name and symbol tables the zygote filled become read-only layers
    /// under fresh ones the lane adds to, so that its interning writes no page it shares with the zygote.
    pub(crate) fn layer_for_lane(&mut self) {
        assert!(self.zygote_map.is_empty() && self.zygote_str_map.is_empty(), "a lane forked from a lane");
        self.zygote_map = std::mem::take(self.map.get_mut());
        self.zygote_str_map = std::mem::take(self.str_map.get_mut());
        self.of_map.layer_for_lane();
        self.zygote_lean_hashes = std::mem::take(self.lean_hashes.get_mut());
    }
    pub(crate) fn publish(&self) -> PublishedNames {
        PublishedNames {
            nodes: self.nodes.publish_prefix(self.nodes.len()),
            bytes: self.sym_bytes.publish_prefix(self.sym_bytes.len()),
            ends: self.sym_end.publish_prefix(self.sym_end.len()),
        }
    }

    /// Lean's cached `Name.hash`, including the hashes of the prefix's components.
    pub fn lean_hash(&self, n: Name) -> u64 {
        fn compute(names: &Names, hashes: &mut FxHashMap<Name, u64>, n: Name) -> u64 {
            if n.is_anon() { return 1723; }
            if let Some(&h) = names.zygote_lean_hashes.get(&n) { return h; }
            if let Some(&h) = hashes.get(&n) { return h; }
            let prefix = compute(names, hashes, names.prefix(n));
            let component = match names.part(n) {
                Part::Str(s) => lean_rt::name::string_hash(names.sym_str(s).as_bytes()),
                Part::Num(v) => v,
            };
            let h = lean_rt::name::mix_hash(prefix, component);
            hashes.insert(n, h);
            h
        }
        if let Some(&h) = self.zygote_lean_hashes.get(&n) { return h; }
        compute(self, &mut self.lean_hashes.borrow_mut(), n)
    }
    /// The base's symbol `s`.
    fn base_sym(&self, s: &str) -> Option<u32> {
        let t = self.base.sym_table;
        if t.is_empty() {
            return None;
        }
        let mut i = slot(str_hash(s), t.len());
        loop {
            if t[i] == 0 {
                return None;
            }
            let id = t[i] - 1;
            if self.sym_str(id) == s {
                return Some(id);
            }
            i = (i + 1) & (t.len() - 1);
        }
    }
    /// The base's name `pre.p`.
    fn base_find(&self, pre: Name, p: Part, hash: u64) -> Option<Name> {
        let t = self.base.name_table;
        if pre.0 as usize >= self.base.names || matches!(p, Part::Str(s) if s as usize >= self.base.symbols) {
            return None;
        }
        let mut i = slot(hash, t.len());
        loop {
            if t[i] == 0 {
                return None;
            }
            let id = Name(t[i] - 1);
            if self.nodes[id.0 as usize].matches(pre, p) {
                return Some(id);
            }
            i = (i + 1) & (t.len() - 1);
        }
    }
    pub fn find_sym(&self, s: &str) -> Option<u32> {
        if let Some(id) = self.base_sym(s) { return Some(id); }
        let hash = rustc_hash::FxBuildHasher.hash_one(s);
        if let Some(&id) = self.zygote_str_map.find(hash, |&id| self.sym_str(id) == s) { return Some(id); }
        self.str_map.borrow().find(hash, |&id| self.sym_str(id) == s).copied()
    }
    pub fn sym(&mut self, s: &str) -> u32 {
        if let Some(id) = self.base_sym(s) { return id; }
        let hash = rustc_hash::FxBuildHasher.hash_one(s);
        if let Some(&id) = self.zygote_str_map.find(hash, |&id| self.sym_str(id) == s) { return id; }
        let sym_bytes = &self.sym_bytes;
        let sym_end = &self.sym_end;
        let key = |id| symbol(sym_bytes.as_slice(), sym_end.as_slice(), id);
        let entry = self.str_map.get_mut().entry(hash,
            |&id| key(id) == s, |&id| rustc_hash::FxBuildHasher.hash_one(key(id)));
        *entry.or_insert_with(|| {
            let id = sym_end.len() as u32;
            sym_bytes.extend_from_slice_shared(s.as_bytes());
            sym_end.push_shared(sym_bytes.len() as u32);
            id
        }).get()
    }
    pub(crate) fn sym_shared(&self, s: &str) -> u32 {
        if let Some(id) = self.base_sym(s) { return id; }
        let hash = rustc_hash::FxBuildHasher.hash_one(s);
        if let Some(&id) = self.zygote_str_map.find(hash, |&id| self.sym_str(id) == s) { return id; }
        let key = |id| symbol(self.sym_bytes.as_slice(), self.sym_end.as_slice(), id);
        let mut str_map = self.str_map.borrow_mut();
        let entry = str_map.entry(hash,
            |&id| key(id) == s, |&id| rustc_hash::FxBuildHasher.hash_one(key(id)));
        *entry.or_insert_with(|| {
            let id = self.sym_end.len() as u32;
            self.sym_bytes.extend_from_slice_shared(s.as_bytes());
            self.sym_end.push_shared(self.sym_bytes.len() as u32);
            id
        }).get()
    }
    pub fn sym_str(&self, i: u32) -> &str {
        symbol(self.sym_bytes.as_slice(), self.sym_end.as_slice(), i)
    }
    pub fn mk(&mut self, pre: Name, p: Part) -> Name {
        let hash = part_hash(pre, p);
        if let Some(n) = self.base_find(pre, p, hash) { return n; }
        if let Some(&n) = self.zygote_map.find(hash, |id| self.nodes[id.0 as usize].matches(pre, p)) { return n; }
        let nodes = &self.nodes;
        let depth = &self.depth;
        let entry = self.map.get_mut().entry(hash, |id| nodes[id.0 as usize].matches(pre, p), |id| {
            let node = nodes[id.0 as usize];
            part_hash(Name(node.pre), node.part())
        });
        *entry.or_insert_with(|| {
            let name = Name(nodes.len() as u32);
            let (num, val) = match p {
                Part::Str(s) => (0, s as u64),
                Part::Num(k) => (1, k),
            };
            nodes.push_shared(BNode { pre: pre.0, num, val });
            depth.push_shared(depth[pre.0 as usize] + 1);
            name
        }).get()
    }
    pub(crate) fn mk_shared(&self, pre: Name, p: Part) -> Name {
        let hash = part_hash(pre, p);
        if let Some(n) = self.base_find(pre, p, hash) { return n; }
        if let Some(&n) = self.zygote_map.find(hash, |id| self.nodes[id.0 as usize].matches(pre, p)) { return n; }
        let mut map = self.map.borrow_mut();
        let entry = map.entry(hash, |id| self.nodes[id.0 as usize].matches(pre, p), |id| {
            let node = self.nodes[id.0 as usize];
            part_hash(Name(node.pre), node.part())
        });
        *entry.or_insert_with(|| {
            let name = Name(self.nodes.len() as u32);
            let (num, val) = match p {
                Part::Str(s) => (0, s as u64),
                Part::Num(k) => (1, k),
            };
            self.nodes.push_shared(BNode { pre: pre.0, num, val });
            self.depth.push_shared(self.depth[pre.0 as usize] + 1);
            name
        }).get()
    }
    pub(crate) fn str_shared(&self, pre: Name, s: &str) -> Name {
        let i = self.sym_shared(s);
        self.mk_shared(pre, Part::Str(i))
    }
    pub(crate) fn num_shared(&self, pre: Name, k: u64) -> Name {
        self.mk_shared(pre, Part::Num(k))
    }
    pub fn find(&self, pre: Name, p: Part) -> Option<Name> {
        self.find_part(pre, p, part_hash(pre, p))
    }
    fn find_part(&self, pre: Name, p: Part, hash: u64) -> Option<Name> {
        let matches = |id: &Name| self.nodes[id.0 as usize].matches(pre, p);
        self.base_find(pre, p, hash)
            .or_else(|| self.zygote_map.find(hash, matches).copied())
            .or_else(|| self.map.borrow().find(hash, matches).copied())
    }
    pub fn find_str(&self, pre: Name, s: &str) -> Option<Name> {
        let symbol = self.base_sym(s).or_else(|| {
            let hash = rustc_hash::FxBuildHasher.hash_one(s);
            let matches = |&id: &u32| self.sym_str(id) == s;
            self.zygote_str_map.find(hash, matches).copied()
                .or_else(|| self.str_map.borrow().find(hash, matches).copied())
        })?;
        self.find(pre, Part::Str(symbol))
    }
    pub fn str(&mut self, pre: Name, s: &str) -> Name {
        let i = self.sym(s);
        self.mk(pre, Part::Str(i))
    }
    pub fn num(&mut self, pre: Name, k: u64) -> Name {
        self.mk(pre, Part::Num(k))
    }
    /// The name with the given dot-separated components (no escaping).
    pub fn of(&mut self, s: &str) -> Name {
        if let Some(&n) = self.of_map.get(s) {
            return n;
        }
        let mut n = Name::ANON;
        for c in s.split('.') {
            n = self.str(n, c);
        }
        self.of_map.insert(s.into(), n);
        n
    }
    #[inline]
    pub fn prefix(&self, n: Name) -> Name {
        Name(self.nodes[n.0 as usize].pre)
    }
    #[inline]
    pub fn part(&self, n: Name) -> Part {
        self.nodes[n.0 as usize].part()
    }
    /// The last component as a string, if it is one.
    pub fn last_str(&self, n: Name) -> Option<&str> {
        if n.is_anon() {
            return None;
        }
        match self.part(n) {
            Part::Str(s) => Some(self.sym_str(s)),
            Part::Num(_) => None,
        }
    }
    pub fn parts(&self, mut n: Name) -> Vec<Part> {
        let mut v = Vec::new();
        while !n.is_anon() {
            v.push(self.part(n));
            n = self.prefix(n);
        }
        v.reverse();
        v
    }
    pub fn num_parts(&self, n: Name) -> usize {
        self.depth[n.0 as usize] as usize
    }
    pub fn root(&self, mut n: Name) -> Name {
        while !n.is_anon() && !self.prefix(n).is_anon() {
            n = self.prefix(n);
        }
        n
    }
    /// Lean's `Name.appendCore`: the components of `b` after those of `a`.
    pub fn append(&mut self, a: Name, b: Name) -> Name {
        if a.is_anon() {
            return b;
        }
        if b.is_anon() {
            return a;
        }
        let pre = self.prefix(b);
        let p = self.part(b);
        let pre = self.append(a, pre);
        self.mk(pre, p)
    }
    /// Lean's `Name.append`: append the base names and carry the macro scopes to the end.
    pub fn append_scoped(&mut self, a: Name, b: Name) -> Name {
        let a_base = self.erase_macro_scopes(a);
        let b_base = self.erase_macro_scopes(b);
        let scopes = match (a != a_base, b != b_base) {
            (true, true) => return Name::ANON,
            (true, false) => self.strip_prefix(a_base, a),
            (false, true) => self.strip_prefix(b_base, b),
            (false, false) => None,
        };
        let base = self.append(a_base, b_base);
        self.append(base, scopes.unwrap_or(Name::ANON))
    }
    /// Append an atomic string component, propagating the namespace's macro scopes.
    pub fn str_scoped(&mut self, namespace: Name, suffix: &str) -> Name {
        if !self.has_macro_scopes(namespace) { return self.str(namespace, suffix); }
        let component = self.str(Name::ANON, suffix);
        self.append_scoped(namespace, component)
    }
    /// Look up an existing suffixed name, carrying the namespace's macro scopes to the end.
    pub fn find_str_scoped(&self, namespace: Name, suffix: &str) -> Option<Name> {
        let base = self.erase_macro_scopes(namespace);
        let mut name = self.find_str(base, suffix)?;
        if base != namespace {
            let mut scope = Vec::new();
            let mut n = namespace;
            while n != base {
                scope.push(self.part(n));
                n = self.prefix(n);
            }
            for part in scope.into_iter().rev() { name = self.find(name, part)?; }
        }
        Some(name)
    }
    pub fn is_prefix_of(&self, p: Name, mut n: Name) -> bool {
        let (lp, mut ln) = (self.num_parts(p), self.num_parts(n));
        while ln > lp {
            n = self.prefix(n);
            ln -= 1;
        }
        n == p
    }
    /// `n` with prefix `p` removed, if `p` is a prefix.
    pub fn strip_prefix(&mut self, p: Name, n: Name) -> Option<Name> {
        if n == p {
            return Some(Name::ANON);
        }
        if n.is_anon() {
            return None;
        }
        let pre = self.prefix(n);
        let part = self.part(n);
        let r = self.strip_prefix(p, pre)?;
        Some(self.mk(r, part))
    }
    /// Lean's `Name.appendAfter`: `n`'s last string component extended by `suffix`, in the name before its macro
    /// scopes when it has some (`modifyBase`).
    pub fn append_after(&mut self, n: Name, suffix: &str) -> Name {
        let mut tail = n;
        while !tail.is_anon() && matches!(self.part(tail), Part::Num(_)) {
            tail = self.prefix(tail);
        }
        let mut base = n;
        if self.last_str(tail) == Some("_hyg") {
            let mut p = self.prefix(tail);
            while !p.is_anon() {
                if self.last_str(p) == Some("_@") {
                    base = self.prefix(p);
                    break;
                }
                p = self.prefix(p);
            }
        }
        let out = match self.last_str(base) {
            Some(s) => self.str(self.prefix(base), &format!("{s}{suffix}")),
            None => self.str(base, suffix),
        };
        // `MacroScopesView.review` emits a suffix only when there are numeric scopes.
        if base == n || tail == n {
            return out;
        }
        let scopes = self.strip_prefix(base, n).expect("macro scope prefix");
        self.append(out, scopes)
    }
    pub fn has_macro_scopes(&self, mut n: Name) -> bool {
        // Macro scopes end in a numeral after a `_hyg` marker; check for `_@`.
        while !n.is_anon() {
            if let Part::Str(s) = self.part(n)
                && self.sym_str(s) == "_@"
            {
                return true;
            }
            n = self.prefix(n);
        }
        false
    }
    /// The name without macro scopes: the components before `_@`.
    pub fn erase_macro_scopes(&self, n: Name) -> Name {
        let mut m = n;
        let mut cut = None;
        while !m.is_anon() {
            if let Part::Str(s) = self.part(m)
                && self.sym_str(s) == "_@"
            {
                cut = Some(self.prefix(m));
            }
            m = self.prefix(m);
        }
        cut.unwrap_or(n)
    }
    /// Whether some component starts with `_` (Lean's `isInternal`).
    pub fn is_internal(&self, mut n: Name) -> bool {
        while !n.is_anon() {
            if let Part::Str(s) = self.part(n)
                && self.sym_str(s).starts_with('_')
            {
                return true;
            }
            n = self.prefix(n);
        }
        false
    }
    pub fn is_private(&self, n: Name) -> bool {
        let r = self.root(n);
        self.last_str(r) == Some("_private")
    }
    pub fn display(&self, n: Name) -> String {
        if n.is_anon() {
            return "[anonymous]".into();
        }
        let mut s = String::new();
        for (i, p) in self.parts(n).into_iter().enumerate() {
            if i > 0 {
                s.push('.');
            }
            match p {
                Part::Str(x) => s.push_str(self.sym_str(x)),
                Part::Num(k) => s.push_str(&k.to_string()),
            }
        }
        s
    }

    /// The number of symbols.
    pub fn sym_count(&self) -> usize {
        self.sym_end.len()
    }
    /// The hash tables of every name and symbol, as `map_base` reads them.
    fn tables(&self) -> (Vec<u32>, Vec<u32>) {
        let n = self.len();
        let nsyms = self.sym_end.len() as u32;
        let mut name_table = vec![0u32; (2 * n).next_power_of_two()];
        for i in 1..n as u32 {
            let mut j = slot(part_hash(self.prefix(Name(i)), self.part(Name(i))), name_table.len());
            while name_table[j] != 0 {
                j = (j + 1) & (name_table.len() - 1);
            }
            name_table[j] = i + 1;
        }
        let mut sym_table = vec![0u32; (2 * nsyms as usize).max(2).next_power_of_two()];
        for i in 0..nsyms {
            let mut j = slot(str_hash(self.sym_str(i)), sym_table.len());
            while sym_table[j] != 0 {
                j = (j + 1) & (sym_table.len() - 1);
            }
            sym_table[j] = i + 1;
        }
        (name_table, sym_table)
    }
    /// Write every name and symbol to `dir` as a base for `map_base`, with its hash tables.
    pub fn save(&self, dir: &Path) -> std::io::Result<()> {
        let (name_table, sym_table) = self.tables();
        let write = |f: &str, b: &[u8]| crate::env::replace(&dir.join(f), b);
        write("name_nodes.bin", bytemuck::cast_slice(self.nodes.as_slice()))?;
        write("name_depth.bin", bytemuck::cast_slice(self.depth.as_slice()))?;
        write("sym_end.bin", bytemuck::cast_slice(self.sym_end.as_slice()))?;
        write("sym_bytes.bin", self.sym_bytes.as_slice())?;
        write("name_table.bin", bytemuck::cast_slice(&name_table))?;
        write("sym_table.bin", bytemuck::cast_slice(&sym_table))
    }
    /// The first `names` names and `syms` symbols that `save` wrote to `dir`, mapped, with hash tables of their own.
    pub fn map_prefix(dir: &Path, names: usize, syms: usize) -> Names {
        let mut n = Names {
            nodes: MapVec::of_file(&dir.join("name_nodes.bin")),
            depth: MapVec::of_file(&dir.join("name_depth.bin")),
            sym_bytes: MapVec::of_file(&dir.join("sym_bytes.bin")),
            sym_end: MapVec::of_file(&dir.join("sym_end.bin")),
            ..Default::default()
        };
        assert!(names <= n.nodes.len() && syms <= n.sym_end.len(), "a prefix beyond the snapshot's names");
        n.nodes.truncate(names);
        n.depth.truncate(names);
        n.sym_bytes.truncate(if syms == 0 { 0 } else { n.sym_end[syms - 1] as usize });
        n.sym_end.truncate(syms);
        let (name_table, sym_table) = n.tables();
        n.base = Base { name_table: Vec::leak(name_table), sym_table: Vec::leak(sym_table), names, symbols: syms };
        n
    }
    /// The names `save` wrote to `dir`, mapped.
    pub fn map_base(dir: &Path) -> Names {
        let nodes = MapVec::of_file(&dir.join("name_nodes.bin"));
        let sym_end = MapVec::of_file(&dir.join("sym_end.bin"));
        let base = Base {
            name_table: bytemuck::cast_slice(map(&dir.join("name_table.bin"))),
            sym_table: bytemuck::cast_slice(map(&dir.join("sym_table.bin"))),
            names: nodes.len(),
            symbols: sym_end.len(),
        };
        Names {
            base,
            nodes,
            depth: MapVec::of_file(&dir.join("name_depth.bin")),
            sym_bytes: MapVec::of_file(&dir.join("sym_bytes.bin")),
            sym_end,
            ..Default::default()
        }
    }
}

/// Interned names appended after a shared snapshot, in their allocation order.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct NameDelta(Vec<(Name, Component)>);

#[derive(serde::Serialize, serde::Deserialize)]
enum Component { Str(String), Num(u64) }

impl NameDelta {
    pub(crate) fn capture(names: &Names, first: usize) -> Self {
        Self((first..names.len()).map(|i| {
            let n = Name(i as u32);
            (names.prefix(n), match names.part(n) {
                Part::Str(s) => Component::Str(names.sym_str(s).to_string()), Part::Num(k) => Component::Num(k),
            })
        }).collect())
    }

    pub(crate) fn restore(self, names: &mut Names) {
        let first = names.len();
        for (i, (prefix, part)) in self.0.into_iter().enumerate() {
            let n = match part { Component::Str(s) => names.str(prefix, &s), Component::Num(k) => names.num(prefix, k) };
            assert_eq!(n.0 as usize, first + i, "cached name table");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_hash_matches_runtime_computed_fields_across_name_extensions() {
        use lean_rt::name::{anonymous, hash, mk_num, mk_str};
        let mut names = Names::new();
        let mut prefix = Name::ANON;
        let mut object = anonymous().to_owned();
        for i in 0..64u64 {
            let prefix_hash = names.lean_hash(prefix);
            if i % 3 == 0 {
                prefix = names.mk(prefix, Part::Num(i));
                object = mk_num(object, i);
            } else {
                let text = format!("α_component_{i}");
                let sym = names.sym(&text);
                prefix = names.mk(prefix, Part::Str(sym));
                object = mk_str(object, &text);
            }
            assert_eq!(names.lean_hash(prefix), hash(object.borrow()));
            assert_eq!(names.lean_hash(names.prefix(prefix)), prefix_hash);
            assert_eq!(names.lean_hash(prefix), hash(object.borrow()));
            let sibling = names.str(prefix, "sibling");
            let sibling_object = mk_str(object.clone(), "sibling");
            assert_eq!(names.lean_hash(sibling), hash(sibling_object.borrow()));
        }
        assert_eq!(names.lean_hash(Name::ANON), 1723);
    }

    #[test]
    fn mapped_names_and_prefixes_intern_identically_with_appended_components() {
        let dir = std::env::temp_dir().join(format!("leap-names-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let mut names = Names::new();
        let a = names.of("Base.child");
        let count = names.len();
        let symbols = names.sym_end.len();
        names.of("Future.only");
        names.save(&dir).unwrap();
        for mut mapped in [Names::map_base(&dir), Names::map_prefix(&dir, count, symbols)] {
            assert_eq!(mapped.of("Base.child"), a);
            let extension = mapped.of("Added.child");
            let numbered = mapped.num(extension, 73);
            assert_eq!(mapped.append(Name::ANON, numbered), numbered);
            assert_eq!(mapped.append(extension, Name::ANON), extension);
            let tail = mapped.of("Tail.more");
            let appended = mapped.append(extension, tail);
            assert_eq!(mapped.display(appended), "Added.child.Tail.more");
            for name in [a, extension, numbered, appended] {
                assert_eq!(mapped.mk(mapped.prefix(name), mapped.part(name)), name);
                assert_eq!(mapped.find(mapped.prefix(name), mapped.part(name)), Some(name));
            }
            let first = mapped.len();
            assert_eq!(mapped.append(extension, tail), appended);
            assert_eq!(mapped.len(), first);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}

#[cfg(test)]
mod publication_tests {
    use super::*;

    #[test]
    fn published_names_keep_their_spelling_and_exclude_later_names() {
        let mut names = Names::new();
        let prefix = names.str(Name::ANON, "Compiler");
        let old = names.num(prefix, 12);
        let published = names.publish();
        let new = names.str(old, "later");
        drop(names);
        std::thread::spawn(move || {
            assert!(matches!(published.component(old), Some((p, NameComponent::Num(12))) if p == prefix));
            assert!(matches!(published.component(prefix), Some((Name::ANON, NameComponent::Str("Compiler")))));
            assert!(published.component(new).is_none());
        }).join().unwrap();
    }

    #[test]
    fn persisted_slab_prefix_is_stable_across_append_and_release() {
        const LOCAL_CAP: usize = crate::expr::LOCAL_CAP;
        let mut slab = Slab::<u64, LOCAL_CAP>::new(2);
        slab.persist(17);
        let prefix = slab.persisted_prefix();
        let ready = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let ready_ref = &ready;
            let read = scope.spawn(move || {
                ready_ref.wait();
                assert_eq!(prefix.as_slice(), &[17]);
            });
            slab.persist(29);
            assert_eq!(slab.persisted(), &[17, 29]);
            drop(slab);
            ready.wait();
            read.join().unwrap();
        });
    }

    #[test]
    fn slab_reclamation_preserves_live_partial_pages_and_persisted_terms() {
        const LOCAL_CAP: usize = crate::expr::LOCAL_CAP;
        let mut slab = Slab::<u64, LOCAL_CAP>::new(1);
        let count = (4 << 20) / 8;
        let kept = (2 << 20) / 8 + 3;
        for i in 0..count { slab.push(i as u64 + 1); }
        slab.persist(0x123456789);
        slab.truncate(kept);
        let page = slab.release_unused();
        for i in 0..kept { assert_eq!(*slab.at(i), i as u64 + 1); }
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
        let discarded = (kept * 8).div_ceil(page) * page / 8;
        // The discarded page remains mapped and is demand-zero memory.
        assert_eq!(slab.mapping.slice(discarded, 1)[0], 0);
        for i in kept..count { slab.push(i as u64 + 2); }
        slab.release_unused();
        for i in kept..count { assert_eq!(*slab.at(i), i as u64 + 2); }
        slab.truncate(0);
        slab.release_unused();
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
    }
}

/// A name as the JSON array of its components (stock's exports write names so).
pub fn name_json(names: &Names, n: Name) -> serde_json::Value {
    let mut parts = Vec::new();
    let mut cur = n;
    while cur != Name::ANON {
        parts.push(match names.part(cur) {
            Part::Str(s) => serde_json::Value::String(names.sym_str(s).to_string()),
            Part::Num(k) => serde_json::json!(k),
        });
        cur = names.prefix(cur);
    }
    parts.reverse();
    serde_json::Value::Array(parts)
}
