//! Hash-consed expressions in one store: an immutable base holding the
//! environment's terms (mapped from a snapshot) and a growable local part for
//! the terms made while elaborating, discarded after each declaration.
pub(crate) mod syntax_value;
use crate::level::{self, Level, LevelStore, Levels};
use crate::name::Name;
use bytemuck::{Pod, Zeroable};
use num_bigint::BigUint;
use std::hash::BuildHasher;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Expr(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum BI {
    Default,
    Implicit,
    StrictImplicit,
    Inst,
}

impl BI {
    pub fn code(self) -> u8 {
        self as u8
    }
    #[inline]
    pub fn of_code(c: u8) -> BI {
        match c {
            0 => BI::Default,
            1 => BI::Implicit,
            2 => BI::StrictImplicit,
            _ => BI::Inst,
        }
    }
    pub fn is_explicit(self) -> bool {
        self == BI::Default
    }
}

/// The view of a node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum E {
    BVar(u32),
    FVar(u32),
    MVar(u32),
    Sort(Level),
    Const(Name, Levels),
    App(Expr, Expr),
    Lam(Name, BI, Expr, Expr),
    Pi(Name, BI, Expr, Expr),
    /// A let: name, type, value, body, and whether it is non-dependent.
    Let(Name, Expr, Expr, Expr, bool),
    /// A natural number literal that fits in 64 bits.
    Nat(u64),
    /// A larger natural number literal, an index into the store's big numbers.
    BigNat(u32),
    Str(u32),
    Proj(Name, ProjIndex, Expr),
    /// A term annotated with metadata, an index into the store's metadata maps.
    MData(KV, Expr),
}

/// A projection index, inline when it fits in a word and otherwise interned in `Exprs::bignats`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ProjIndex {
    Small(u32),
    Big(u32),
}

impl ProjIndex {
    #[inline]
    pub fn small(self) -> Option<u32> {
        match self {
            Self::Small(i) => Some(i),
            Self::Big(_) => None,
        }
    }
}

/// A metadata map: an index into [`Exprs::kvs`], whose entries keep the order they were given in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct KV(pub u32);

/// Lean's `DataValue`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum KVal {
    Str(Box<str>),
    Bool(bool),
    Name(Name),
    Nat(BigUint),
    Int(num_bigint::BigInt),
    Syntax(std::rc::Rc<syntax_value::SyntaxValue>),
}

/// The snapshot form of a node. In local storage, an application's unused `c` and `d` cache its head and arity.
#[derive(Clone, Copy, Eq, Pod, Zeroable, Hash, Debug)]
#[repr(C)]
pub struct Node {
    pub tag: u32,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
}

impl PartialEq for Node {
    /// Field by field, compared in three words.
    #[inline(always)]
    fn eq(&self, o: &Node) -> bool {
        let w = |n: &Node| (n.tag as u64 | (n.a as u64) << 32, n.b as u64 | (n.c as u64) << 32, n.d);
        w(self) == w(o)
    }
}

pub(crate) const T_BVAR: u32 = 0;
pub(crate) const T_FVAR: u32 = 1;
const T_MVAR: u32 = 2;
const T_SORT: u32 = 3;
const T_CONST: u32 = 4;
pub(crate) const T_APP: u32 = 5;
pub(crate) const T_LAM: u32 = 6;
pub(crate) const T_PI: u32 = 7;
pub(crate) const T_LET: u32 = 8;
const T_NAT: u32 = 9;
const T_BIGNAT: u32 = 10;
const T_STR: u32 = 11;
pub(crate) const T_PROJ: u32 = 12;
pub(crate) const T_MDATA: u32 = 13;

impl Node {
    #[inline]
    fn canonical(mut self) -> Self {
        if self.tag == T_APP { self.c = 0; self.d = 0; }
        self
    }

    pub fn of(e: E) -> Node {
        let n = |tag, a, b, c, d| Node { tag, a, b, c, d };
        match e {
            E::BVar(i) => n(T_BVAR, i, 0, 0, 0),
            E::FVar(i) => n(T_FVAR, i, 0, 0, 0),
            E::MVar(i) => n(T_MVAR, i, 0, 0, 0),
            E::Sort(l) => n(T_SORT, l.0, 0, 0, 0),
            E::Const(c, us) => n(T_CONST, c.0, us.0, 0, 0),
            E::App(f, a) => n(T_APP, f.0, a.0, 0, 0),
            E::Lam(x, bi, t, b) => n(T_LAM | (bi.code() as u32) << 8, x.0, t.0, b.0, 0),
            E::Pi(x, bi, t, b) => n(T_PI | (bi.code() as u32) << 8, x.0, t.0, b.0, 0),
            E::Let(x, t, v, b, nd) => n(T_LET | (nd as u32) << 8, x.0, t.0, v.0, b.0),
            E::Nat(k) => n(T_NAT, k as u32, (k >> 32) as u32, 0, 0),
            E::BigNat(i) => n(T_BIGNAT, i, 0, 0, 0),
            E::Str(i) => n(T_STR, i, 0, 0, 0),
            E::Proj(s, ProjIndex::Small(i), x) => n(T_PROJ, s.0, i, x.0, 0),
            E::Proj(s, ProjIndex::Big(i), x) => n(T_PROJ, s.0, i, x.0, 1),
            E::MData(kv, x) => n(T_MDATA, kv.0, x.0, 0, 0),
        }
    }
    #[inline]
    pub fn view(&self) -> E { NodeFields::view(self) }
}

/// Read the fields needed by a node operation directly in both representations.
trait NodeFields {
    fn tag(&self) -> u32;
    fn a(&self) -> u32;
    fn b(&self) -> u32;
    fn c(&self) -> u32;
    fn d(&self) -> u32;

    #[inline]
    fn same_term(&self, n: &Node) -> bool {
        let prefix = u64::from(self.tag()) | (u64::from(self.a()) << 32);
        let expected = u64::from(n.tag) | (u64::from(n.a) << 32);
        prefix == expected && self.b() == n.b
            && (n.tag == T_APP || (self.c() == n.c && self.d() == n.d))
    }

    #[inline]
    fn application(&self) -> Option<(Expr, Expr)> {
        (self.tag() == T_APP).then(|| (Expr(self.a()), Expr(self.b())))
    }

    #[inline]
    fn view(&self) -> E {
        let bi = || BI::of_code((self.tag() >> 8) as u8);
        match self.tag() & 0xff {
            T_BVAR => E::BVar(self.a()),
            T_FVAR => E::FVar(self.a()),
            T_MVAR => E::MVar(self.a()),
            T_SORT => E::Sort(Level(self.a())),
            T_CONST => E::Const(Name(self.a()), Levels(self.b())),
            T_APP => E::App(Expr(self.a()), Expr(self.b())),
            T_LAM => E::Lam(Name(self.a()), bi(), Expr(self.b()), Expr(self.c())),
            T_PI => E::Pi(Name(self.a()), bi(), Expr(self.b()), Expr(self.c())),
            T_LET => E::Let(Name(self.a()), Expr(self.b()), Expr(self.c()), Expr(self.d()), (self.tag() >> 8) != 0),
            T_NAT => E::Nat(self.a() as u64 | (self.b() as u64) << 32),
            T_BIGNAT => E::BigNat(self.a()),
            T_STR => E::Str(self.a()),
            T_PROJ => {
                let index = if self.d() == 0 { ProjIndex::Small(self.b()) } else { ProjIndex::Big(self.b()) };
                E::Proj(Name(self.a()), index, Expr(self.c()))
            }
            T_MDATA => E::MData(KV(self.a()), Expr(self.b())),
            _ => unreachable!("bad node tag"),
        }
    }
}

impl NodeFields for Node {
    #[inline] fn tag(&self) -> u32 { self.tag }
    #[inline] fn a(&self) -> u32 { self.a }
    #[inline] fn b(&self) -> u32 { self.b }
    #[inline] fn c(&self) -> u32 { self.c }
    #[inline] fn d(&self) -> u32 { self.d }
}

/// Live terms need only a 16-bit tag: the opcode is in the low byte and binder
/// information in the next byte. All child IDs and cached spine fields stay full-width.
#[derive(Clone, Copy)]
#[repr(C, packed(2))]
struct StoredNode {
    tag: u16,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

impl StoredNode {
    #[inline]
    fn pack(n: Node) -> Self {
        debug_assert!(u16::try_from(n.tag).is_ok());
        Self { tag: n.tag as u16, a: n.a, b: n.b, c: n.c, d: n.d }
    }

    #[inline]
    fn unpack(self) -> Node {
        Node { tag: u32::from(self.tag), a: self.a, b: self.b, c: self.c, d: self.d }
    }

    /// The hash of the node interned as this one: an application's without its cached spine.
    #[inline]
    fn hash(&self) -> u32 {
        let mut n = self.unpack();
        if n.tag == T_APP { (n.c, n.d) = (0, 0); }
        hash_node(&n)
    }
}

impl NodeFields for StoredNode {
    #[inline] fn tag(&self) -> u32 { u32::from(self.tag) }
    #[inline] fn a(&self) -> u32 { self.a }
    #[inline] fn b(&self) -> u32 { self.b }
    #[inline] fn c(&self) -> u32 { self.c }
    #[inline] fn d(&self) -> u32 { self.d }
}

pub const F_FVAR: u32 = 1;
pub const F_MVAR: u32 = 2;
pub const F_LMVAR: u32 = 4;
pub const F_LPARAM: u32 = 8;
pub const F_LET: u32 = 16;
pub const F_PROJ: u32 = 32;
pub const F_MDATA: u32 = 64;
const F_WIDE_PROJ: u32 = 128;

/// Cached data of a node: its hash and `(loose bvar range << 8) | flags`.
#[derive(Clone, Copy, PartialEq, Eq, Pod, Zeroable, Debug, Default)]
#[repr(C)]
pub struct Info {
    pub hash: u32,
    pub data: u32,
}

/// Flags and loose bound variable range used by expression traversals.
#[derive(Clone, Copy)]
pub struct Properties(u32);

impl Properties {
    pub fn lbr(self) -> u32 {
        self.0 >> 8
    }
    pub fn flags(self) -> u32 {
        self.0 & 0xff
    }
}

pub fn hash_node(n: &Node) -> u32 {
    let mut h: u64 = (n.tag as u64) ^ ((n.a as u64) << 32);
    h = h.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^= (n.b as u64) | ((n.c as u64) << 32);
    h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h ^= h >> 31;
    h ^= n.d as u64;
    h = h.wrapping_mul(0x94D0_49BB_1331_11EB);
    h ^= h >> 29;
    (h >> 32) as u32
}

/// Linear probing over local node indices and hash fingerprints. Empty slots are zero; occupied slots hold
/// the one-based index below the hash bits outside the mask, the smallest power of two minus one that covers the
/// table. A hash's probe starts at its bits under the mask scaled to the table. Full equality resolves collisions.
struct LocalTable {
    slots: Vec<u32>,
    len: usize,
    mask: u32,
    /// The number of bits under `mask`.
    bits: u32,
}

impl LocalTable {
    fn new() -> LocalTable {
        LocalTable::with_capacity(1 << 12)
    }
    fn with_capacity(cap: usize) -> LocalTable {
        let bits = cap.next_power_of_two().trailing_zeros();
        LocalTable { slots: vec![0; cap], len: 0, mask: ((1u64 << bits) - 1) as u32, bits }
    }
    /// The slot where the probe for hash `h` starts.
    #[inline(always)]
    fn home(&self, h: u32) -> usize {
        ((u64::from(h & self.mask) * self.slots.len() as u64) >> self.bits) as usize
    }
    /// The local index of a node equal to `n`, or the slot where it would go.
    #[inline(always)]
    fn find(&self, h: u32, n: &Node, nodes: &[StoredNode]) -> Result<u32, usize> {
        let fingerprint = h & !self.mask;
        let mut i = self.home(h);
        loop {
            let s = self.slots[i];
            if s == 0 {
                return Err(i);
            }
            let id = (s ^ fingerprint).wrapping_sub(1) as usize;
            if id < nodes.len() && nodes[id].same_term(n) {
                return Ok(id as u32);
            }
            i += 1;
            if i == self.slots.len() { i = 0; }
        }
    }
    /// Record local index `idx` with hash `h` at the empty `slot` returned by `find`.
    #[inline]
    fn insert(&mut self, slot: usize, h: u32, idx: u32, hashes: impl Iterator<Item = u32>) {
        self.slots[slot] = (idx + 1) | (h & !self.mask);
        self.len += 1;
        // Large declarations keep the index at most 75% full, and grow it in steps of half its size or a third, so
        // that a declaration of tens of millions of terms commits at most half again the array it needs. The small
        // tables double and retain spare buckets for their frequent unsuccessful probes.
        let cap = self.slots.len();
        if cap < 1 << 25 {
            if self.len * 2 > cap { self.rebuild(if cap < 1 << 24 { cap * 2 } else { Self::step(cap) }, hashes); }
        } else if self.len * 4 > cap * 3 {
            self.rebuild(Self::step(cap), hashes);
        }
    }
    /// The capacity after `cap` past the doubling sizes: alternately half again a power of two and the next power.
    fn step(cap: usize) -> usize {
        if cap.is_power_of_two() { cap / 2 * 3 } else { cap / 3 * 4 }
    }
    /// Re-insert the nodes in ID order into a table of `cap` slots.
    fn rebuild(&mut self, cap: usize, hashes: impl Iterator<Item = u32>) {
        // Release the old index before allocating its replacement.
        drop(std::mem::take(&mut self.slots));
        *self = LocalTable::with_capacity(cap);
        for (idx, hash) in hashes.enumerate() {
            let mut i = self.home(hash);
            while self.slots[i] != 0 {
                i += 1;
                if i == cap { i = 0; }
            }
            self.slots[i] = (idx as u32 + 1) | (hash & !self.mask);
            self.len += 1;
        }
    }
}

/// Immutable dependency nodes. All node reads borrow this owner, so releasing the
/// mapping between modules cannot overlap a borrow of its contents.
pub struct BaseNodes {
    nodes: std::ptr::NonNull<[Node]>,
    image: Option<memmap2::Mmap>,
}

// SAFETY: a base contains immutable nodes, backed by its owned mapping or by a static slice.
unsafe impl Send for BaseNodes {}
unsafe impl Sync for BaseNodes {}

impl BaseNodes {
    pub fn from_static(nodes: &'static [Node]) -> Self {
        Self { nodes: std::ptr::NonNull::from(nodes), image: None }
    }

    pub(crate) fn from_snapshot(image: Option<memmap2::Mmap>, prefix: Option<usize>) -> Self {
        let nodes: &[Node] = image.as_ref().map_or(&[], |map| bytemuck::cast_slice(&map[..]));
        let nodes = std::ptr::NonNull::from(&nodes[..prefix.unwrap_or(nodes.len())]);
        Self { nodes, image }
    }

    pub(crate) fn release_pages(&mut self) {
        if let Some(image) = &mut self.image {
            // SAFETY: this owner exclusively borrows the mapped range. Snapshot writers
            // replace the file by rename, so subsequent faults restore the same nodes.
            unsafe { image.unchecked_advise(memmap2::UncheckedAdvice::DontNeed) }.expect("release dependency node pages");
        }
    }
}

impl Default for BaseNodes {
    fn default() -> Self { Self::from_static(&[]) }
}

impl std::ops::Deref for BaseNodes {
    type Target = [Node];

    #[inline]
    fn deref(&self) -> &[Node] {
        // SAFETY: the node slice is static or comes from the immutable mapping owned by self.
        unsafe { self.nodes.as_ref() }
    }
}

/// The dependency terms and their lookup tables.
#[derive(Default)]
pub struct Base<'a> {
    pub nodes: BaseNodes,
    pub info: &'a [Info],
    pub properties: &'a [u16],
    /// Open-addressing index of `nodes` by hash, with fingerprints above `id + 1`, 0 empty.
    pub table: &'a [u32],
}

/// The first id of the persistent segment of levels, level lists, big numbers and strings: what
/// [`crate::env::Store::persist`] copies there outlives the declaration that made it. Persisted terms have ids
/// from `base + LOCAL_CAP`, after the declaration's own.
pub const PERSIST_BASE: u32 = 1 << 30;
/// The index range reserved for terms local to a declaration or the ingest of an environment.
pub const LOCAL_CAP: usize = 1 << 28;

/// The terms (or their data) made after the environment: a declaration's from index 0, the persisted ones from
/// `LOCAL_CAP`, in one mapping whose pages are committed when written, so one subtraction finds either.
struct Slab<T: Copy> {
    mapping: std::sync::Arc<SlabMapping<T>>,
    ptr: *mut T,
    len: usize,
    plen: usize,
    persistent_capacity: usize,
    /// Largest local prefix truncated since unused pages were returned to the OS.
    truncated: usize,
    /// Where the file-backed part of the persistent region starts, in bytes, once it has one: the pages before are the
    /// anonymous memory the first backing found written.
    backed_from: Option<usize>,
}

/// The owner of a slab reservation. A persisted prefix keeps it mapped after the writer leaves.
struct SlabMapping<T> {
    ptr: *mut T,
    bytes: usize,
}

// SAFETY: the mapping owner provides no data access. Slab has exclusive access to its local segment
// and appends its persisted entries. Readers can only borrow initialized persisted entries.
unsafe impl<T: Send> Send for SlabMapping<T> {}
unsafe impl<T: Sync> Sync for SlabMapping<T> {}

impl<T> Drop for SlabMapping<T> {
    fn drop(&mut self) {
        // SAFETY: the reservation is unmapped by its last owner.
        unsafe { libc::munmap(self.ptr.cast(), self.bytes); }
    }
}

/// A read-only prefix of the terms persisted at the time it was taken.
struct PersistedSlab<T> {
    mapping: std::sync::Arc<SlabMapping<T>>,
    len: usize,
}

impl<T> PersistedSlab<T> {
    fn as_slice(&self) -> &[T] {
        // SAFETY: the writer initialized the prefix before it was shared and never overwrites it.
        unsafe { std::slice::from_raw_parts(self.mapping.ptr.add(LOCAL_CAP), self.len) }
    }
}

impl<T: Copy> Slab<T> {
    fn new(persistent_capacity: usize) -> Slab<T> {
        let bytes = (LOCAL_CAP + persistent_capacity) * std::mem::size_of::<T>();
        // SAFETY: an anonymous private mapping, owned by the slab and unmapped when it is dropped.
        let p = unsafe {
            libc::mmap(std::ptr::null_mut(), bytes, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0)
        };
        assert!(p != libc::MAP_FAILED, "mapping the term store");
        let ptr = p.cast::<T>();
        Slab { mapping: std::sync::Arc::new(SlabMapping { ptr, bytes }), ptr, len: 0, plen: 0, persistent_capacity, truncated: 0, backed_from: None }
    }
    #[inline(always)]
    fn at(&self, i: usize) -> &T {
        debug_assert!(i < self.len || (i >= LOCAL_CAP && i < LOCAL_CAP + self.plen));
        // SAFETY: `i` is below `len` or in the persisted part, both written and inside the mapping.
        unsafe { &*self.ptr.add(i) }
    }
    fn len(&self) -> usize {
        self.len
    }
    fn push(&mut self, x: T) {
        assert!(self.len < LOCAL_CAP, "a declaration made more than {LOCAL_CAP} terms");
        // SAFETY: inside the mapping's local part.
        unsafe { self.ptr.add(self.len).write(x) };
        self.len += 1;
    }
    fn truncate(&mut self, n: usize) {
        self.truncated = self.truncated.max(self.len);
        self.len = self.len.min(n);
    }
    fn release_unused(&mut self) {
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        assert!(page > 0, "the OS page size");
        let page = page as usize;
        let size = std::mem::size_of::<T>();
        // Keep a small reusable prefix; persistent entries live beyond the local address range.
        let begin = (self.len * size).max(1 << 20).div_ceil(page) * page;
        let end = (self.truncated * size).div_ceil(page) * page;
        if begin < end {
            // SAFETY: whole pages of this slab's private mapping, beyond its live local prefix and
            // before the persistent segment. Slab elements are Copy and require no destruction.
            let result = unsafe { libc::madvise((self.ptr as *mut u8).add(begin).cast(), end - begin, libc::MADV_DONTNEED) };
            assert_eq!(result, 0, "release unused term pages: {}", std::io::Error::last_os_error());
        }
        self.truncated = self.len;
    }
    fn persisted_capacity_bytes(&self) -> usize {
        self.persistent_capacity * std::mem::size_of::<T>()
    }

    /// Back the persistent region from the page that holds its next entry on with `file`, at the same position from
    /// `offset`, which first gets a copy of the entries persisted on that page. The pages before keep their mapping: in a
    /// process forked from one that backed them, the parent's file, which the two share.
    fn map_persisted(&mut self, file: &std::fs::File, offset: usize, page: usize) -> std::io::Result<()> {
        use std::os::{fd::AsRawFd, unix::fs::FileExt};
        assert!(std::sync::Arc::get_mut(&mut self.mapping).is_some(), "mapping a slab with live readers");
        let end = self.plen * std::mem::size_of::<T>();
        let from = end / page * page;
        // SAFETY: the `plen` entries from `LOCAL_CAP` are written, and their type is plain data.
        let base = unsafe { self.ptr.add(LOCAL_CAP).cast::<u8>() };
        let written = unsafe { std::slice::from_raw_parts(base.add(from), end - from) };
        file.write_all_at(written, (offset + from) as u64)?;
        let bytes = self.persisted_capacity_bytes() - from;
        // SAFETY: replace the persistent region of this slab's reservation from `from` with a mapping of the same contents.
        let mapped = unsafe {
            libc::mmap(base.add(from).cast(), bytes, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_SHARED | libc::MAP_FIXED,
                file.as_raw_fd(), (offset + from) as libc::off_t)
        };
        if mapped == libc::MAP_FAILED { return Err(std::io::Error::last_os_error()); }
        // A sparse lookup of an old expression should bring in its own page.
        if unsafe { libc::madvise(mapped, bytes, libc::MADV_RANDOM) } != 0 {
            return Err(std::io::Error::last_os_error());
        }
        self.backed_from.get_or_insert(from);
        Ok(())
    }

    fn release_persisted(&mut self, page: usize) {
        let Some(from) = self.backed_from else { return };
        let end = self.plen * std::mem::size_of::<T>() / page * page;
        if end <= from { return; }
        // SAFETY: these pages of the slab's persistent region are file-backed. Releasing their page mappings leaves the
        // stored entries in the file so their IDs and values remain valid.
        let result = unsafe {
            libc::madvise(self.ptr.add(LOCAL_CAP).cast::<u8>().add(from).cast(), end - from, libc::MADV_DONTNEED)
        };
        assert_eq!(result, 0, "release persisted term pages: {}", std::io::Error::last_os_error());
    }

    fn local(&self) -> &[T] {
        // SAFETY: the first `len` entries are written.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
    fn persisted(&self) -> &[T] {
        // SAFETY: the `plen` entries from `LOCAL_CAP` are written.
        unsafe { std::slice::from_raw_parts(self.ptr.add(LOCAL_CAP), self.plen) }
    }
    fn persisted_prefix(&self) -> PersistedSlab<T> {
        PersistedSlab { mapping: self.mapping.clone(), len: self.plen }
    }

    fn persist(&mut self, x: T) {
        debug_assert!(self.plen < self.persistent_capacity);
        // SAFETY: the caller reserves this index in the mapping's persistent part.
        unsafe { self.ptr.add(LOCAL_CAP + self.plen).write(x) };
        self.plen += 1;
    }
}

/// Big numbers or strings: those of the environment and the current declaration, from 0, and the persisted
/// ones, from `PERSIST_BASE`. Each value has one index, so that equal literals are one term, as Lean's `Expr`
/// equality compares literals by value.
pub struct Pool<T> {
    local: Vec<T>,
    persisted: Vec<T>,
    /// Pool indices, built on first use; values stay in their owning segments.
    index: Option<hashbrown::HashTable<u32>>,
}

impl<T> Pool<T> {
    fn value<'a>(local: &'a [T], persisted: &'a [T], i: u32) -> &'a T {
        if i >= PERSIST_BASE { &persisted[(i - PERSIST_BASE) as usize] } else { &local[i as usize] }
    }
}

impl<T: Eq + std::hash::Hash> Pool<T> {
    pub fn new(local: Vec<T>) -> Pool<T> {
        Pool { local, persisted: Vec::new(), index: None }
    }
    /// The number of entries outside the persistent segment.
    pub fn len(&self) -> usize {
        self.local.len()
    }
    fn index(&mut self) {
        if self.index.is_some() { return; }
        let mut index = hashbrown::HashTable::with_capacity(self.local.len() + self.persisted.len());
        let value = |i| Self::value(&self.local, &self.persisted, i);
        for i in (0..self.local.len() as u32).chain((0..self.persisted.len() as u32).map(|i| PERSIST_BASE + i)) {
            let hash = rustc_hash::FxBuildHasher.hash_one(value(i));
            index.entry(hash, |&j| value(j) == value(i), |&j| rustc_hash::FxBuildHasher.hash_one(value(j))).insert(i);
        }
        self.index = Some(index);
    }
    /// The index of `x`, added if it is new.
    pub fn intern(&mut self, x: T) -> u32 {
        self.index();
        let hash = rustc_hash::FxBuildHasher.hash_one(&x);
        if let Some(&i) = self.index.as_ref().unwrap().find(hash, |&i| self[i as usize] == x) {
            return i;
        }
        let i = self.local.len() as u32;
        self.local.push(x);
        let (local, persisted) = (&self.local, &self.persisted);
        self.index.as_mut().unwrap().insert_unique(hash, i,
            |&j| rustc_hash::FxBuildHasher.hash_one(Self::value(local, persisted, j)));
        i
    }
    pub fn truncate(&mut self, n: usize) {
        if let Some(index) = &mut self.index {
            for (i, x) in self.local.iter().enumerate().skip(n) {
                // A value persisted since keeps its persisted index.
                if let Ok(entry) = index.find_entry(rustc_hash::FxBuildHasher.hash_one(x), |&j| j == i as u32) {
                    entry.remove();
                }
            }
        }
        self.local.truncate(n)
    }
    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.local.iter()
    }
    fn persist(&mut self, x: T) -> u32 {
        self.index();
        let hash = rustc_hash::FxBuildHasher.hash_one(&x);
        if let Some(&i) = self.index.as_ref().unwrap().find(hash, |&i| self[i as usize] == x)
            && i >= PERSIST_BASE
        {
            return i;
        }
        self.persisted.push(x);
        let i = PERSIST_BASE + self.persisted.len() as u32 - 1;
        let (local, persisted) = (&self.local, &self.persisted);
        let value = |j| Self::value(local, persisted, j);
        self.index.as_mut().unwrap().entry(hash, |&j| value(j) == value(i),
            |&j| rustc_hash::FxBuildHasher.hash_one(value(j))).insert(i);
        i
    }
}

impl<T> std::ops::Index<usize> for Pool<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        if i >= PERSIST_BASE as usize { &self.persisted[i - PERSIST_BASE as usize] } else { &self.local[i] }
    }
}

impl<'a, T> IntoIterator for &'a Pool<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.local.iter()
    }
}

/// The expressions available to a reader at publication. Persistent IDs keep the same meaning
/// while the writer elaborates later declarations.
pub(crate) struct PublishedExpressions {
    base: std::sync::Arc<BaseNodes>,
    base_info: &'static [Info],
    base_properties: &'static [u16],
    persisted: PersistedSlab<StoredNode>,
    persisted_properties: PersistedSlab<u32>,
}

impl PublishedExpressions {
    pub(crate) fn at(&self, expr: Expr) -> Option<(Node, Properties)> {
        let index = expr.0 as usize;
        if let Some(&node) = self.base.get(index) {
            let short = self.base_properties[index];
            let properties = if short == u16::MAX { self.base_info[index].data } else { u32::from(short) };
            return Some((node, Properties(properties)));
        }
        let index = index.checked_sub(self.base.len() + LOCAL_CAP)?;
        let node = self.persisted.as_slice().get(index)?.unpack();
        let properties = self.persisted_properties.as_slice()[index];
        Some((node, Properties(properties)))
    }
}

pub struct Exprs {
    base_nodes: std::sync::Arc<BaseNodes>,
    base_info: &'static [Info],
    base_properties: &'static [u16],
    base_table: &'static [u32],
    base_id_mask: u32,
    nodes: Slab<StoredNode>,
    properties: Slab<u32>,
    persistent_page_size: Option<usize>,
    local: LocalTable,
    /// The index of the persisted terms: all of them, or in a lane those it persisted itself (`zygote_index`).
    pindex: PersistedIndex,
    /// In a lane, the index of the terms the zygote had persisted when it forked the lane: read, never written, so
    /// the lane does not copy its pages ([`Exprs::layer_for_lane`]).
    zygote_index: Option<PersistedIndex>,
    /// Direct-mapped cache in front of both tables: the last node interned per hash slot, as its id plus one (0 for
    /// none). It starts at `1 << CACHE_MIN_BITS` slots and grows fourfold, emptied, each time interning missed it more
    /// often than it has slots, up to `1 << FRONT_BITS`: a short-lived store (a realization's, a kernel request's)
    /// zeroes a few pages, not a table sized for a module's terms.
    front: Box<[u32]>,
    /// The shift of a hash that leaves its front slot: 32 minus the front's bits.
    front_shift: u32,
    front_misses: usize,
    /// Results of instantiating one bound variable, by body and value (see [`Exprs::inst1_get`]): grown as the front,
    /// by its stores, up to `1 << INST1_BITS` slots.
    inst1: Box<[[u32; 4]]>,
    inst1_shift: u32,
    inst1_puts: usize,
    inst1_gen: u32,
    pub bignats: Pool<BigUint>,
    pub strs: Pool<Box<str>>,
    /// The metadata maps (of the environment's terms, the compiler's `borrowed` annotations).
    pub kvs: Pool<Box<[(Name, KVal)]>>,
    base_len: u32,
    /// Counts of the names, levels, level lists, big numbers and strings the
    /// base can mention: a node mentioning a later one is not in the base.
    pub base_limits: [u32; 5],
    checkpoint: (usize, usize, usize, usize),
}

impl Exprs {
    pub fn new(base: Base<'static>, bignats: Vec<BigUint>, strs: Vec<Box<str>>, kvs: Vec<Box<[(Name, KVal)]>>) -> Exprs {
        assert_eq!(base.nodes.len(), base.info.len(), "a base with a node count unlike its info count");
        assert_eq!(base.nodes.len(), base.properties.len());
        let base_len = u32::try_from(base.nodes.len()).expect("the base fits in an expression ID");
        let first_persisted = base_len.checked_add(LOCAL_CAP as u32).expect("space for local expression IDs");
        // Keep the rest of the expression ID space available. The reservation and backing file are sparse.
        let persistent_capacity = (EXPR_ID_END - first_persisted) as usize;
        assert!(persistent_capacity > 0, "space for persistent expression IDs");
        let mut e = Exprs {
            base_nodes: std::sync::Arc::new(base.nodes),
            base_info: base.info,
            base_properties: base.properties,
            base_table: base.table,
            base_id_mask: index_mask(base_len),
            nodes: Slab::new(persistent_capacity),
            properties: Slab::new(persistent_capacity),
            persistent_page_size: None,
            local: LocalTable::new(),
            pindex: PersistedIndex::new(0),
            zygote_index: None,
            front: vec![0; 1 << CACHE_MIN_BITS].into_boxed_slice(),
            front_shift: 32 - CACHE_MIN_BITS,
            front_misses: 0,
            inst1: vec![[0; 4]; 1 << CACHE_MIN_BITS].into_boxed_slice(),
            inst1_shift: 64 - CACHE_MIN_BITS,
            inst1_puts: 0,
            inst1_gen: 1,
            bignats: Pool::new(bignats),
            strs: Pool::new(strs),
            kvs: Pool::new(kvs),
            base_len,
            base_limits: [u32::MAX; 5],
            checkpoint: (0, 0, 0, 0),
        };
        e.checkpoint = (0, e.bignats.len(), e.strs.len(), e.kvs.len());
        e
    }
    #[inline(always)]
    pub fn node(&self, e: Expr) -> Node {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { *self.base_nodes.get_unchecked(e.0 as usize) }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).unpack()
        }
    }
    #[inline(always)]
    pub fn get(&self, e: Expr) -> E {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { self.base_nodes.get_unchecked(e.0 as usize).view() }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).view()
        }
    }
    #[inline]
    pub(crate) fn app_children(&self, e: Expr) -> Option<(Expr, Expr)> {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { self.base_nodes.get_unchecked(e.0 as usize).application() }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).application()
        }
    }
    #[inline]
    fn same_term(&self, e: Expr, n: &Node) -> bool {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { self.base_nodes.get_unchecked(e.0 as usize).same_term(n) }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).same_term(n)
        }
    }
    #[inline(always)]
    pub fn properties(&self, e: Expr) -> Properties {
        if e.0 < self.base_len {
            let id = e.0 as usize;
            // SAFETY: both slices have one entry per base node.
            let short = unsafe { *self.base_properties.get_unchecked(id) };
            if short == u16::MAX {
                return Properties(unsafe { self.base_info.get_unchecked(id).data });
            }
            Properties(u32::from(short))
        } else {
            Properties(*self.properties.at((e.0 - self.base_len) as usize))
        }
    }
    /// The instantiation of `e`'s loose bound variable 0 by `v` made earlier in the declaration, if remembered: a
    /// direct-mapped table, as the same `let` and β-redexes are reduced again and again.
    #[inline]
    pub fn inst1_get(&self, e: Expr, v: Expr) -> Option<Expr> {
        let [a, b, r, g] = self.inst1[self.inst1_slot(e, v)];
        (a == e.0 && b == v.0 && g == self.inst1_gen).then_some(Expr(r))
    }
    #[inline]
    pub fn inst1_put(&mut self, e: Expr, v: Expr, r: Expr) {
        self.inst1_puts += 1;
        if self.inst1_puts > self.inst1.len() && self.inst1.len() < 1 << INST1_BITS {
            let bits = (64 - self.inst1_shift + 2).min(INST1_BITS);
            self.inst1 = vec![[0; 4]; 1 << bits].into_boxed_slice();
            self.inst1_shift = 64 - bits;
            self.inst1_puts = 0;
        }
        let slot = self.inst1_slot(e, v);
        self.inst1[slot] = [e.0, v.0, r.0, self.inst1_gen];
    }
    #[inline]
    fn inst1_slot(&self, e: Expr, v: Expr) -> usize {
        ((e.0 as u64 | (v.0 as u64) << 32).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.inst1_shift) as usize
    }
    /// Cache an application's head and argument count in its otherwise unused fields.
    #[inline]
    fn cache_spine(&self, mut n: Node) -> Node {
        if n.tag == T_APP {
            let (h, k) = self.app_head(Expr(n.a));
            n.c = h.0;
            n.d = k + 1;
        }
        n
    }
    /// The head of `e` and its number of arguments.
    #[inline]
    pub fn app_head(&self, e: Expr) -> (Expr, u32) {
        if e.0 >= self.base_len {
            let n = self.nodes.at((e.0 - self.base_len) as usize);
            return if u32::from(n.tag) == T_APP { (Expr(n.c), n.d) } else { (e, 0) };
        }
        let (mut e, mut k) = (e, 0);
        while let E::App(f, _) = self.get(e) {
            e = f;
            k += 1;
        }
        (e, k)
    }
    pub(crate) fn publish(&self) -> PublishedExpressions {
        PublishedExpressions {
            base: self.base_nodes.clone(), base_info: self.base_info, base_properties: self.base_properties,
            persisted: self.nodes.persisted_prefix(), persisted_properties: self.properties.persisted_prefix(),
        }
    }

    /// The number of terms in the persistent segment.
    pub fn persisted_len(&self) -> usize {
        self.nodes.plen
    }
    /// Whether `e` outlives the declaration: it is in the environment, made before the checkpoint, or persisted.
    pub fn is_lasting(&self, e: Expr) -> bool {
        e.0 < self.base_len + self.checkpoint.0 as u32 || e.0 >= self.persist_start()
    }
    /// Whether `e` was made before the checkpoint (by the environment or before the declarations).
    pub fn is_before_checkpoint(&self, e: Expr) -> bool {
        e.0 < self.base_len + self.checkpoint.0 as u32
    }
    pub fn len(&self) -> usize {
        self.base_len as usize + self.nodes.len()
    }
    /// The size of the base's table.
    pub fn base_table_len(&self) -> usize {
        self.base_table.len()
    }
    /// Write canonical snapshot nodes in id order, excluding application spine caches.
    pub fn write_nodes(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        out.write_all(bytemuck::cast_slice(&self.base_nodes))?;
        let mut buffer = Vec::with_capacity(4096);
        for chunk in self.nodes.local().chunks(4096) {
            buffer.clear();
            buffer.extend(chunk.iter().map(|n| n.unpack().canonical()));
            out.write_all(bytemuck::cast_slice(&buffer))?;
        }
        Ok(())
    }
    /// Write the base's info followed by the local hashes and properties in term-ID order.
    pub fn write_info(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        out.write_all(bytemuck::cast_slice(self.base_info))?;
        let mut buffer = Vec::with_capacity(4096);
        for (nodes, properties) in self.nodes.local().chunks(4096).zip(self.properties.local().chunks(4096)) {
            buffer.clear();
            buffer.extend(nodes.iter().zip(properties).map(|(node, &data)| Info { hash: node.hash(), data }));
            out.write_all(bytemuck::cast_slice(&buffer))?;
        }
        Ok(())
    }
    /// The hashes of the local terms, in ID order.
    pub fn local_hashes(&self) -> impl Iterator<Item = u32> + '_ {
        self.nodes.local().iter().map(StoredNode::hash)
    }
    pub fn snapshot_table(&self) -> Vec<u32> {
        let hashes = self.base_info.iter().map(|info| info.hash).chain(self.local_hashes());
        build_table(self.len(), hashes)
    }
    pub fn local_len(&self) -> usize {
        self.nodes.len()
    }
    pub fn is_base(&self, e: Expr) -> bool {
        e.0 < self.base_len
    }
    #[inline]
    pub fn lbr(&self, e: Expr) -> u32 {
        self.properties(e).lbr()
    }
    #[inline]
    pub fn flags(&self, e: Expr) -> u32 {
        self.properties(e).flags()
    }
    pub fn has_wide_projection(&self, e: Expr) -> bool {
        self.flags(e) & F_WIDE_PROJ != 0
    }
    pub fn has_fvar(&self, e: Expr) -> bool {
        self.flags(e) & F_FVAR != 0
    }
    pub fn has_mvar(&self, e: Expr) -> bool {
        self.flags(e) & F_MVAR != 0
    }
    pub fn has_lmvar(&self, e: Expr) -> bool {
        self.flags(e) & F_LMVAR != 0
    }
    pub fn has_any_mvar(&self, e: Expr) -> bool {
        self.flags(e) & (F_MVAR | F_LMVAR) != 0
    }
    pub fn has_lparam(&self, e: Expr) -> bool {
        self.flags(e) & F_LPARAM != 0
    }
    pub fn closed(&self, e: Expr) -> bool {
        self.lbr(e) == 0
    }

    /// The cached data of a node from its children's.
    fn compute_properties(&self, lv: &LevelStore, n: &Node) -> u32 {
        let lflags = |f: u8| {
            (if f & level::HAS_MVAR != 0 { F_LMVAR } else { 0 }) | (if f & level::HAS_PARAM != 0 { F_LPARAM } else { 0 })
        };
        let (lbr, flags) = match n.view() {
            E::BVar(i) => (i + 1, 0),
            E::FVar(_) => (0, F_FVAR),
            E::MVar(_) => (0, F_MVAR),
            E::Sort(l) => (0, lflags(lv.flags(l))),
            E::Const(_, us) => (0, lflags(lv.list_flags(us))),
            E::App(f, a) => {
                let (x, y) = (self.properties(f), self.properties(a));
                (x.lbr().max(y.lbr()), x.flags() | y.flags())
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                let (x, y) = (self.properties(t), self.properties(b));
                (x.lbr().max(y.lbr().saturating_sub(1)), x.flags() | y.flags())
            }
            E::Let(_, t, v, b, _) => {
                let (x, y, z) = (self.properties(t), self.properties(v), self.properties(b));
                (x.lbr().max(y.lbr()).max(z.lbr().saturating_sub(1)), x.flags() | y.flags() | z.flags() | F_LET)
            }
            E::Nat(_) | E::BigNat(_) | E::Str(_) => (0, 0),
            E::Proj(_, index, x) => {
                let x = self.properties(x);
                let index_flags = if matches!(index, ProjIndex::Big(_)) { F_WIDE_PROJ } else { 0 };
                (x.lbr(), x.flags() | F_PROJ | index_flags)
            }
            E::MData(_, x) => {
                let x = self.properties(x);
                (x.lbr(), x.flags() | F_MDATA)
            }
        };
        (lbr.min(0xff_ffff) << 8) | flags
    }

    fn base_find(&self, n: &Node, h: u32) -> Option<Expr> {
        let t = self.base_table;
        if t.is_empty() {
            return None;
        }
        let mask = t.len() - 1;
        let fingerprint = h & !self.base_id_mask;
        let mut i = h as usize & mask;
        loop {
            let s = t[i];
            if s == 0 {
                return None;
            }
            // A different fingerprint decodes beyond the base, so the node's bound check rejects it.
            let id = (s ^ fingerprint).wrapping_sub(1) as usize;
            if id < self.base_nodes.len() && self.base_nodes[id] == *n {
                return Some(Expr(id as u32));
            }
            i = (i + 1) & mask;
        }
    }

    /// Whether `n` can be a node of the base (all its parts are).
    #[inline]
    fn may_be_base(&self, n: &Node) -> bool {
        let b = self.base_len;
        let [names, levels, lists, nats, strs] = self.base_limits;
        match n.tag & 0xff {
            T_BVAR | T_NAT => true,
            T_FVAR | T_MVAR => false,
            T_SORT => n.a < levels,
            T_CONST => n.a < names && n.b < lists,
            T_APP => n.a < b && n.b < b,
            T_LAM | T_PI => n.a < names && n.b < b && n.c < b,
            T_LET => n.a < names && n.b < b && n.c < b && n.d < b,
            T_BIGNAT => n.a < nats,
            T_STR => n.a < strs,
            T_PROJ => n.a < names && n.c < b && (n.d == 0 || n.b < nats),
            T_MDATA => false,
            _ => true,
        }
    }

    #[inline]
    pub fn intern(&mut self, lv: &LevelStore, n: Node) -> Expr {
        let h = hash_node(&n);
        let f = self.front[(h >> self.front_shift) as usize];
        if f != 0 && self.same_term(Expr(f - 1), &n) {
            return Expr(f - 1);
        }
        let e = self.intern_slow(lv, n, h);
        self.front_misses += 1;
        if self.front_misses > self.front.len() && self.front.len() < FRONT_SIZE {
            self.grow_front();
        }
        self.front[(h >> self.front_shift) as usize] = e.0 + 1;
        e
    }

    #[inline(never)]
    fn grow_front(&mut self) {
        let bits = (32 - self.front_shift + 2).min(FRONT_BITS);
        self.front = vec![0; 1 << bits].into_boxed_slice();
        self.front_shift = 32 - bits;
        self.front_misses = 0;
    }

    #[inline(never)]
    fn intern_slow(&mut self, lv: &LevelStore, n: Node, h: u32) -> Expr {
        if self.may_be_base(&n)
            && let Some(e) = self.base_find(&n, h)
        {
            return e;
        }
        if self.nodes.plen > 0 && !self.has_local_child(&n) && let Some(idx) = self.persisted_find(h, &n) {
            return Expr(self.persist_start() + idx);
        }
        let slot = match self.local.find(h, &n, self.nodes.local()) {
            Ok(idx) => return Expr(self.base_len + idx),
            Err(slot) => slot,
        };
        let properties = self.compute_properties(lv, &n);
        let idx = self.nodes.len() as u32;
        self.nodes.push(StoredNode::pack(self.cache_spine(n)));
        self.properties.push(properties);
        debug_assert_eq!(self.nodes.local()[idx as usize].hash(), h, "a stored term's hash is its interned node's");
        self.local.insert(slot, h, idx, self.nodes.local().iter().map(StoredNode::hash));
        Expr(self.base_len + idx)
    }

    /// Whether a child of `n` is a term of the current declaration (so `n` is not persisted).
    #[inline]
    fn has_local_child(&self, n: &Node) -> bool {
        let local = |x: u32| x >= self.base_len && x < self.persist_start();
        match n.tag & 0xff {
            T_APP => local(n.a) || local(n.b),
            T_LAM | T_PI => local(n.b) || local(n.c),
            T_LET => local(n.b) || local(n.c) || local(n.d),
            T_PROJ => local(n.c),
            T_MDATA => (n.a as usize >= self.checkpoint.3 && n.a < PERSIST_BASE) || local(n.b),
            _ => false,
        }
    }

    /// The persisted node equal to `n`, whose children are all lasting, added if missing; `None` when the
    /// segment is full.
    pub(crate) fn intern_persisted(&mut self, lv: &LevelStore, n: Node) -> Option<Expr> {
        let h = hash_node(&n);
        if self.may_be_base(&n)
            && let Some(e) = self.base_find(&n, h)
        {
            return Some(e);
        }
        if let Some(z) = &self.zygote_index
            && let Some(idx) = z.find(h, &n, self.nodes.persisted())
        {
            return Some(Expr(self.persist_start() + idx));
        }
        let slot = match self.pindex.find_or_slot(h, &n, self.nodes.persisted()) {
            Ok(idx) => return Some(Expr(self.persist_start() + idx)),
            Err(slot) => slot,
        };
        if self.nodes.plen == self.nodes.persistent_capacity {
            return None;
        }
        let properties = self.compute_properties(lv, &n);
        let idx = self.nodes.plen as u32;
        self.nodes.persist(StoredNode::pack(self.cache_spine(n)));
        self.properties.persist(properties);
        self.pindex.insert(slot, h, idx, self.nodes.persisted());
        let e = Expr(self.persist_start() + idx);
        // A local copy may sit in the front cache: from now on interning finds the persisted one.
        self.front[(h >> self.front_shift) as usize] = e.0 + 1;
        Some(e)
    }
    /// The position in the persistent segment of the persisted term equal to `n` (hash `h`): the zygote's, then this
    /// process's own.
    #[inline]
    fn persisted_find(&self, h: u32, n: &Node) -> Option<u32> {
        let persisted = self.nodes.persisted();
        self.zygote_index.as_ref().and_then(|z| z.find(h, n, persisted)).or_else(|| self.pindex.find(h, n, persisted))
    }
    /// In a lane just forked from the zygote: the persisted index becomes a read-only layer under a fresh one for the
    /// terms the lane persists, so that the lane's interning writes no page of the zygote's index.
    pub(crate) fn layer_for_lane(&mut self) {
        assert!(self.zygote_index.is_none(), "a lane forked from a lane");
        let own = PersistedIndex::new(self.nodes.plen);
        self.zygote_index = Some(std::mem::replace(&mut self.pindex, own));
    }
    /// The id of the first persisted term.
    #[inline]
    fn persist_start(&self) -> u32 {
        self.base_len + LOCAL_CAP as u32
    }
    /// Intern the exact index. Wide indices share the natural literal pool.
    pub fn proj_index(&mut self, index: BigUint) -> ProjIndex {
        match u32::try_from(&index) {
            Ok(i) => ProjIndex::Small(i),
            Err(_) => ProjIndex::Big(self.bignats.intern(index)),
        }
    }

    pub fn proj_index_value(&self, index: ProjIndex) -> std::borrow::Cow<'_, BigUint> {
        match index {
            ProjIndex::Small(i) => std::borrow::Cow::Owned(i.into()),
            ProjIndex::Big(i) => std::borrow::Cow::Borrowed(&self.bignats[i as usize]),
        }
    }

    pub(crate) fn persist_proj_index(&mut self, index: ProjIndex) -> ProjIndex {
        match index {
            ProjIndex::Small(_) => index,
            ProjIndex::Big(i) => ProjIndex::Big(self.persist_bignat(i)),
        }
    }

    pub fn proj_index_hash(&self, index: ProjIndex) -> u64 {
        match index {
            ProjIndex::Small(i) => u64::from(i),
            ProjIndex::Big(i) => rustc_hash::FxBuildHasher.hash_one(&self.bignats[i as usize]),
        }
    }

    pub fn proj_index_cmp(&self, left: ProjIndex, right: ProjIndex) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (left, right) {
            (ProjIndex::Small(i), ProjIndex::Small(j)) => i.cmp(&j),
            (ProjIndex::Small(_), ProjIndex::Big(_)) => Ordering::Less,
            (ProjIndex::Big(_), ProjIndex::Small(_)) => Ordering::Greater,
            (ProjIndex::Big(i), ProjIndex::Big(j)) => self.bignats[i as usize].cmp(&self.bignats[j as usize]),
        }
    }

    pub fn proj_index_eq(&self, left: ProjIndex, right: ProjIndex) -> bool {
        left == right || match (left, right) {
            (ProjIndex::Big(i), ProjIndex::Big(j)) => self.bignats[i as usize] == self.bignats[j as usize],
            _ => false,
        }
    }

    pub(crate) fn persist_bignat(&mut self, i: u32) -> u32 {
        if i >= PERSIST_BASE || (i as usize) < self.checkpoint.1 {
            return i;
        }
        let v = self.bignats[i as usize].clone();
        self.bignats.persist(v)
    }
    pub(crate) fn persist_str(&mut self, i: u32) -> u32 {
        if i >= PERSIST_BASE || (i as usize) < self.checkpoint.2 {
            return i;
        }
        let v = self.strs[i as usize].clone();
        self.strs.persist(v)
    }
    pub(crate) fn persist_kv(&mut self, kv: KV) -> KV {
        if kv.0 >= PERSIST_BASE || (kv.0 as usize) < self.checkpoint.3 {
            return kv;
        }
        let v = self.kvs[kv.0 as usize].clone();
        KV(self.kvs.persist(v))
    }

    /// The first term id made after the checkpoint, and the numbers of big numbers and strings at it.
    pub fn checkpoint_lens(&self) -> (u32, u32, u32) {
        (self.base_len + self.checkpoint.0 as u32, self.checkpoint.1 as u32, self.checkpoint.2 as u32)
    }
    pub fn set_checkpoint(&mut self) {
        self.checkpoint = (self.nodes.len(), self.bignats.len(), self.strs.len(), self.kvs.len());
    }
    /// Forget the terms made since the checkpoint.
    pub fn rewind(&mut self) {
        let (n, b, s, k) = self.checkpoint;
        self.nodes.truncate(n);
        self.properties.truncate(n);
        // Keep the table's size unless it is far larger than what remains needs.
        let cap = ((self.nodes.len() + 1) * 4).next_power_of_two().max(1 << 12);
        let cap = if self.local.slots.len() > 4 * cap { cap } else { self.local.slots.len() };
        self.local.rebuild(cap, self.nodes.local().iter().map(StoredNode::hash));
        self.front.fill(0);
        self.inst1_gen = self.inst1_gen.wrapping_add(1);
        if self.inst1_gen == 0 {
            self.inst1.fill([0; 4]);
            self.inst1_gen = 1;
        }
        self.bignats.truncate(b);
        self.strs.truncate(s);
        self.kvs.truncate(k);
    }

    /// Back the terms this process persists from now on with an unlinked file of its own, so old proof pages can be
    /// reclaimed. A lane forked from the process that loaded the dependencies backs its own this way, so that neither
    /// writes the other's file, and shares the pages of those persisted before the fork with it.
    pub(crate) fn back_persisted_terms(&mut self, dir: &std::path::Path) -> std::io::Result<()> {
        use std::os::{fd::FromRawFd, unix::ffi::OsStrExt};
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        assert!(page > 0, "the OS page size");
        let page = page as usize;
        let properties = self.nodes.persisted_capacity_bytes().next_multiple_of(page);
        let mut name = std::ffi::CString::new(dir.join(".leap-terms-XXXXXX").as_os_str().as_bytes())?
            .into_bytes_with_nul();
        // SAFETY: mkostemp replaces the six Xs in this writable, NUL-terminated name.
        let fd = unsafe { libc::mkostemp(name.as_mut_ptr().cast(), libc::O_CLOEXEC) };
        if fd < 0 { return Err(std::io::Error::last_os_error()); }
        let file = unsafe { std::fs::File::from_raw_fd(fd) };
        std::fs::remove_file(std::ffi::OsStr::from_bytes(&name[..name.len() - 1]))?;
        file.set_len((properties + self.properties.persisted_capacity_bytes()) as u64)?;
        self.nodes.map_persisted(&file, 0, page)?;
        self.properties.map_persisted(&file, properties, page)?;
        self.persistent_page_size = Some(page);
        Ok(())
    }

    pub(crate) fn release_file_pages(&mut self) {
        if let Some(base) = std::sync::Arc::get_mut(&mut self.base_nodes) {
            base.release_pages();
        }
        let Some(page) = self.persistent_page_size else { return; };
        self.nodes.release_persisted(page);
        self.properties.release_persisted(page);
    }

    /// Return unused local term pages at a module or kernel-request boundary, keeping live and persisted terms.
    pub fn release_unused_pages(&mut self) {
        self.nodes.release_unused();
        self.properties.release_unused();
    }
}

fn index_mask(len: u32) -> u32 { u32::MAX >> len.leading_zeros().min(31) }

/// Encode hash fingerprints in the index's spare ID bits, keeping its size and probe order.
pub(crate) fn encode_index(raw: &[u32], info: &[Info]) -> Vec<u32> {
    let id_mask = index_mask(u32::try_from(info.len()).expect("dependency term count fits in an ID"));
    raw.iter().map(|&s| {
        if s == 0 { 0 }
        else { s | (info[s as usize - 1].hash & !id_mask) }
    }).collect()
}

const FRONT_BITS: u32 = 18;
const INST1_BITS: u32 = 18;
/// The bits of a new store's front and `inst1` caches.
const CACHE_MIN_BITS: u32 = 10;
/// The terms an open run of a [`PersistedIndex`] takes before it closes, and its filter, in bits of the hash.
const OPEN_RUN: usize = 1 << 18;
const OPEN_BITS: u32 = 22;
/// The filter in front of all of an index's runs, in bits of the hash.
const INDEX_BITS: u32 = 26;

/// An index of the persisted terms from position `from` of the persistent segment, as runs over consecutive ranges of
/// positions, the last open. Only the open run is written: it closes once it holds [`OPEN_RUN`] terms, and the closed
/// runs of about one size merge into a run built in fresh memory, so that no page of a closed run is written again. A
/// process forked from this one (a lane, from the zygote) then keeps sharing those pages while this one grows the
/// index, instead of keeping the old copy of every page an insert writes.
struct PersistedIndex {
    /// A one-bit filter of every term's hash, which most lookups of terms not in the index stop at before trying each
    /// run's: its bits are only ever set, a few pages a lane copies. Empty until the first term: a store that persists
    /// none, such as a placeholder swapped in while another is read, zeroes no filter.
    bits: Box<[u64]>,
    closed: Vec<Run>,
    open: Run,
}

impl PersistedIndex {
    fn new(from: usize) -> PersistedIndex {
        PersistedIndex { bits: Box::default(), closed: Vec::new(), open: Run::new(from, OPEN_BITS) }
    }
    /// The position in the persistent segment of a term of this index equal to `n` (hash `h`).
    #[inline]
    fn find(&self, h: u32, n: &Node, persisted: &[StoredNode]) -> Option<u32> {
        if !self.may_hold(h) { return None; }
        self.closed.iter().find_map(|run| run.find(h, n, persisted)).or_else(|| self.open.find(h, n, persisted))
    }
    #[inline]
    fn may_hold(&self, h: u32) -> bool {
        let b = (h >> (32 - INDEX_BITS)) as usize;
        self.bits.get(b >> 6).is_some_and(|w| w & (1 << (b & 63)) != 0)
    }
    /// The position of a term of the closed runs equal to `n`, else the open run's, else the slot where the open run
    /// takes it.
    #[inline]
    fn find_or_slot(&self, h: u32, n: &Node, persisted: &[StoredNode]) -> Result<u32, usize> {
        if self.may_hold(h) && let Some(i) = self.closed.iter().find_map(|run| run.find(h, n, persisted)) { return Ok(i); }
        let from = self.open.from;
        self.open.table.find(h, n, &persisted[from..]).map(|i| i + from as u32)
    }
    /// Take the term just persisted at `idx` (hash `h`) into the open run at `slot`, closing the run once it is full.
    fn insert(&mut self, slot: usize, h: u32, idx: u32, persisted: &[StoredNode]) {
        let from = self.open.from;
        let hashes = persisted[from..].iter().map(|node| hash_node(&node.unpack().canonical()));
        self.open.table.insert(slot, h, idx - from as u32, hashes);
        self.open.note(h);
        let b = (h >> (32 - INDEX_BITS)) as usize;
        if self.bits.is_empty() { self.bits = vec![0; (1 << INDEX_BITS) / 64].into_boxed_slice(); }
        self.bits[b >> 6] |= 1 << (b & 63);
        if self.open.table.len < OPEN_RUN { return; }
        let next = Run::new(persisted.len(), OPEN_BITS);
        self.closed.push(std::mem::replace(&mut self.open, next));
        // As a binary counter: two runs of one size become one of twice it, so a run holds a power of two of
        // `OPEN_RUN` terms and there are at most as many runs as the bits of the count.
        while let [.., a, b] = self.closed.as_slice() && a.table.len <= b.table.len {
            let merged = Run::build(a.from, b.from + b.table.len, persisted);
            self.closed.truncate(self.closed.len() - 2);
            self.closed.push(merged);
        }
    }
}

/// The terms at positions from `from` of the persistent segment that a run of a [`PersistedIndex`] holds: hash slots
/// (positions relative to `from`) and a one-bit filter of their hashes, which most lookups of other terms stop at, empty
/// until the run's first term.
struct Run {
    from: usize,
    table: LocalTable,
    bits: Box<[u64]>,
    shift: u32,
}

impl Run {
    fn new(from: usize, bits: u32) -> Run {
        Run { from, table: LocalTable::new(), bits: Box::default(), shift: 32 - bits }
    }
    /// The closed run of the terms at positions `from..to`, its table two-thirds full and its filter of eight bits per
    /// term.
    fn build(from: usize, to: usize, persisted: &[StoredNode]) -> Run {
        let n = to - from;
        let bits = (n * 8).next_power_of_two().trailing_zeros().clamp(12, 30);
        let mut run = Run::new(from, bits);
        let hashes: Vec<u32> = persisted[from..to].iter().map(|node| hash_node(&node.unpack().canonical())).collect();
        run.table.rebuild((n + n / 2).max(1 << 12), hashes.iter().copied());
        for &h in &hashes { run.note(h); }
        run
    }
    #[inline]
    fn may_hold(&self, h: u32) -> bool {
        let b = (h >> self.shift) as usize;
        self.bits.get(b >> 6).is_some_and(|w| w & (1 << (b & 63)) != 0)
    }
    fn note(&mut self, h: u32) {
        let b = (h >> self.shift) as usize;
        if self.bits.is_empty() { self.bits = vec![0; (1usize << (32 - self.shift)) / 64].into_boxed_slice(); }
        self.bits[b >> 6] |= 1 << (b & 63);
    }
    /// The position in the persistent segment of a term of this run equal to `n` (hash `h`).
    #[inline]
    fn find(&self, h: u32, n: &Node, persisted: &[StoredNode]) -> Option<u32> {
        if !self.may_hold(h) { return None; }
        self.table.find(h, n, &persisted[self.from..]).ok().map(|i| i + self.from as u32)
    }
}
const FRONT_SIZE: usize = 1 << FRONT_BITS;
/// The end of the expression id space.
const EXPR_ID_END: u32 = u32::MAX;

/// Build the open-addressing table from term hashes in ID order.
pub fn build_table(len: usize, hashes: impl Iterator<Item = u32>) -> Vec<u32> {
    let mut t = vec![0u32; table_cap(len)];
    for (id, hash) in hashes.enumerate() {
        table_insert(&mut t, id as u32, hash);
    }
    t
}

/// The size of the table of `len` nodes.
pub fn table_cap(len: usize) -> usize {
    // Large immutable dependency indexes use their fingerprints to reject collisions before touching
    // nodes. Keep them below three-quarter occupancy without reserving another large array early.
    let slots = if len >= 1 << 24 { len.div_ceil(3) * 4 } else { len * 2 };
    slots.next_power_of_two().max(16)
}

/// Add node `id`, whose hash is `hash`, to a table built by inserting ids in order.
pub fn table_insert(t: &mut [u32], id: u32, hash: u32) {
    let mask = t.len() - 1;
    let mut i = hash as usize & mask;
    while t[i] != 0 {
        i = (i + 1) & mask;
    }
    t[i] = id + 1;
}

/// Undo `table_insert` of the last id inserted: the table is then the one built without it.
pub fn table_remove_last(t: &mut [u32], id: u32, hash: u32) {
    let mask = t.len() - 1;
    let mut i = hash as usize & mask;
    while t[i] != id + 1 {
        i = (i + 1) & mask;
    }
    t[i] = 0;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literal_pool_indexes_values_without_cloning_and_preserves_persisted_shadows() {
        struct Value(u32, std::rc::Rc<std::cell::Cell<usize>>);
        impl Clone for Value {
            fn clone(&self) -> Self { self.1.set(self.1.get() + 1); Self(self.0, self.1.clone()) }
        }
        impl PartialEq for Value { fn eq(&self, other: &Self) -> bool { self.0 == other.0 } }
        impl Eq for Value {}
        impl std::hash::Hash for Value {
            fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_u32(0); }
        }
        let clones = std::rc::Rc::new(std::cell::Cell::new(0));
        let value = |n| Value(n, clones.clone());
        let mut initial: Vec<_> = (0..512).map(value).collect();
        initial.push(value(12));
        let mut pool = Pool::new(initial);
        assert_eq!(pool.intern(value(12)), 512);
        assert_eq!(pool.persist(value(12)), PERSIST_BASE);
        assert_eq!(pool.intern(value(1000)), 513);
        pool.truncate(512);
        assert_eq!(pool.intern(value(12)), PERSIST_BASE);
        assert_eq!(pool.intern(value(1000)), 512);
        assert_eq!(pool.persist(value(1000)), PERSIST_BASE + 1);
        pool.truncate(512);
        assert_eq!(pool.intern(value(1000)), PERSIST_BASE + 1);
        assert_eq!(pool.persist(value(12)), PERSIST_BASE);
        assert_eq!(pool[PERSIST_BASE as usize].0, 12);
        assert_eq!(pool[(PERSIST_BASE + 1) as usize].0, 1000);
        for n in 2000..2500 { assert_eq!(pool.intern(value(n)), 512 + n - 2000); }
        pool.truncate(512);
        assert_eq!(pool.intern(value(2300)), 512);
        assert_eq!(pool.persist(value(2300)), PERSIST_BASE + 2);
        pool.truncate(512);
        assert_eq!(pool.intern(value(2300)), PERSIST_BASE + 2);
        let mut cold = Pool::new((0..10).map(value).collect());
        cold.truncate(3);
        assert_eq!(cold.intern(value(8)), 3);
        assert_eq!(clones.get(), 0);
    }

    #[test]
    fn dependency_fingerprints_preserve_collisions_empty_slots_and_missing_nodes() {
        let nodes: Vec<_> = (0..3072).map(|n| Node::of(E::Nat(n))).collect();
        let infos: Vec<_> = (0..nodes.len()).map(|i| Info {
            hash: [0, u32::MAX, 0x4000_0000, 0x8000_0000][i % 4], data: 0,
        }).collect();
        let nodes = Vec::leak(nodes);
        let infos = Vec::leak(infos);
        for capacity in [table_cap(nodes.len()), 4096] {
            let mut raw = vec![0; capacity];
            for (i, info) in infos.iter().enumerate() { table_insert(&mut raw, i as u32, info.hash); }
            let encoded = encode_index(&raw, infos);
            assert_eq!(raw.len(), encoded.len());
            for (&s, &e) in raw.iter().zip(&encoded) { assert_eq!(s == 0, e == 0); }
            let ex = Exprs::new(Base { nodes: BaseNodes::from_static(nodes), info: infos, properties: Vec::leak(vec![0; infos.len()]), table: Vec::leak(encoded) }, Vec::new(), Vec::new(), Vec::new());
            for (i, n) in nodes.iter().enumerate() {
                assert_eq!(ex.base_find(n, infos[i].hash), Some(Expr(i as u32)));
                assert_eq!(ex.base_find(&Node::of(E::Nat(i as u64 + nodes.len() as u64)), infos[i].hash), None);
            }
        }
        for len in [1, 2, 255, 256, 1 << 26, 1 << 28, u32::MAX] {
            let mask = index_mask(len);
            for s in [1, len] {
                for h in [0u32, u32::MAX, 0x1234_5678] {
                    let encoded = s | (h & !mask);
                    assert_eq!(encoded & mask, s);
                }
            }
        }
    }

    #[test]
    fn application_spines_share_node_storage_and_preserve_canonical_snapshot_bytes() {
        let lv = LevelStore::new();
        let nodes = Box::leak(vec![Node::of(E::Nat(7)), Node::of(E::App(Expr(0), Expr(0)))].into_boxed_slice());
        let infos = Box::leak(vec![Info::default(); nodes.len()].into_boxed_slice());
        let mut ex = Exprs::new(Base { nodes: BaseNodes::from_static(nodes), info: infos, properties: &[0, 0], table: &[] }, Vec::new(), Vec::new(), Vec::new());
        assert_eq!(ex.app_head(Expr(1)), (Expr(0), 1));
        let kept = ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0))));
        assert_eq!(ex.app_head(kept), (Expr(0), 2));
        ex.set_checkpoint();
        let mut expected = nodes.to_vec();
        expected.push(Node::of(ex.get(kept)));
        let mut e = kept;
        for k in 3..8192 {
            let n = Node::of(E::App(e, Expr(0)));
            expected.push(n);
            e = ex.intern(&lv, n);
            assert_eq!(ex.app_head(e), (Expr(0), k));
            assert_eq!(ex.get(e), n.view());
        }
        let mut bytes = Vec::new();
        ex.write_nodes(&mut bytes).unwrap();
        assert_eq!(bytes, bytemuck::cast_slice::<Node, u8>(&expected));
        for (i, n) in expected.iter().enumerate().skip(nodes.len()) {
            assert_eq!(ex.intern(&lv, *n), Expr(i as u32));
        }
        ex.rewind();
        ex.release_unused_pages();
        assert_eq!(ex.app_head(kept), (Expr(0), 2));
        assert_eq!(ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0)))), kept);
        let persisted = ex.intern_persisted(&lv, Node::of(E::App(Expr(1), Expr(0)))).unwrap();
        assert_eq!(ex.app_head(persisted), (Expr(0), 2));
        assert_eq!(ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0)))), persisted);
        let next = ex.intern_persisted(&lv, Node::of(E::App(persisted, Expr(0)))).unwrap();
        ex.rewind();
        assert_eq!(ex.app_head(next), (Expr(0), 3));
        assert_eq!(ex.intern_persisted(&lv, Node::of(E::App(persisted, Expr(0)))), Some(next));
    }

    #[test]
    fn file_backed_persisted_pages_keep_term_ids_and_properties_after_release() {
        let mut st = crate::env::Store::empty();
        st.ex.back_persisted_terms(&std::env::temp_dir()).unwrap();
        let nodes: Vec<_> = (0..4096).map(|i| {
            st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()
        }).collect();
        st.ex.release_file_pages();
        for (i, e) in nodes.into_iter().enumerate() {
            let i = i as u32;
            assert_eq!(st.ex.get(e), E::BVar(i));
            assert_eq!(st.ex.lbr(e), i + 1);
            assert_eq!(st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))), Some(e));
        }
        let node = Node::of(E::BVar(4096));
        let e = st.ex.intern_persisted(&st.lv, node).unwrap();
        st.ex.release_file_pages();
        assert_eq!(st.ex.lbr(e), 4097);
    }

    /// Backing the persisted terms with a file, and again with another, as a forked lane does, keeps every entry.
    #[test]
    fn backing_persisted_terms_again_keeps_every_entry() {
        let mut st = crate::env::Store::empty();
        let before: Vec<_> = (0..3000).map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        st.ex.back_persisted_terms(&std::env::temp_dir()).unwrap();
        let earlier = st.ex.nodes.ptr;
        let backed: Vec<_> = (3000..6000).map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        st.ex.back_persisted_terms(&std::env::temp_dir()).unwrap();
        assert_eq!(st.ex.nodes.ptr, earlier, "the slab keeps its addresses");
        st.ex.release_file_pages();
        for (i, e) in before.into_iter().chain(backed).enumerate() {
            assert_eq!(st.ex.get(e), E::BVar(i as u32));
            assert_eq!(st.ex.lbr(e), i as u32 + 1);
        }
        let after = st.ex.intern_persisted(&st.lv, Node::of(E::BVar(6000))).unwrap();
        st.ex.release_file_pages();
        assert_eq!(st.ex.get(after), E::BVar(6000));
    }

    #[test]
    fn the_persisted_index_finds_every_term_across_closed_and_merged_runs() {
        let mut st = crate::env::Store::empty();
        let n = 5 * OPEN_RUN as u32 + 17;
        let first: Vec<_> = (0..n).map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        // Five closed runs became one of four and one of one; the sixth is open.
        let sizes: Vec<usize> = st.ex.pindex.closed.iter().map(|run| run.table.len).collect();
        assert_eq!(sizes, [4 * OPEN_RUN, OPEN_RUN]);
        assert_eq!(st.ex.pindex.open.table.len, 17);
        for (i, &e) in first.iter().enumerate() {
            assert_eq!(st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i as u32))), Some(e));
        }
        // A lane's terms go to an index of its own over the zygote's, which it only reads.
        st.ex.layer_for_lane();
        let own: Vec<_> = (n..n + 2 * OPEN_RUN as u32).map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        assert_eq!(st.ex.zygote_index.as_ref().unwrap().closed.len(), 2);
        for (i, &e) in first.iter().chain(&own).enumerate() {
            assert_eq!(st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i as u32))), Some(e));
        }
        assert_eq!(st.ex.nodes.plen, (n + 2 * OPEN_RUN as u32) as usize);
    }

    #[test]
    fn file_backing_covers_the_last_persistent_expression_id() {
        let mut st = crate::env::Store::empty();
        st.ex.back_persisted_terms(&std::env::temp_dir()).unwrap();
        let i = LOCAL_CAP + st.ex.nodes.persistent_capacity - 1;
        assert_eq!(st.ex.persist_start() as usize + i - LOCAL_CAP, (EXPR_ID_END - 1) as usize);
        // Only these pages are touched. The slab still has an empty logical persistent prefix.
        unsafe {
            let node = st.ex.nodes.ptr.add(i);
            let property = st.ex.properties.ptr.add(i);
            node.write(StoredNode::pack(Node::of(E::BVar(7))));
            property.write(8);
            assert_eq!(node.read().unpack().view(), E::BVar(7));
            assert_eq!(property.read(), 8);
        }
    }

    #[test]
    fn persisted_applications_keep_large_bound_variable_ranges_across_index_growth() {
        let mut st = crate::env::Store::empty();
        let variable = st.bvar(1024);
        let proof = st.app(variable, variable);
        let persisted = st.persist(proof).unwrap();
        for literal in 0..8192 {
            let term = st.nat_lit(literal);
            st.persist(term).unwrap();
        }
        st.ex.rewind();
        st.ex.release_unused_pages();
        assert_eq!(st.ex.lbr(persisted), 1025);
        let variable = st.bvar(1024);
        assert_eq!(st.app(variable, variable), persisted);
        assert_eq!(st.ex.app_head(persisted), (variable, 1));
    }

    #[test]
    fn stored_terms_preserve_tag_flags_and_all_payload_bits() {
        assert_eq!(std::mem::size_of::<StoredNode>(), 18);
        let n = Node::of(E::Let(Name(u32::MAX), Expr(17), Expr(91), Expr(u32::MAX), true));
        assert_eq!(StoredNode::pack(n).unpack(), n);
        let n = Node::of(E::Lam(Name(4), BI::Inst, Expr(3), Expr(u32::MAX)));
        assert_eq!(StoredNode::pack(n).unpack(), n);
        let n = Node { tag: T_APP, a: 5, b: 7, c: u32::MAX, d: u32::MAX };
        assert_eq!(StoredNode::pack(n).unpack(), n);
    }

    #[test]
    fn local_table_resolves_fingerprint_collisions_through_growth_and_rebuild() {
        let mut table = LocalTable::new();
        let mut nodes = Vec::new();
        let mut infos = Vec::new();
        for i in 0..32768 {
            let n = Node::of(E::Nat(i));
            // The first chain collides even in the full hash, including the zero fingerprint.
            let h = if i < 64 { 0 } else { hash_node(&n) };
            let slot = table.find(h, &n, &nodes).unwrap_err();
            nodes.push(StoredNode::pack(n));
            infos.push(Info { hash: h, data: 0 });
            table.insert(slot, h, i as u32, infos.iter().map(|info| info.hash));
        }
        for _ in 0..2 {
            for (i, (n, info)) in nodes.iter().zip(&infos).enumerate() {
                assert_eq!(table.find(info.hash, &n.unpack(), &nodes), Ok(i as u32));
            }
            assert!(table.find(0, &Node::of(E::Nat(u64::MAX)), &nodes).is_err());
            // Through half again a power of two and back.
            table.rebuild(LocalTable::step(table.slots.len()), infos.iter().map(|info| info.hash));
        }
    }

    #[test]
    fn published_expressions_exclude_local_and_later_ids() {
        let mut store = crate::env::Store::empty();
        let scratch = store.bvar(12);
        let before = store.persist(scratch).unwrap();
        let expected = store.ex.node(before);
        let view = store.ex.publish();
        let later = store.bvar(29);
        let later = store.persist(later).unwrap();
        drop(store);
        std::thread::spawn(move || {
            let (node, info) = view.at(before).unwrap();
            assert_eq!(node, expected);
            assert_eq!(info.lbr(), 13);
            assert!(view.at(scratch).is_none());
            assert!(view.at(later).is_none());
        }).join().unwrap();
    }

    #[test]
    fn wide_projection_index_survives_persistence_and_substitution() {
        let mut st = crate::env::Store::empty();
        let structure = st.names.of("P");
        let body = st.bvar(0);
        let wide = BigUint::from(1u32) << 80usize;
        let index = st.ex.proj_index(wide.clone());
        let e = st.mk(E::Proj(structure, index, body));
        assert_ne!(e, st.proj(structure, 0, body));
        assert_ne!(e, st.proj(structure, u32::MAX, body));

        let persisted = st.persist(e).unwrap();
        st.ex.rewind();
        let operand = st.nat_lit(7);
        let substituted = st.instantiate1(persisted, operand);
        let E::Proj(s, index, argument) = st.get(substituted) else { panic!("expected projection") };
        assert_eq!(s, structure);
        assert_eq!(argument, operand);
        assert_eq!(*st.ex.proj_index_value(index), wide);
        assert_eq!(index, st.ex.proj_index(wide));
    }

    #[test]
    fn persisted_slab_prefix_is_stable_across_append_and_release() {
        let mut slab = Slab::<u64>::new(2);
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
        let mut slab = Slab::<u64>::new(1);
        let count = (4 << 20) / 8;
        let kept = (2 << 20) / 8 + 3;
        for i in 0..count { slab.push(i as u64 + 1); }
        slab.persist(0x123456789);
        slab.truncate(kept);
        slab.release_unused();
        for i in 0..kept { assert_eq!(*slab.at(i), i as u64 + 1); }
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
        let discarded = (kept * 8).div_ceil(page) * page / 8;
        // The discarded page remains mapped and is demand-zero memory.
        assert_eq!(unsafe { *slab.ptr.add(discarded) }, 0);
        for i in kept..count { slab.push(i as u64 + 2); }
        slab.release_unused();
        for i in kept..count { assert_eq!(*slab.at(i), i as u64 + 2); }
        slab.truncate(0);
        slab.release_unused();
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
    }
}
