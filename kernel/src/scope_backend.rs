//! Owned scope storage: hash-consed 16-byte packed nodes with inline metadata
//! and cold side arenas for 3-child nodes, multi-level universe lists, wide
//! bound/mask words, literals, and saturated free-variable bounds.
//! Interning hits are validated against the decoded nodes.
use crate::{
    arena::Arena,
    expr_ast::{Node, UniverseArgs},
    scope_store::{Shape, Store, StoreView},
    verified_cache::Cache,
    verified_interner::Interner,
    verified_metadata::max_free,
    verified_scope,
};
use num_bigint::BigUint;
use smallvec::SmallVec;
use std::sync::Arc;

/// The loose bound variables of every index from 64 on, as a bit set.
pub(crate) const ALL_VARIABLES: u64 = u64::MAX;

/// High-bit tag used in `PackedNode::b` (inline single-level `Const`) and
/// `PackedNode::u` (escaped `wide_masks` index).
pub(crate) const WIDE_BIT: u32 = 1 << 31;

/// Sentinel value of `PackedNode::u` for `rng < u16::MAX` when `mask == ALL_VARIABLES`.
pub(crate) const U_ALL: u32 = u32::MAX;

/// Bit 0 of `PackedNode::flags`: whether any sort or constant in the subtree is polymorphic.
pub(crate) const FLAG_POLY: u8 = 1 << 0;

/// Bit shift of the 7-bit saturated `free` bound in `PackedNode::flags` (bits 1..8).
pub(crate) const FREE_SHIFT: u8 = 1;

/// Saturated inline `free` value (`127`). Values `>= 127` are stored in `Storage::free_bounds`.
pub(crate) const FREE_SAT: u8 = 127;

/// The index the next stored node gets, if the store has room. `u32::MAX` is
/// never a node index: the engine's tables key on pairs packed with
/// `u32::MAX` as the identity substitution, and the all-ones key marks their
/// empty slots.
#[inline(always)]
fn next_index(len: usize) -> Option<u32> {
    u32::try_from(len).ok().filter(|&index| index != u32::MAX)
}

/// Which environment projection the evaluation key requires.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum KeySupport {
    #[default]
    Closed,
    Masked,
    Sparse,
}

impl KeySupport {
    #[inline(always)]
    pub(crate) fn classify(bound: u16, mask: u64) -> Self {
        if bound == 0 {
            Self::Closed
        } else if mask == ALL_VARIABLES {
            Self::Sparse
        } else {
            Self::Masked
        }
    }
}

/// What is known about a node without walking it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Meta {
    /// Exact support mask, or the full loose bound when `short_bound` is saturated.
    support_or_bound: u64,
    short_bound: u16,
    key_support: KeySupport,
    /// One more than the greatest local (0 when there is none).
    pub free: u32,
    /// Whether a sort or constant in it mentions a universe parameter.
    pub polymorphic: bool,
}

impl Meta {
    #[inline]
    pub(crate) fn new(loose: u64, mask: u64, free: u32, polymorphic: bool) -> Self {
        let (support_or_bound, short_bound) = if loose < u64::from(u16::MAX) {
            (mask, loose as u16)
        } else {
            // A variable this far out makes the 64-bit support mask inexact.
            assert_eq!(mask, ALL_VARIABLES);
            (loose, u16::MAX)
        };
        Self {
            support_or_bound,
            short_bound,
            key_support: KeySupport::classify(short_bound, mask),
            free,
            polymorphic,
        }
    }

    /// Metadata for an application or a binder. When both bounds fit in
    /// the short fields, their maximum and predecessor still fit there.
    #[inline]
    pub(crate) fn combine(self, body: Self, binder: bool, free: u32) -> Self {
        let polymorphic = self.polymorphic | body.polymorphic;
        if self.short_bound != u16::MAX && body.short_bound != u16::MAX {
            let right_mask = if binder {
                under(body.support_or_bound)
            } else {
                body.support_or_bound
            };
            let right_bound = body.short_bound.saturating_sub(u16::from(binder));
            let short_bound = self.short_bound.max(right_bound);
            let mask = self.support_or_bound | right_mask;
            return Self {
                short_bound,
                key_support: KeySupport::classify(short_bound, mask),
                support_or_bound: mask,
                free,
                polymorphic,
            };
        }
        let loose = if binder {
            verified_scope::binder_bound(self.loose(), body.loose())
        } else {
            verified_scope::scope_join(self.loose(), body.loose())
        };
        // At least one child has a wide bound, so its mask remains saturated
        // even if lowering the bound puts the parent in the short range.
        Self::new(loose, ALL_VARIABLES, free, polymorphic)
    }

    /// The second field is the exact projection mask when the tag is Masked.
    #[inline]
    pub(crate) fn key_support(self) -> (KeySupport, u64) {
        (self.key_support, self.support_or_bound)
    }

    /// The loose bound saturated at 65535. Comparisons with smaller bounds
    /// can use this field without decoding the support word.
    #[inline]
    pub(crate) fn short_bound(self) -> u16 {
        self.short_bound
    }

    /// One more than the greatest loose variable, or zero when closed.
    #[inline]
    pub(crate) fn loose(self) -> u64 {
        if self.short_bound == u16::MAX { self.support_or_bound } else { u64::from(self.short_bound) }
    }

    #[inline]
    pub(crate) fn mask(self) -> u64 {
        if self.short_bound == u16::MAX { ALL_VARIABLES } else { self.support_or_bound }
    }
}

/// Discriminant of a [`PackedNode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum PackedKind {
    Bound = 0,
    Free = 1,
    Sort = 2,
    Const = 3,
    App = 4,
    Lam = 5,
    Pi = 6,
    Let = 7,
    Proj = 8,
    Nat = 9,
    Str = 10,
}

impl PackedKind {
    #[inline(always)]
    pub(crate) fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Bound),
            1 => Some(Self::Free),
            2 => Some(Self::Sort),
            3 => Some(Self::Const),
            4 => Some(Self::App),
            5 => Some(Self::Lam),
            6 => Some(Self::Pi),
            7 => Some(Self::Let),
            8 => Some(Self::Proj),
            9 => Some(Self::Nat),
            10 => Some(Self::Str),
            _ => None,
        }
    }
}

/// Decoded universe-argument encoding of `PackedNode::b` for `PackedKind::Const`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ConstLevelsTag {
    Empty,
    Single(u32),
    /// Start offset into `Storage::level_args` where `level_args[off]` is the length
    /// and `level_args[off + 1 .. off + 1 + len]` are the levels.
    Pooled(usize),
}

/// Decoded `(u, rng)` metadata regime of a [`PackedNode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MaskTag {
    /// `rng < u16::MAX`, exact 31-bit mask `u as u64`, `loose = rng as u64`.
    Inline(u32),
    /// `rng < u16::MAX`, `mask = ALL_VARIABLES`, `loose = rng as u64`.
    AllShort,
    /// `rng < u16::MAX`, `mask = wide_masks[idx]`, `loose = rng as u64`.
    WideMask(usize),
    /// `rng == u16::MAX`, `mask = ALL_VARIABLES`, `loose = wide_masks[idx]`.
    WideBound(usize),
}

/// 16-byte packed expression node + inline metadata.
///
/// Payload layout by `kind`:
/// - `Bound(i)` / `Free(i)` / `Sort(l)`: `a = i/l`, `b = 0`
/// - `Const(n, us)`: `a = n`, `b` decoded via [`Self::decode_const_levels`]
/// - `App(f, x)` / `Lam(d, b)` / `Pi(d, b)`: `a = f/d`, `b = x/b`
/// - `Let(t, v, b)`: `a = t`, `b = extra_idx` where `extra[b] = [v, b]`
/// - `Proj(n, i, s)`: `a = s`, `b = extra_idx` where `extra[b] = [n, i]`
/// - `Nat(idx)` / `Str(idx)`: `a = idx` into `nats`/`strs`, `b = 0`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PackedNode {
    pub(crate) a: u32,
    pub(crate) b: u32,
    pub(crate) u: u32,
    pub(crate) kind: PackedKind,
    pub(crate) flags: u8,
    pub(crate) rng: u16,
}

impl PackedNode {
    #[inline(always)]
    pub(crate) fn pack_flags(polymorphic: bool, free: u32) -> u8 {
        let f = if free >= u32::from(FREE_SAT) {
            FREE_SAT
        } else {
            free as u8
        };
        (f << FREE_SHIFT) | u8::from(polymorphic)
    }

    #[inline(always)]
    pub(crate) fn polymorphic(self) -> bool {
        (self.flags & FLAG_POLY) != 0
    }

    #[inline(always)]
    pub(crate) fn inline_free(self) -> u8 {
        self.flags >> FREE_SHIFT
    }

    #[inline(always)]
    pub(crate) fn has_free(self) -> bool {
        (self.flags >> FREE_SHIFT) != 0
    }

    #[inline(always)]
    pub(crate) fn decode_const_levels(self) -> ConstLevelsTag {
        if self.b == 0 {
            ConstLevelsTag::Empty
        } else if (self.b & WIDE_BIT) != 0 {
            ConstLevelsTag::Single(self.b & !WIDE_BIT)
        } else {
            ConstLevelsTag::Pooled((self.b - 1) as usize)
        }
    }

    #[inline(always)]
    pub(crate) fn decode_meta_tag(self) -> MaskTag {
        if self.rng == u16::MAX {
            MaskTag::WideBound((self.u & !WIDE_BIT) as usize)
        } else if self.u == U_ALL {
            MaskTag::AllShort
        } else if (self.u & WIDE_BIT) == 0 {
            MaskTag::Inline(self.u)
        } else {
            MaskTag::WideMask((self.u & !WIDE_BIT) as usize)
        }
    }

    #[inline(always)]
    pub(crate) fn to_raw_words(self) -> [u32; 4] {
        let meta_word = (self.kind as u32) | ((self.flags as u32) << 8) | ((self.rng as u32) << 16);
        [self.a, self.b, self.u, meta_word]
    }
}

/// Allocation-free copy projection of a stored expression node.
/// Avoids cloning `UniverseArgs`, `BigUint`, or `String` on hot traversal paths
/// while staying independent of how nodes are packed in `Storage`.
///
/// Projection invariant: for every valid handle `e`,
/// `view_node(e) == NodeView::from_node(&unpack(e))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NodeView {
    Bound(u32),
    Free(u32),
    Sort(u32),
    /// Constant name and whether its universe argument list is empty.
    Const(u32, bool),
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
    Let(u32, u32, u32),
    Proj(u32, u32, u32),
    Nat,
    Str,
}

/// Fast read-only slice view over `Storage` for hot traversals.
/// Reads directly from a contiguous frozen base or unfrozen tail slice when in bounds
/// and falls back to `Storage` otherwise.
#[derive(Clone, Copy)]
pub(crate) struct StorageView<'a> {
    storage: &'a Storage,
    packed: &'a [PackedNode],
    extra: &'a [[u32; 2]],
}

impl<'a> StorageView<'a> {
    #[inline(always)]
    fn extra_at(self, idx: u32) -> [u32; 2] {
        let i = idx as usize;
        if i < self.extra.len() {
            self.extra[i]
        } else {
            self.storage.extra_at_slow(idx)
        }
    }

    #[inline(always)]
    fn decode_view(self, p: &PackedNode) -> NodeView {
        match p.kind {
            PackedKind::Bound => NodeView::Bound(p.a),
            PackedKind::Free => NodeView::Free(p.a),
            PackedKind::Sort => NodeView::Sort(p.a),
            PackedKind::Const => NodeView::Const(p.a, p.b == 0),
            PackedKind::App => NodeView::App(p.a, p.b),
            PackedKind::Lam => NodeView::Lam(p.a, p.b),
            PackedKind::Pi => NodeView::Pi(p.a, p.b),
            PackedKind::Let => {
                let [v, b] = self.extra_at(p.b);
                NodeView::Let(p.a, v, b)
            }
            PackedKind::Proj => {
                let [n, i] = self.extra_at(p.b);
                NodeView::Proj(n, i, p.a)
            }
            PackedKind::Nat => NodeView::Nat,
            PackedKind::Str => NodeView::Str,
        }
    }

    #[inline(always)]
    fn packed_ref(self, e: u32) -> &'a PackedNode {
        let idx = e as usize;
        if idx < self.packed.len() {
            &self.packed[idx]
        } else {
            self.storage.packed_ref_slow(e)
        }
    }

    #[inline(always)]
    pub(crate) fn view_node(self, e: u32) -> NodeView {
        self.decode_view(self.packed_ref(e))
    }

    #[inline(always)]
    pub(crate) fn polymorphic_at(self, e: u32) -> bool {
        self.packed_ref(e).polymorphic()
    }

    #[inline(always)]
    pub(crate) fn with_const_universe_args<R>(self, e: u32, f: impl FnOnce(&[u32]) -> R) -> R {
        self.storage.with_const_universe_args_from_packed(*self.packed_ref(e), f)
    }
}

/// Checkpoint recording lengths of `packed` and all 6 side arenas for atomic rewind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct StorageCheckpoint {
    pub(crate) packed: usize,
    pub(crate) extra: usize,
    pub(crate) level_args: usize,
    pub(crate) wide_masks: usize,
    pub(crate) nats: usize,
    pub(crate) strs: usize,
    pub(crate) free_bounds: usize,
}

pub(crate) struct Storage {
    pub packed: Arena<PackedNode>,
    pub extra: Arena<[u32; 2]>,
    pub level_args: Arena<u32>,
    pub wide_masks: Arena<u64>,
    pub nats: Arena<Arc<BigUint>>,
    pub strs: Arena<Arc<String>>,
    /// Exact `[node_id, free]` bounds for the rare nodes where `free >= FREE_SAT` (`127`),
    /// kept sorted by strictly increasing `node_id`.
    pub free_bounds: Arena<[u32; 2]>,
    /// Lazy flat direct-index store for saturated unfrozen nodes (`free_tail_base..len`),
    /// allocating zero bytes unless a node with `free >= FREE_SAT` is constructed.
    pub(crate) free_tail: Vec<u32>,
    pub(crate) free_tail_base: usize,
    pub hints: TermHints,
    pub free_names: Cache,
    pub subst_cache: Cache,
    pub abstract_cache: Cache,
    pub block_cache: Cache,
    pub values: Vec<u32>,
    pub base_len: usize,
}

/// Mutable hints store a 32-bit fingerprint and the newest node ID. Only
/// collisions need a link to an older candidate. The image's hints are its
/// index, read in place and shared by every fork.
#[derive(Default)]
pub(crate) struct TermHints {
    pub(crate) packed: Option<Arc<crate::hint_index::HintIndex>>,
    pub(crate) heads: Interner<u32>,
    pub(crate) previous: Interner<u32>,
}

impl TermHints {
    pub(crate) fn from_packed(packed: crate::hint_index::HintIndex) -> Self {
        Self { packed: Some(Arc::new(packed)), ..Self::default() }
    }

    fn insert(&mut self, tag: u32, id: u32) {
        if let Some(&older) = self.heads.get(&tag) {
            self.previous.insert(id, older);
        }
        self.heads.insert(tag, id);
    }

    /// Rewind visits removed nodes newest first, including unhinted imports.
    /// A removed key must disappear from the visible hint map.
    fn pop(&mut self, tag: u32, id: u32) -> bool {
        if self.heads.get(&tag) != Some(&id) {
            return true;
        }
        if let Some(&older) = self.previous.get(&id) {
            self.heads.insert(tag, older);
            self.previous.remove_exact(&id)
        } else {
            self.heads.remove_exact(&tag)
        }
    }

    fn fork(&self) -> Self {
        Self {
            packed: self.packed.clone(),
            heads: self.heads.fork(),
            previous: self.previous.fork(),
        }
    }

    fn fork_leased(&mut self) -> (Self, HintsLease) {
        let (heads, heads_lease) = self.heads.fork_leased();
        let (previous, previous_lease) = self.previous.fork_leased();
        (Self { packed: self.packed.clone(), heads, previous }, HintsLease { heads: heads_lease, previous: previous_lease })
    }

    fn retire(&mut self, lease: HintsLease) {
        self.heads.retire(lease.heads);
        self.previous.retire(lease.previous);
    }
}

/// The leases of a fork of the two hint interners.
#[must_use]
struct HintsLease {
    heads: crate::verified_interner::InternerLease,
    previous: crate::verified_interner::InternerLease,
}

/// The leases of a fork of a storage's bases, which the storage counts until they are retired.
#[must_use]
pub(crate) struct StorageLease {
    packed: crate::verified_arena::ArenaLease,
    extra: crate::verified_arena::ArenaLease,
    level_args: crate::verified_arena::ArenaLease,
    wide_masks: crate::verified_arena::ArenaLease,
    nats: crate::verified_arena::ArenaLease,
    strs: crate::verified_arena::ArenaLease,
    free_bounds: crate::verified_arena::ArenaLease,
    hints: HintsLease,
}

impl StoreView for Storage {}

fn union(a: u64, b: u64) -> u64 {
    if a == ALL_VARIABLES || b == ALL_VARIABLES {
        ALL_VARIABLES
    } else {
        a | b
    }
}

#[inline(always)]
fn under(a: u64) -> u64 {
    if a == ALL_VARIABLES { a } else { a >> 1 }
}

pub(crate) fn make_node(shape: Shape) -> Option<Node> {
    match shape {
        Shape::Bound(i) => Some(Node::Bound(i)),
        Shape::App(a, b) => Some(Node::App(a, b)),
        Shape::Bind(true, a, b) => Some(Node::Lam(a, b)),
        Shape::Bind(false, a, b) => Some(Node::Pi(a, b)),
        Shape::Let(a, v, b) => Some(Node::Let(a, v, b)),
        Shape::Proj(n, i, a) => Some(Node::Proj(n, i, a)),
        Shape::Rigid(_) => None,
    }
}

impl Store for Storage {
    fn shape(&self, e: u32) -> Shape {
        let p = self.packed[e as usize];
        match p.kind {
            PackedKind::Bound => Shape::Bound(p.a),
            PackedKind::App => Shape::App(p.a, p.b),
            PackedKind::Lam => Shape::Bind(true, p.a, p.b),
            PackedKind::Pi => Shape::Bind(false, p.a, p.b),
            PackedKind::Let => {
                let [v, b] = self.extra[p.b as usize];
                Shape::Let(p.a, v, b)
            }
            PackedKind::Proj => {
                let [n, i] = self.extra[p.b as usize];
                Shape::Proj(n, i, p.a)
            }
            _ => Shape::Rigid(e),
        }
    }
    fn bound(&self, e: u32) -> u64 {
        let p = self.packed[e as usize];
        if p.rng == u16::MAX {
            self.wide_masks[(p.u & !WIDE_BIT) as usize]
        } else {
            u64::from(p.rng)
        }
    }
    fn argument_count(&self) -> usize {
        self.values.len()
    }
    fn argument(&self, index: usize) -> u32 {
        self.values[index]
    }
    #[inline(always)]
    fn may_contain_atom(&self, e: u32, target: u32) -> bool {
        match self.packed.try_get(target as usize) {
            Some(p) if p.kind == PackedKind::Free => {
                let f = self.packed[e as usize].inline_free();
                if f < FREE_SAT {
                    u32::from(f) > p.a
                } else if p.a < u32::from(FREE_SAT) {
                    true
                } else {
                    self.free_slow(e) > p.a
                }
            }
            _ => true,
        }
    }
    fn cached_subst(&self, e: u32, value: u32, depth: u32) -> Option<u32> {
        self.subst_cache.get(&(e, value, depth))
    }
    fn save_subst(&mut self, e: u32, value: u32, depth: u32, result: u32) {
        if self.subst_cache.len() > 1_000_000 {
            self.subst_cache.clear();
        }
        self.subst_cache.insert((e, value, depth), result);
    }
    fn cached_abstract(&self, e: u32, target: u32, depth: u32) -> Option<u32> {
        self.abstract_cache.get(&(e, target, depth))
    }
    fn save_abstract(&mut self, e: u32, target: u32, depth: u32, result: u32) {
        self.abstract_cache.insert((e, target, depth), result);
    }
    fn cached_block(&self, e: u32, depth: u32) -> Option<u32> {
        self.block_cache.get(&(e, 0, depth))
    }
    fn save_block(&mut self, e: u32, depth: u32, result: u32) {
        self.block_cache.insert((e, 0, depth), result);
    }
    fn intern(&mut self, shape: Shape) -> Option<u32> {
        match shape {
            Shape::App(a, b) => self.intern_binary(PackedKind::App, false, 5, a, b),
            Shape::Bind(true, a, b) => self.intern_binary(PackedKind::Lam, true, 6, a, b),
            Shape::Bind(false, a, b) => self.intern_binary(PackedKind::Pi, true, 7, a, b),
            Shape::Bound(i) => self.intern_bound(i),
            Shape::Rigid(key) => match self.packed.try_get(key as usize) {
                Some(p)
                    if !matches!(
                        p.kind,
                        PackedKind::Bound
                            | PackedKind::App
                            | PackedKind::Lam
                            | PackedKind::Pi
                            | PackedKind::Let
                            | PackedKind::Proj
                    ) =>
                {
                    Some(key)
                }
                _ => None,
            },
            other => {
                let candidate = make_node(other)?;
                // Non-rigid nodes inherit the disjunction of their child flags.
                self.node(candidate, false, true)
            }
        }
    }
}

impl Default for Storage {
    fn default() -> Self {
        Self {
            packed: Arena::default(),
            extra: Arena::default(),
            level_args: Arena::default(),
            wide_masks: Arena::default(),
            nats: Arena::default(),
            strs: Arena::default(),
            free_bounds: Arena::default(),
            free_tail: Vec::new(),
            free_tail_base: usize::MAX,
            hints: TermHints::default(),
            free_names: Cache::default(),
            subst_cache: Cache::default(),
            abstract_cache: Cache::default(),
            block_cache: Cache::default(),
            values: Vec::new(),
            base_len: 0,
        }
    }
}

impl Storage {
    #[inline(always)]
    pub(crate) fn checkpoint(&self) -> StorageCheckpoint {
        StorageCheckpoint {
            packed: self.packed.len(),
            extra: self.extra.len(),
            level_args: self.level_args.len(),
            wide_masks: self.wide_masks.len(),
            nats: self.nats.len(),
            strs: self.strs.len(),
            free_bounds: self.free_bounds.len(),
        }
    }

    pub(crate) fn leased(&self) -> bool {
        self.packed.leased()
            || self.extra.leased()
            || self.level_args.leased()
            || self.wide_masks.leased()
            || self.nats.leased()
            || self.strs.leased()
            || self.free_bounds.leased()
    }

    pub(crate) fn allocation_counts(&self) -> ((usize, usize), (usize, usize)) {
        let p = self.packed.allocation_counts();
        let e = self.extra.allocation_counts();
        let l = self.level_args.allocation_counts();
        let w = self.wide_masks.allocation_counts();
        let n = self.nats.allocation_counts();
        let s = self.strs.allocation_counts();
        let f = self.free_bounds.allocation_counts();
        (p, (e.0 + l.0 + w.0 + n.0 + s.0 + f.0, e.1 + l.1 + w.1 + n.1 + s.1 + f.1))
    }

    pub(crate) fn trim_pass(&mut self, budget: &mut crate::parse::pages::Budget) {
        budget.visit(&mut self.packed);
        budget.visit(&mut self.extra);
        budget.visit(&mut self.level_args);
        budget.visit(&mut self.wide_masks);
        budget.visit(&mut self.nats);
        budget.visit(&mut self.strs);
        budget.visit(&mut self.free_bounds);
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn packed_ref_slow(&self, e: u32) -> &PackedNode {
        &self.packed[e as usize]
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn extra_at_slow(&self, idx: u32) -> [u32; 2] {
        self.extra[idx as usize]
    }

    #[inline(always)]
    pub(crate) fn nat_literal_at(&self, idx: u32) -> &BigUint {
        &self.nats[idx as usize]
    }

    #[inline(always)]
    pub(crate) fn str_literal_at(&self, idx: u32) -> &str {
        &self.strs[idx as usize]
    }

    /// Decode `PackedNode` into a `NodeView`.
    #[inline(always)]
    pub(crate) fn view_packed(&self, p: PackedNode) -> NodeView {
        match p.kind {
            PackedKind::Bound => NodeView::Bound(p.a),
            PackedKind::Free => NodeView::Free(p.a),
            PackedKind::Sort => NodeView::Sort(p.a),
            PackedKind::Const => NodeView::Const(p.a, p.b == 0),
            PackedKind::App => NodeView::App(p.a, p.b),
            PackedKind::Lam => NodeView::Lam(p.a, p.b),
            PackedKind::Pi => NodeView::Pi(p.a, p.b),
            PackedKind::Let => {
                let [v, b] = self.extra[p.b as usize];
                NodeView::Let(p.a, v, b)
            }
            PackedKind::Proj => {
                let [n, i] = self.extra[p.b as usize];
                NodeView::Proj(n, i, p.a)
            }
            PackedKind::Nat => NodeView::Nat,
            PackedKind::Str => NodeView::Str,
        }
    }

    /// Element-wise decode of pooled universe arguments at `off`.
    pub(crate) fn level_args_at(&self, off: usize) -> SmallVec<[u32; 4]> {
        let len = self.level_args[off] as usize;
        let mut out = SmallVec::with_capacity(len);
        let mut i = 0;
        while i < len {
            out.push(self.level_args[off + 1 + i]);
            i += 1;
        }
        out
    }

    #[inline]
    pub(crate) fn const_universe_args_from_packed(&self, p: PackedNode) -> SmallVec<[u32; 4]> {
        debug_assert_eq!(p.kind, PackedKind::Const);
        match p.decode_const_levels() {
            ConstLevelsTag::Empty => SmallVec::new(),
            ConstLevelsTag::Single(l) => {
                let mut out = SmallVec::new();
                out.push(l);
                out
            }
            ConstLevelsTag::Pooled(off) => self.level_args_at(off),
        }
    }

    #[inline(always)]
    pub(crate) fn with_const_universe_args_from_packed<R>(
        &self,
        p: PackedNode,
        f: impl FnOnce(&[u32]) -> R,
    ) -> R {
        debug_assert_eq!(p.kind, PackedKind::Const);
        match p.decode_const_levels() {
            ConstLevelsTag::Empty => f(&[]),
            ConstLevelsTag::Single(l) => f(&[l]),
            ConstLevelsTag::Pooled(off) => {
                let out = self.level_args_at(off);
                f(&out)
            }
        }
    }

    /// Decode a `PackedNode` into an owned `Node`.
    #[inline]
    pub(crate) fn unpack_packed(&self, p: PackedNode) -> Node {
        match p.kind {
            PackedKind::Bound => Node::Bound(p.a),
            PackedKind::Free => Node::Free(p.a),
            PackedKind::Sort => Node::Sort(p.a),
            PackedKind::Const => {
                let us = self.const_universe_args_from_packed(p);
                Node::Const(p.a, UniverseArgs::new(us.into_vec()))
            }
            PackedKind::App => Node::App(p.a, p.b),
            PackedKind::Lam => Node::Lam(p.a, p.b),
            PackedKind::Pi => Node::Pi(p.a, p.b),
            PackedKind::Let => {
                let [v, b] = self.extra[p.b as usize];
                Node::Let(p.a, v, b)
            }
            PackedKind::Proj => {
                let [n, i] = self.extra[p.b as usize];
                Node::Proj(n, i, p.a)
            }
            PackedKind::Nat => Node::Nat(self.nats[p.a as usize].clone()),
            PackedKind::Str => Node::Str(self.strs[p.a as usize].clone()),
        }
    }

    /// Total node read decoding the stored entry at `e` into a `Node`.
    #[inline]
    pub(crate) fn unpack(&self, e: u32) -> Node {
        self.unpack_packed(self.packed[e as usize])
    }

    /// Uncached total node read for snapshot encoding without populating decoded page caches.
    pub(crate) fn unpack_uncached(&self, e: u32) -> Node {
        let p = self.packed.with_uncached(e as usize, |p| *p);
        match p.kind {
            PackedKind::Bound => Node::Bound(p.a),
            PackedKind::Free => Node::Free(p.a),
            PackedKind::Sort => Node::Sort(p.a),
            PackedKind::Const => {
                let us = match p.decode_const_levels() {
                    ConstLevelsTag::Empty => Vec::new(),
                    ConstLevelsTag::Single(l) => vec![l],
                    ConstLevelsTag::Pooled(off) => {
                        let len = self.level_args.with_uncached(off, |&n| n) as usize;
                        let mut out = Vec::with_capacity(len);
                        let mut i = 0;
                        while i < len {
                            out.push(self.level_args.with_uncached(off + 1 + i, |&l| l));
                            i += 1;
                        }
                        out
                    }
                };
                Node::Const(p.a, UniverseArgs::new(us))
            }
            PackedKind::App => Node::App(p.a, p.b),
            PackedKind::Lam => Node::Lam(p.a, p.b),
            PackedKind::Pi => Node::Pi(p.a, p.b),
            PackedKind::Let => {
                let [v, b] = self.extra.with_uncached(p.b as usize, |&x| x);
                Node::Let(p.a, v, b)
            }
            PackedKind::Proj => {
                let [n, i] = self.extra.with_uncached(p.b as usize, |&x| x);
                Node::Proj(n, i, p.a)
            }
            PackedKind::Nat => Node::Nat(self.nats.with_uncached(p.a as usize, Arc::clone)),
            PackedKind::Str => Node::Str(self.strs.with_uncached(p.a as usize, Arc::clone)),
        }
    }

    /// Allocation-free copy projection of the stored entry at `e`.
    #[inline(always)]
    pub(crate) fn view_node(&self, e: u32) -> NodeView {
        self.view_packed(self.packed[e as usize])
    }

    /// Checked allocation-free projection of the stored entry at `e`.
    #[inline]
    pub(crate) fn try_view_node(&self, e: u32) -> Option<NodeView> {
        self.packed.try_get(e as usize).copied().map(|p| self.view_packed(p))
    }

    /// Owned copy of the universe arguments of `Node::Const` at `e`.
    /// Used when the caller mutates `Terms` while iterating over the levels;
    /// read-only hot loops use [`Self::with_const_universe_args`] to avoid copying.
    #[inline]
    pub(crate) fn const_universe_args(&self, e: u32) -> SmallVec<[u32; 4]> {
        self.const_universe_args_from_packed(self.packed[e as usize])
    }

    /// Natural literal value of `Node::Nat` at `e`.
    #[inline]
    pub(crate) fn nat_literal(&self, e: u32) -> &BigUint {
        let p = self.packed[e as usize];
        debug_assert_eq!(p.kind, PackedKind::Nat);
        &self.nats[p.a as usize]
    }

    /// String literal value of `Node::Str` at `e`.
    #[inline]
    pub(crate) fn str_literal(&self, e: u32) -> &str {
        let p = self.packed[e as usize];
        debug_assert_eq!(p.kind, PackedKind::Str);
        &self.strs[p.a as usize]
    }

    /// Cold path for `meta_from_packed` when `rng == u16::MAX`, `u` is escaped/`U_ALL`, or `free >= FREE_SAT`.
    #[cold]
    #[inline(never)]
    pub(crate) fn meta_slow(&self, e: u32, p: PackedNode) -> Meta {
        let free_inline = p.inline_free();
        let free = if free_inline < FREE_SAT {
            u32::from(free_inline)
        } else {
            self.free_bound_lookup(e).expect("missing saturated free bound")
        };
        let poly = p.polymorphic();
        match p.decode_meta_tag() {
            MaskTag::Inline(u) => Meta::new(u64::from(p.rng), u64::from(u), free, poly),
            MaskTag::AllShort => Meta::new(u64::from(p.rng), ALL_VARIABLES, free, poly),
            MaskTag::WideMask(idx) => Meta::new(u64::from(p.rng), self.wide_masks[idx], free, poly),
            MaskTag::WideBound(idx) => Meta::new(self.wide_masks[idx], ALL_VARIABLES, free, poly),
        }
    }

    /// Decode `Meta` from an already-fetched `PackedNode`.
    #[inline(always)]
    pub(crate) fn meta_from_packed(&self, e: u32, p: PackedNode) -> Meta {
        let free_inline = p.inline_free();
        if (p.u & WIDE_BIT) == 0 && free_inline < FREE_SAT {
            let mask = u64::from(p.u);
            return Meta {
                support_or_bound: mask,
                short_bound: p.rng,
                key_support: KeySupport::classify(p.rng, mask),
                free: u32::from(free_inline),
                polymorphic: p.polymorphic(),
            };
        }
        self.meta_slow(e, p)
    }

    /// Total metadata read at `e`.
    #[inline(always)]
    pub(crate) fn meta_at(&self, e: u32) -> Meta {
        self.meta_from_packed(e, self.packed[e as usize])
    }

    /// Checked metadata read returning `None` when `e` is out of bounds.
    #[inline]
    pub(crate) fn try_meta_at(&self, e: u32) -> Option<Meta> {
        self.packed.try_get(e as usize).copied().map(|p| self.meta_from_packed(e, p))
    }

    #[inline(always)]
    pub(crate) fn node_len(&self) -> usize {
        self.packed.len()
    }

    #[inline(always)]
    pub(crate) fn base_node_len(&self) -> usize {
        self.packed.base_len()
    }

    #[inline(always)]
    pub(crate) fn has_free_at(&self, e: u32) -> bool {
        self.packed[e as usize].has_free()
    }

    #[inline(always)]
    pub(crate) fn free_from_packed(&self, e: u32, p: PackedNode) -> u32 {
        let f = p.inline_free();
        if f < FREE_SAT {
            u32::from(f)
        } else {
            self.free_slow(e)
        }
    }

    /// Record an exact saturated `free >= FREE_SAT` bound for newly pushed unfrozen node `index`.
    /// Stored directly in `free_tail` (and materialized into `free_bounds` only on `freeze()`),
    /// avoiding side-arena growth and rewind-time clearing on temporary scratch subtrees.
    #[inline(always)]
    fn record_free_bound(&mut self, index: u32, free: u32) {
        let idx = index as usize;
        if let Some(off) = idx.checked_sub(self.free_tail_base) {
            if off == self.free_tail.len() {
                self.free_tail.push(free);
                return;
            }
            if off < self.free_tail.len() {
                self.free_tail[off] = free;
                return;
            }
        }
        self.record_free_bound_grow(idx, free);
    }

    #[cold]
    #[inline(never)]
    fn record_free_bound_grow(&mut self, idx: usize, free: u32) {
        if self.free_tail.is_empty() {
            self.free_tail_base = idx;
            self.free_tail.push(free);
            return;
        }
        debug_assert!(idx >= self.free_tail_base, "unfrozen saturated node before free_tail_base");
        let off = idx - self.free_tail_base;
        self.free_tail.resize(off + 1, 0);
        self.free_tail[off] = free;
    }

    /// O(1) lookup for a live saturated node: checks the lazy unfrozen tail
    /// vector first, falling back to binary search over the frozen `free_bounds` prefix.
    #[inline(always)]
    pub(crate) fn free_bound_lookup(&self, e: u32) -> Option<u32> {
        let p = *self.packed.try_get(e as usize)?;
        if p.inline_free() < FREE_SAT {
            return None;
        }
        let idx = e as usize;
        if let Some(off) = idx.checked_sub(self.free_tail_base)
            && let Some(&bound) = self.free_tail.get(off)
            && bound != 0
        {
            return Some(bound);
        }
        self.free_bound_lookup_base(e)
    }

    #[cold]
    #[inline(never)]
    fn free_bound_lookup_base(&self, e: u32) -> Option<u32> {
        let len = self.free_bounds.base_len();
        if len == 0 {
            return None;
        }
        let mut lo = 0usize;
        let mut hi = len;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let [id, bound] = self.free_bounds[mid];
            if id < e {
                lo = mid + 1;
            } else if id > e {
                hi = mid;
            } else {
                return Some(bound);
            }
        }
        None
    }

    #[inline(always)]
    fn free_slow(&self, e: u32) -> u32 {
        let idx = e as usize;
        if let Some(off) = idx.checked_sub(self.free_tail_base)
            && let Some(&bound) = self.free_tail.get(off)
        {
            return bound;
        }
        self.free_bound_lookup_base(e)
            .expect("missing saturated free bound")
    }

    #[inline(always)]
    pub(crate) fn free_at(&self, e: u32) -> u32 {
        self.free_from_packed(e, self.packed[e as usize])
    }

    #[inline(always)]
    pub(crate) fn polymorphic_at(&self, e: u32) -> bool {
        self.packed[e as usize].polymorphic()
    }

    #[inline(always)]
    pub(crate) fn short_bound_at(&self, e: u32) -> u16 {
        self.packed[e as usize].rng
    }

    /// Borrow the universe arguments of `Node::Const` at `e` without copying into a `SmallVec`.
    /// Used in read-only hot loops (`parse.rs` stream checks, `inductive.rs` predicates).
    #[inline(always)]
    pub(crate) fn with_const_universe_args<R>(&self, e: u32, f: impl FnOnce(&[u32]) -> R) -> R {
        self.with_const_universe_args_from_packed(self.packed[e as usize], f)
    }

    /// Compare already-fetched packed node `p` against `other` by decoded content without cloning.
    #[inline(always)]
    pub(crate) fn same_packed(&self, p: PackedNode, other: &Node) -> bool {
        match (p.kind, other) {
            (PackedKind::Bound, Node::Bound(i))
            | (PackedKind::Free, Node::Free(i))
            | (PackedKind::Sort, Node::Sort(i)) => p.a == *i,
            (PackedKind::App, Node::App(a, b))
            | (PackedKind::Lam, Node::Lam(a, b))
            | (PackedKind::Pi, Node::Pi(a, b)) => p.a == *a && p.b == *b,
            (PackedKind::Let, Node::Let(t, v, b)) => {
                p.a == *t && self.extra[p.b as usize] == [*v, *b]
            }
            (PackedKind::Proj, Node::Proj(n, i, s)) => {
                p.a == *s && self.extra[p.b as usize] == [*n, *i]
            }
            (PackedKind::Const, Node::Const(n, us)) => {
                if p.a != *n {
                    return false;
                }
                let slice = us.as_slice();
                match p.decode_const_levels() {
                    ConstLevelsTag::Empty => slice.is_empty(),
                    ConstLevelsTag::Single(l) => slice.len() == 1 && slice[0] == l,
                    ConstLevelsTag::Pooled(off) => {
                        let len = self.level_args[off] as usize;
                        if len != slice.len() {
                            return false;
                        }
                        let mut i = 0;
                        while i < len {
                            if self.level_args[off + 1 + i] != slice[i] {
                                return false;
                            }
                            i += 1;
                        }
                        true
                    }
                }
            }
            (PackedKind::Nat, Node::Nat(n)) => *self.nats[p.a as usize] == **n,
            (PackedKind::Str, Node::Str(s)) => *self.strs[p.a as usize] == **s,
            _ => false,
        }
    }

    /// Compare stored node `e` against `other` by decoded content without cloning.
    #[inline]
    pub(crate) fn same_node(&self, e: u32, other: &Node) -> bool {
        self.same_packed(self.packed[e as usize], other)
    }

    /// Compare two stored nodes `a` and `b` by decoded content.
    #[inline]
    pub(crate) fn nodes_equal(&self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        let pa = self.packed[a as usize];
        let pb = self.packed[b as usize];
        if pa.kind != pb.kind {
            return false;
        }
        match pa.kind {
            PackedKind::Bound | PackedKind::Free | PackedKind::Sort => pa.a == pb.a,
            PackedKind::App | PackedKind::Lam | PackedKind::Pi => pa.a == pb.a && pa.b == pb.b,
            PackedKind::Let | PackedKind::Proj => {
                pa.a == pb.a && self.extra[pa.b as usize] == self.extra[pb.b as usize]
            }
            PackedKind::Const => {
                if pa.a != pb.a {
                    return false;
                }
                match (pa.decode_const_levels(), pb.decode_const_levels()) {
                    (ConstLevelsTag::Empty, ConstLevelsTag::Empty) => true,
                    (ConstLevelsTag::Single(x), ConstLevelsTag::Single(y)) => x == y,
                    (ConstLevelsTag::Pooled(oa), ConstLevelsTag::Pooled(ob)) => {
                        let la = self.level_args[oa] as usize;
                        let lb = self.level_args[ob] as usize;
                        if la != lb {
                            return false;
                        }
                        let mut i = 0;
                        while i < la {
                            if self.level_args[oa + 1 + i] != self.level_args[ob + 1 + i] {
                                return false;
                            }
                            i += 1;
                        }
                        true
                    }
                    _ => false,
                }
            }
            PackedKind::Nat => self.nats[pa.a as usize] == self.nats[pb.a as usize],
            PackedKind::Str => self.strs[pa.a as usize] == self.strs[pb.a as usize],
        }
    }

    #[inline(always)]
    pub(crate) fn unfrozen_view(&self) -> StorageView<'_> {
        StorageView {
            storage: self,
            packed: self.packed.unfrozen_tail(),
            extra: self.extra.unfrozen_tail(),
        }
    }

    #[inline(always)]
    pub(crate) fn base_view(&self) -> StorageView<'_> {
        StorageView {
            storage: self,
            packed: self.packed.base().contiguous(),
            extra: self.extra.base().contiguous(),
        }
    }

    /// Atomically pack and append `(node, meta)` into `self`, returning its index.
    /// Checks all capacity bounds before mutating any arena so `None` leaves zero
    /// orphan side-pool entries.
    pub(crate) fn pack_and_push(&mut self, node: Node, meta: Meta) -> Option<u32> {
        let index = next_index(self.packed.len())?;

        // Check side-pool capacities before pushing anything.
        let (kind, a, b, push_extra, push_levels, push_nat, push_str): (
            PackedKind,
            u32,
            u32,
            Option<[u32; 2]>,
            Option<UniverseArgs>,
            Option<Arc<BigUint>>,
            Option<Arc<String>>,
        ) = match node {
            Node::Bound(i) => (PackedKind::Bound, i, 0, None, None, None, None),
            Node::Free(i) => (PackedKind::Free, i, 0, None, None, None, None),
            Node::Sort(l) => (PackedKind::Sort, l, 0, None, None, None, None),
            Node::App(f, x) => (PackedKind::App, f, x, None, None, None, None),
            Node::Lam(d, body) => (PackedKind::Lam, d, body, None, None, None, None),
            Node::Pi(d, body) => (PackedKind::Pi, d, body, None, None, None, None),
            Node::Let(t, v, body) => {
                let idx = u32::try_from(self.extra.len()).ok()?;
                (PackedKind::Let, t, idx, Some([v, body]), None, None, None)
            }
            Node::Proj(n, i, s) => {
                let idx = u32::try_from(self.extra.len()).ok()?;
                (PackedKind::Proj, s, idx, Some([n, i]), None, None, None)
            }
            Node::Const(n, us) => {
                let slice = us.as_slice();
                if slice.is_empty() {
                    (PackedKind::Const, n, 0, None, None, None, None)
                } else if slice.len() == 1 && slice[0] < WIDE_BIT {
                    (PackedKind::Const, n, WIDE_BIT | slice[0], None, None, None, None)
                } else {
                    let _len_u32 = u32::try_from(slice.len()).ok()?;
                    let off = self.level_args.len();
                    let end = off.checked_add(1)?.checked_add(slice.len())?;
                    if end > (WIDE_BIT as usize - 1) {
                        return None;
                    }
                    let b = u32::try_from(off + 1).ok()?;
                    (PackedKind::Const, n, b, None, Some(us), None, None)
                }
            }
            Node::Nat(v) => {
                let idx = u32::try_from(self.nats.len()).ok()?;
                (PackedKind::Nat, idx, 0, None, None, Some(v), None)
            }
            Node::Str(v) => {
                let idx = u32::try_from(self.strs.len()).ok()?;
                (PackedKind::Str, idx, 0, None, None, None, Some(v))
            }
        };

        let rng = meta.short_bound();
        let (u, push_wide): (u32, Option<u64>) = if rng == u16::MAX {
            let wide_idx = u32::try_from(self.wide_masks.len()).ok()?;
            if wide_idx >= WIDE_BIT - 1 {
                return None;
            }
            (WIDE_BIT | wide_idx, Some(meta.loose()))
        } else {
            let mask = meta.mask();
            if mask == ALL_VARIABLES {
                (U_ALL, None)
            } else if mask < u64::from(WIDE_BIT) {
                (mask as u32, None)
            } else {
                let wide_idx = u32::try_from(self.wide_masks.len()).ok()?;
                if wide_idx >= WIDE_BIT - 1 {
                    return None;
                }
                (WIDE_BIT | wide_idx, Some(mask))
            }
        };

        // All bounds verified — commit pushes atomically.
        if let Some(pair) = push_extra {
            self.extra.push(pair);
        }
        if let Some(us) = push_levels {
            let slice = us.as_slice();
            self.level_args.push(slice.len() as u32);
            let mut i = 0;
            while i < slice.len() {
                self.level_args.push(slice[i]);
                i += 1;
            }
        }
        if let Some(v) = push_nat {
            self.nats.push(v);
        }
        if let Some(v) = push_str {
            self.strs.push(v);
        }
        if let Some(w) = push_wide {
            self.wide_masks.push(w);
        }
        let flags = PackedNode::pack_flags(meta.polymorphic, meta.free);
        self.packed.push(PackedNode { a, b, u, kind, flags, rng });
        if meta.free >= u32::from(FREE_SAT) {
            self.record_free_bound(index, meta.free);
        }
        Some(index)
    }

    /// Append an imported application or binder whose children are stored,
    /// with the metadata `import` computes for it.
    #[inline(always)]
    pub(crate) fn import_compound(&mut self, n: Node) -> u32 {
        let (kind, a, b, binder) = match n {
            Node::App(a, b) => (PackedKind::App, a, b, false),
            Node::Lam(a, b) => (PackedKind::Lam, a, b, true),
            Node::Pi(a, b) => (PackedKind::Pi, a, b, true),
            _ => unreachable!("import_compound of a leaf"),
        };
        let tail = self.packed.unfrozen_tail();
        let (pa, pb) = if !tail.is_empty() {
            (tail[a as usize], tail[b as usize])
        } else {
            (self.packed[a as usize], self.packed[b as usize])
        };
        // Fast path 1: `(u & WIDE_BIT) == 0` implies `rng < u16::MAX` and an inline 31-bit mask.
        if ((pa.u | pb.u) & WIDE_BIT) == 0 {
            let right_mask = if binder { pb.u >> 1 } else { pb.u };
            let right_bound = pb.rng.saturating_sub(u16::from(binder));
            let rng = pa.rng.max(right_bound);
            let u = pa.u | right_mask;
            let flags = (pa.flags | pb.flags) & FLAG_POLY;
            let index = next_index(self.packed.len()).expect("expression store exhausted");
            self.packed.push(PackedNode { a, b, u, kind, flags, rng });
            return index;
        }
        // Fast path 2: either child is `U_ALL` with `rng < u16::MAX` (and the other is inline or `U_ALL`),
        // so the combined mask is `U_ALL` and `rng < u16::MAX`.
        if pa.rng < u16::MAX
            && pb.rng < u16::MAX
            && ((pa.u & WIDE_BIT) == 0 || pa.u == U_ALL)
            && ((pb.u & WIDE_BIT) == 0 || pb.u == U_ALL)
        {
            let right_bound = pb.rng.saturating_sub(u16::from(binder));
            let rng = pa.rng.max(right_bound);
            let flags = (pa.flags | pb.flags) & FLAG_POLY;
            let index = next_index(self.packed.len()).expect("expression store exhausted");
            self.packed.push(PackedNode { a, b, u: U_ALL, kind, flags, rng });
            return index;
        }
        self.import_compound_slow(n, a, b, pa, pb, binder)
    }

    #[cold]
    #[inline(never)]
    fn import_compound_slow(
        &mut self,
        n: Node,
        a: u32,
        b: u32,
        pa: PackedNode,
        pb: PackedNode,
        binder: bool,
    ) -> u32 {
        let meta = self
            .meta_from_packed(a, pa)
            .combine(self.meta_from_packed(b, pb), binder, 0);
        self.pack_and_push(n, meta)
            .expect("expression store exhausted")
    }

    /// Make room for `n` more nodes.
    pub(crate) fn reserve(&mut self, n: usize) {
        self.packed.reserve(n);
    }

    pub(crate) fn set_arguments(&mut self, values: Vec<u32>) {
        if crate::verified_node_eq::same_indices(self.values.as_slice(), values.as_slice()) {
            return;
        }
        self.block_cache.clear();
        self.values = values;
    }
    pub(crate) fn single(&mut self, e: u32, value: u32, depth: u32) -> Option<u32> {
        crate::verified_scope_engine::subst(self, e, value, depth)
    }
    pub(crate) fn many(&mut self, e: u32, values: Vec<u32>) -> Option<u32> {
        if values.is_empty() || self.short_bound_at(e) == 0 {
            return Some(e);
        }
        if self.short_bound_at(e) == 1 {
            let value = values[values.len() - 1];
            return self.single(e, value, 0);
        }
        self.set_arguments(values);
        crate::verified_scope_engine::block(self, e, 0)
    }
    pub(crate) fn close(&mut self, e: u32, target: u32, depth: u32) -> Option<u32> {
        crate::verified_scope_engine::close_atom(self, e, target, depth)
    }
    pub(crate) fn free_variable(&mut self, var: u32) -> Option<u32> {
        if let Some(index) = self.free_names.get(&(var, 0, 0))
            && let Some(p) = self.packed.try_get(index as usize)
            && p.kind == PackedKind::Free
            && p.a == var
        {
            return Some(index);
        }
        let free = var.checked_add(1)?;
        let index = next_index(self.packed.len())?;
        let flags = PackedNode::pack_flags(false, free);
        self.packed.push(PackedNode {
            a: var,
            b: 0,
            u: 0,
            kind: PackedKind::Free,
            flags,
            rng: 0,
        });
        if free >= u32::from(FREE_SAT) {
            self.record_free_bound(index, free);
        }
        self.free_names.insert((var, 0, 0), index);
        Some(index)
    }
    /// The metadata of a node with these children; `leaf` is whether a sort
    /// or constant mentions universe parameters.
    fn meta_of(&self, node: &Node, leaf: bool) -> Option<Meta> {
        let m = |e: &u32| self.meta_at(*e);
        Some(match node {
            Node::Bound(i) => Meta::new(
                verified_scope::variable_bound(*i),
                if *i < 64 { 1 << i } else { ALL_VARIABLES },
                0,
                false,
            ),
            Node::App(a, b) => {
                let (a, b) = (m(a), m(b));
                a.combine(b, false, max_free(a.free, b.free))
            }
            Node::Lam(a, b) | Node::Pi(a, b) => {
                let (a, b) = (m(a), m(b));
                a.combine(b, true, max_free(a.free, b.free))
            }
            Node::Let(a, v, b) => {
                let (a, v, b) = (m(a), m(v), m(b));
                Meta::new(
                    verified_scope::let_bound(a.loose(), v.loose(), b.loose()),
                    union(union(a.mask(), v.mask()), under(b.mask())),
                    max_free(a.free, max_free(v.free, b.free)),
                    a.polymorphic || v.polymorphic || b.polymorphic,
                )
            }
            Node::Proj(_, _, a) => m(a),
            Node::Free(i) => Meta { free: i.checked_add(1)?, ..Meta::default() },
            Node::Sort(_) | Node::Const(..) => Meta {
                polymorphic: leaf,
                ..Meta::default()
            },
            Node::Nat(_) | Node::Str(_) => Meta::default(),
        })
    }
    #[inline(always)]
    fn matches_hint(&self, id: u32, node: &Node, leaf: bool) -> bool {
        let Some(&p) = self.packed.try_get(id as usize) else {
            return false;
        };
        self.same_packed(p, node) && (!leaf || p.polymorphic())
    }

    /// Exact fingerprint of stored node `id` matching `verified_node_eq::fingerprint(&self.unpack(id))`
    /// without decoding or allocating a `Node`.
    #[inline(always)]
    pub(crate) fn fingerprint_packed(&self, id: u32) -> u64 {
        use crate::verified_node_eq::mix_hint;
        let p = &self.packed[id as usize];
        match p.kind {
            PackedKind::Bound => mix_hint(1, u64::from(p.a)),
            PackedKind::Free => mix_hint(2, u64::from(p.a)),
            PackedKind::Sort => mix_hint(3, u64::from(p.a)),
            PackedKind::Const => {
                let mut hash = mix_hint(4, u64::from(p.a));
                match p.decode_const_levels() {
                    ConstLevelsTag::Empty => hash,
                    ConstLevelsTag::Single(l) => mix_hint(hash, u64::from(l)),
                    ConstLevelsTag::Pooled(off) => {
                        let len = self.level_args[off] as usize;
                        let mut i = 0;
                        while i < len {
                            hash = mix_hint(hash, u64::from(self.level_args[off + 1 + i]));
                            i += 1;
                        }
                        hash
                    }
                }
            }
            PackedKind::App => mix_hint(mix_hint(5, u64::from(p.a)), u64::from(p.b)),
            PackedKind::Lam => mix_hint(mix_hint(6, u64::from(p.a)), u64::from(p.b)),
            PackedKind::Pi => mix_hint(mix_hint(7, u64::from(p.a)), u64::from(p.b)),
            PackedKind::Let => {
                let [v, b] = self.extra[p.b as usize];
                mix_hint(mix_hint(mix_hint(8, u64::from(p.a)), u64::from(v)), u64::from(b))
            }
            PackedKind::Proj => {
                let [n, i] = self.extra[p.b as usize];
                mix_hint(mix_hint(mix_hint(9, u64::from(n)), u64::from(i)), u64::from(p.a))
            }
            PackedKind::Nat => {
                let digits = self.nats[p.a as usize].to_u32_digits();
                let mut hash = 10u64;
                let mut i = 0;
                while i < digits.len() {
                    hash = mix_hint(hash, u64::from(digits[i]));
                    i += 1;
                }
                hash
            }
            PackedKind::Str => {
                let bytes = self.strs[p.a as usize].as_bytes();
                let mut hash = 11u64;
                let mut i = 0;
                while i < bytes.len() {
                    hash = mix_hint(hash, u64::from(bytes[i]));
                    i += 1;
                }
                hash
            }
        }
    }

    fn find_hinted(&self, hash: u64, include_base: bool, node: &Node, leaf: bool) -> Option<u32> {
        let tag = hash as u32;
        let mut next = if include_base {
            self.hints.heads.get(&tag)
        } else {
            self.hints.heads.get_local(&tag)
        };
        while let Some(&id) = next {
            if self.matches_hint(id, node, leaf) {
                return Some(id);
            }
            next = self.hints.previous.get(&id);
        }
        if !include_base {
            return None;
        }
        // The index's candidates of another whole fingerprint cannot equal the node: keeping only those of
        // `hash` tries the nodes a fingerprint-keyed table would, in its order.
        for id in self.hints.packed.as_ref()?.candidates(node, hash) {
            if self.packed.try_get(id as usize).is_none() {
                continue;
            }
            if self.fingerprint_packed(id) == hash && self.matches_hint(id, node, leaf) {
                return Some(id);
            }
        }
        None
    }

    /// Direct interning for `App` / `Lam` / `Pi` shapes without building a `Node`.
    #[inline(always)]
    fn intern_binary(
        &mut self,
        kind: PackedKind,
        binder: bool,
        tag_word: u64,
        a: u32,
        b: u32,
    ) -> Option<u32> {
        let len = self.packed.len();
        if (a as usize) >= len || (b as usize) >= len {
            return None;
        }
        let hash = crate::verified_node_eq::mix_hint(
            crate::verified_node_eq::mix_hint(tag_word, u64::from(a)),
            u64::from(b),
        );
        let tag = hash as u32;
        let include_base = self.base_len == 0
            || ((a as usize) < self.base_len && (b as usize) < self.base_len);
        let mut next = if include_base {
            self.hints.heads.get(&tag)
        } else {
            self.hints.heads.get_local(&tag)
        };
        while let Some(&id) = next {
            if let Some(&p) = self.packed.try_get(id as usize)
                && p.kind == kind
                && p.a == a
                && p.b == b
            {
                return Some(id);
            }
            next = self.hints.previous.get(&id);
        }
        if include_base && let Some(packed_hints) = self.hints.packed.as_ref() {
            let node = match kind {
                PackedKind::App => Node::App(a, b),
                PackedKind::Lam => Node::Lam(a, b),
                _ => Node::Pi(a, b),
            };
            for id in packed_hints.candidates(&node, hash) {
                if let Some(&p) = self.packed.try_get(id as usize)
                    && p.kind == kind
                    && p.a == a
                    && p.b == b
                {
                    return Some(id);
                }
            }
        }
        let index = match self.push_binary_inline(kind, binder, a, b) {
            Some(res) => res?,
            None => {
                let node = match kind {
                    PackedKind::App => Node::App(a, b),
                    PackedKind::Lam => Node::Lam(a, b),
                    _ => Node::Pi(a, b),
                };
                self.push_node_slow(node, false)?
            }
        };
        self.hints.insert(tag, index);
        Some(index)
    }

    /// Direct interning for `Bound(i)` shapes without building a `Node`.
    #[inline(always)]
    fn intern_bound(&mut self, i: u32) -> Option<u32> {
        let hash = crate::verified_node_eq::mix_hint(1, u64::from(i));
        let tag = hash as u32;
        let mut next = self.hints.heads.get(&tag);
        while let Some(&id) = next {
            if let Some(&p) = self.packed.try_get(id as usize)
                && p.kind == PackedKind::Bound
                && p.a == i
            {
                return Some(id);
            }
            next = self.hints.previous.get(&id);
        }
        if let Some(packed_hints) = self.hints.packed.as_ref() {
            let node = Node::Bound(i);
            for id in packed_hints.candidates(&node, hash) {
                if let Some(&p) = self.packed.try_get(id as usize)
                    && p.kind == PackedKind::Bound
                    && p.a == i
                {
                    return Some(id);
                }
            }
        }
        let index = if i < 31 {
            let index = next_index(self.packed.len())?;
            self.packed.push(PackedNode {
                a: i,
                b: 0,
                u: 1u32 << i,
                kind: PackedKind::Bound,
                flags: 0,
                rng: (i + 1) as u16,
            });
            index
        } else if i < 64 {
            let index = next_index(self.packed.len())?;
            let wide_idx = u32::try_from(self.wide_masks.len()).ok()?;
            if wide_idx >= WIDE_BIT - 1 {
                return None;
            }
            self.wide_masks.push(1u64 << i);
            self.packed.push(PackedNode {
                a: i,
                b: 0,
                u: WIDE_BIT | wide_idx,
                kind: PackedKind::Bound,
                flags: 0,
                rng: (i + 1) as u16,
            });
            index
        } else if i < u32::from(u16::MAX) - 1 {
            let index = next_index(self.packed.len())?;
            self.packed.push(PackedNode {
                a: i,
                b: 0,
                u: U_ALL,
                kind: PackedKind::Bound,
                flags: 0,
                rng: (i + 1) as u16,
            });
            index
        } else {
            self.push_node_slow(Node::Bound(i), false)?
        };
        self.hints.insert(tag, index);
        Some(index)
    }

    #[inline(always)]
    fn push_binary_inline(
        &mut self,
        kind: PackedKind,
        binder: bool,
        a: u32,
        b: u32,
    ) -> Option<Option<u32>> {
        let pa = self.packed[a as usize];
        let pb = self.packed[b as usize];
        let u = if ((pa.u | pb.u) & WIDE_BIT) == 0 {
            let right_mask = if binder { pb.u >> 1 } else { pb.u };
            pa.u | right_mask
        } else if pa.rng < u16::MAX && pb.rng < u16::MAX {
            if pa.u == U_ALL || pb.u == U_ALL {
                U_ALL
            } else {
                let ma = if (pa.u & WIDE_BIT) == 0 {
                    u64::from(pa.u)
                } else {
                    self.wide_masks[(pa.u & !WIDE_BIT) as usize]
                };
                let mb = if (pb.u & WIDE_BIT) == 0 {
                    u64::from(pb.u)
                } else {
                    self.wide_masks[(pb.u & !WIDE_BIT) as usize]
                };
                let combined = ma | if binder { mb >> 1 } else { mb };
                if combined < (1u64 << 31) {
                    combined as u32
                } else if combined == ALL_VARIABLES {
                    U_ALL
                } else {
                    let Some(index) = next_index(self.packed.len()) else {
                        return Some(None);
                    };
                    let Ok(wide_idx) = u32::try_from(self.wide_masks.len()) else {
                        return Some(None);
                    };
                    if wide_idx >= WIDE_BIT - 1 {
                        return Some(None);
                    }
                    let fa = pa.inline_free();
                    let fb = pb.inline_free();
                    let right_bound = pb.rng.saturating_sub(u16::from(binder));
                    let rng = pa.rng.max(right_bound);
                    let poly = (pa.flags | pb.flags) & FLAG_POLY;
                    self.wide_masks.push(combined);
                    let u_wide = WIDE_BIT | wide_idx;
                    if fa < FREE_SAT && fb < FREE_SAT {
                        let flags = (fa.max(fb) << FREE_SHIFT) | poly;
                        self.packed.push(PackedNode { a, b, u: u_wide, kind, flags, rng });
                        return Some(Some(index));
                    }
                    let free_a = if fa < FREE_SAT { u32::from(fa) } else { self.free_slow(a) };
                    let free_b = if fb < FREE_SAT { u32::from(fb) } else { self.free_slow(b) };
                    let free = free_a.max(free_b);
                    let flags = (FREE_SAT << FREE_SHIFT) | poly;
                    self.packed.push(PackedNode { a, b, u: u_wide, kind, flags, rng });
                    self.record_free_bound(index, free);
                    return Some(Some(index));
                }
            }
        } else {
            return None;
        };
        let Some(index) = next_index(self.packed.len()) else {
            return Some(None);
        };
        let fa = pa.inline_free();
        let fb = pb.inline_free();
        let right_bound = pb.rng.saturating_sub(u16::from(binder));
        let rng = pa.rng.max(right_bound);
        let poly = (pa.flags | pb.flags) & FLAG_POLY;
        if fa < FREE_SAT && fb < FREE_SAT {
            let flags = (fa.max(fb) << FREE_SHIFT) | poly;
            self.packed.push(PackedNode { a, b, u, kind, flags, rng });
            return Some(Some(index));
        }
        let free_a = if fa < FREE_SAT { u32::from(fa) } else { self.free_slow(a) };
        let free_b = if fb < FREE_SAT { u32::from(fb) } else { self.free_slow(b) };
        let free = free_a.max(free_b);
        let flags = (FREE_SAT << FREE_SHIFT) | poly;
        self.packed.push(PackedNode { a, b, u, kind, flags, rng });
        self.record_free_bound(index, free);
        Some(Some(index))
    }

    /// Fast inline pack-and-push for common nodes whose metadata fits inline
    /// (inline 31-bit mask or `U_ALL` with `rng < u16::MAX`, plus inline or
    /// sorted-arena `free_bounds`) without building `Meta` or the cold 7-tuple.
    #[inline(always)]
    fn try_push_inline(&mut self, node: &Node, leaf: bool) -> Option<Option<u32>> {
        let packed = match *node {
            Node::Bound(i) if i < 31 => PackedNode {
                a: i,
                b: 0,
                u: 1u32 << i,
                kind: PackedKind::Bound,
                flags: 0,
                rng: (i + 1) as u16,
            },
            Node::Bound(i) if i < 64 => {
                let Some(index) = next_index(self.packed.len()) else {
                    return Some(None);
                };
                let Ok(wide_idx) = u32::try_from(self.wide_masks.len()) else {
                    return Some(None);
                };
                if wide_idx >= WIDE_BIT - 1 {
                    return Some(None);
                }
                self.wide_masks.push(1u64 << i);
                self.packed.push(PackedNode {
                    a: i,
                    b: 0,
                    u: WIDE_BIT | wide_idx,
                    kind: PackedKind::Bound,
                    flags: 0,
                    rng: (i + 1) as u16,
                });
                return Some(Some(index));
            }
            Node::Bound(i) if (64..u32::from(u16::MAX) - 1).contains(&i) => PackedNode {
                a: i,
                b: 0,
                u: U_ALL,
                kind: PackedKind::Bound,
                flags: 0,
                rng: (i + 1) as u16,
            },
            Node::Sort(l) => PackedNode {
                a: l,
                b: 0,
                u: 0,
                kind: PackedKind::Sort,
                flags: u8::from(leaf),
                rng: 0,
            },
            Node::Const(n, ref us) => {
                let slice = us.as_slice();
                let b = if slice.is_empty() {
                    0
                } else if slice.len() == 1 && slice[0] < WIDE_BIT {
                    WIDE_BIT | slice[0]
                } else {
                    return None;
                };
                PackedNode {
                    a: n,
                    b,
                    u: 0,
                    kind: PackedKind::Const,
                    flags: u8::from(leaf),
                    rng: 0,
                }
            }
            Node::App(a, b) => return self.push_binary_inline(PackedKind::App, false, a, b),
            Node::Lam(a, b) => return self.push_binary_inline(PackedKind::Lam, true, a, b),
            Node::Pi(a, b) => return self.push_binary_inline(PackedKind::Pi, true, a, b),
            Node::Let(t, v, b) => {
                let pt = self.packed[t as usize];
                let pv = self.packed[v as usize];
                let pb = self.packed[b as usize];
                let u = if ((pt.u | pv.u | pb.u) & WIDE_BIT) == 0 {
                    pt.u | pv.u | (pb.u >> 1)
                } else if pt.rng < u16::MAX
                    && pv.rng < u16::MAX
                    && pb.rng < u16::MAX
                    && ((pt.u & WIDE_BIT) == 0 || pt.u == U_ALL)
                    && ((pv.u & WIDE_BIT) == 0 || pv.u == U_ALL)
                    && ((pb.u & WIDE_BIT) == 0 || pb.u == U_ALL)
                {
                    U_ALL
                } else {
                    return None;
                };
                let Some(index) = next_index(self.packed.len()) else {
                    return Some(None);
                };
                let Ok(extra_idx) = u32::try_from(self.extra.len()) else {
                    return Some(None);
                };
                let ft = pt.inline_free();
                let fv = pv.inline_free();
                let fb = pb.inline_free();
                let rng = pt.rng.max(pv.rng).max(pb.rng.saturating_sub(1));
                let poly = (pt.flags | pv.flags | pb.flags) & FLAG_POLY;
                if ft < FREE_SAT && fv < FREE_SAT && fb < FREE_SAT {
                    let flags = (ft.max(fv).max(fb) << FREE_SHIFT) | poly;
                    self.extra.push([v, b]);
                    self.packed.push(PackedNode { a: t, b: extra_idx, u, kind: PackedKind::Let, flags, rng });
                    return Some(Some(index));
                }
                let free_t = if ft < FREE_SAT { u32::from(ft) } else { self.free_slow(t) };
                let free_v = if fv < FREE_SAT { u32::from(fv) } else { self.free_slow(v) };
                let free_b = if fb < FREE_SAT { u32::from(fb) } else { self.free_slow(b) };
                let free = free_t.max(free_v).max(free_b);
                let flags = (FREE_SAT << FREE_SHIFT) | poly;
                self.extra.push([v, b]);
                self.packed.push(PackedNode { a: t, b: extra_idx, u, kind: PackedKind::Let, flags, rng });
                self.record_free_bound(index, free);
                return Some(Some(index));
            }
            Node::Proj(n, i, s) => {
                let ps = self.packed[s as usize];
                if ps.rng == u16::MAX || ((ps.u & WIDE_BIT) != 0 && ps.u != U_ALL) {
                    return None;
                }
                let Some(index) = next_index(self.packed.len()) else {
                    return Some(None);
                };
                let Ok(extra_idx) = u32::try_from(self.extra.len()) else {
                    return Some(None);
                };
                self.extra.push([n, i]);
                self.packed.push(PackedNode {
                    a: s,
                    b: extra_idx,
                    u: ps.u,
                    kind: PackedKind::Proj,
                    flags: ps.flags,
                    rng: ps.rng,
                });
                if ps.inline_free() == FREE_SAT {
                    let free = self.free_slow(s);
                    self.record_free_bound(index, free);
                }
                return Some(Some(index));
            }
            _ => return None,
        };
        let Some(index) = next_index(self.packed.len()) else {
            return Some(None);
        };
        self.packed.push(packed);
        Some(Some(index))
    }

    #[cold]
    #[inline(never)]
    fn push_node_slow(&mut self, node: Node, leaf: bool) -> Option<u32> {
        let meta = self.meta_of(&node, leaf)?;
        self.pack_and_push(node, meta)
    }

    /// The node equal to `node`, appending it if there is none; `hints` is
    /// whether to look for an equal one and record it for later lookups.
    fn node(&mut self, node: Node, leaf: bool, use_hints: bool) -> Option<u32> {
        if let Node::Free(var) = &node {
            return self.free_variable(*var);
        }
        if !crate::verified_node_eq::children_before(&node, self.packed.len()) {
            return None;
        }
        let hash = if use_hints {
            crate::verified_node_eq::fingerprint(&node)
        } else {
            0
        };
        if use_hints {
            let include_base = self.base_len == 0
                || crate::verified_node_eq::children_before(&node, self.base_len);
            if let Some(index) = self.find_hinted(hash, include_base, &node, leaf) {
                return Some(index);
            }
        }
        let index = match self.try_push_inline(&node, leaf) {
            Some(res) => res?,
            None => self.push_node_slow(node, leaf)?,
        };
        if use_hints {
            self.hints.insert(hash as u32, index);
        }
        Some(index)
    }
    pub(crate) fn construct(&mut self, node: Node, levels: &Arena<crate::level_ast::Univ>) -> Option<u32> {
        if !crate::verified_leaf_scope::levels_before(&node, levels.len()) {
            return None;
        }
        let leaf = crate::verified_leaf_scope::parameters(&node, levels);
        self.node(node, leaf, true)
    }
    /// Intern a node whose universe references and leaf metadata were validated by the artifact reader.
    pub(crate) fn construct_artifact(&mut self, node: Node, polymorphic_leaf: bool) -> Option<u32> {
        self.node(node, polymorphic_leaf, true)
    }
    pub(crate) fn import(&mut self, node: Node, levels: &Arena<crate::level_ast::Univ>, use_hints: bool) -> Option<u32> {
        if !crate::verified_leaf_scope::levels_before(&node, levels.len()) {
            return None;
        }
        let leaf = crate::verified_leaf_scope::parameters(&node, levels);
        let hints = use_hints
            && matches!(
                node,
                Node::Bound(_) | Node::Sort(_) | Node::Const(..) | Node::Nat(_) | Node::Str(_)
            );
        self.node(node, leaf, hints)
    }
    pub(crate) fn freeze(&mut self) -> bool {
        let ok = self.packed.freeze()
            && self.extra.freeze()
            && self.level_args.freeze()
            && self.wide_masks.freeze()
            && self.nats.freeze()
            && self.strs.freeze();
        if !ok {
            return false;
        }
        if !self.free_tail.is_empty() {
            let start = self.free_tail_base;
            let end = self.packed.len().min(start + self.free_tail.len());
            let mut i = start;
            while i < end {
                if self.packed[i].inline_free() == FREE_SAT {
                    self.free_bounds.push([i as u32, self.free_tail[i - start]]);
                }
                i += 1;
            }
        }
        let ok = self.free_bounds.freeze()
            && self.hints.heads.freeze()
            && self.hints.previous.freeze();
        if ok {
            self.free_tail.clear();
            self.free_tail.shrink_to_fit();
            self.free_tail_base = usize::MAX;
        }
        ok
    }
    /// A private fork of this owner's frozen storage, which it counts until `retire` takes the lease back.
    pub(crate) fn fork_leased(&mut self) -> (Self, StorageLease) {
        let (packed, packed_lease) = self.packed.fork_leased();
        let (extra, extra_lease) = self.extra.fork_leased();
        let (level_args, level_args_lease) = self.level_args.fork_leased();
        let (wide_masks, wide_masks_lease) = self.wide_masks.fork_leased();
        let (nats, nats_lease) = self.nats.fork_leased();
        let (strs, strs_lease) = self.strs.fork_leased();
        let (free_bounds, free_bounds_lease) = self.free_bounds.fork_leased();
        let (hints, hints_lease) = self.hints.fork_leased();
        let fork = Self {
            packed,
            extra,
            level_args,
            wide_masks,
            nats,
            strs,
            free_bounds,
            free_tail: Vec::new(),
            free_tail_base: usize::MAX,
            hints,
            free_names: self.free_names.fork(),
            subst_cache: Cache::default(),
            abstract_cache: Cache::default(),
            block_cache: Cache::default(),
            values: Vec::new(),
            base_len: self.packed.len(),
        };
        (
            fork,
            StorageLease {
                packed: packed_lease,
                extra: extra_lease,
                level_args: level_args_lease,
                wide_masks: wide_masks_lease,
                nats: nats_lease,
                strs: strs_lease,
                free_bounds: free_bounds_lease,
                hints: hints_lease,
            },
        )
    }
    /// Retire a fork whose family is gone.
    pub(crate) fn retire(&mut self, lease: StorageLease) {
        self.packed.retire(lease.packed);
        self.extra.retire(lease.extra);
        self.level_args.retire(lease.level_args);
        self.wide_masks.retire(lease.wide_masks);
        self.nats.retire(lease.nats);
        self.strs.retire(lease.strs);
        self.free_bounds.retire(lease.free_bounds);
        self.hints.retire(lease.hints);
    }
    /// A private fork of a private fork: a member of its family.
    pub fn fork(&self) -> Self {
        Self {
            packed: self.packed.fork(),
            extra: self.extra.fork(),
            level_args: self.level_args.fork(),
            wide_masks: self.wide_masks.fork(),
            nats: self.nats.fork(),
            strs: self.strs.fork(),
            free_bounds: self.free_bounds.fork(),
            free_tail: Vec::new(),
            free_tail_base: usize::MAX,
            hints: self.hints.fork(),
            free_names: self.free_names.fork(),
            subst_cache: Cache::default(),
            abstract_cache: Cache::default(),
            block_cache: Cache::default(),
            values: Vec::new(),
            base_len: self.packed.len(),
        }
    }
    pub(crate) fn rewind(&mut self, cp: StorageCheckpoint) -> bool {
        self.subst_cache.release();
        self.abstract_cache.release();
        self.block_cache.release();
        self.values.clear();
        if !self.packed.can_truncate(cp.packed)
            || !self.extra.can_truncate(cp.extra)
            || !self.level_args.can_truncate(cp.level_args)
            || !self.wide_masks.can_truncate(cp.wide_masks)
            || !self.nats.can_truncate(cp.nats)
            || !self.strs.can_truncate(cp.strs)
            || !self.free_bounds.can_truncate(cp.free_bounds)
        {
            return false;
        }
        if self.base_len > 0 && cp.packed == self.base_len && self.packed.base_len() == self.base_len {
            self.free_tail.clear();
            self.free_tail_base = usize::MAX;
            let ok = self.packed.truncate(cp.packed)
                && self.extra.truncate(cp.extra)
                && self.level_args.truncate(cp.level_args)
                && self.wide_masks.truncate(cp.wide_masks)
                && self.nats.truncate(cp.nats)
                && self.strs.truncate(cp.strs)
                && self.free_bounds.truncate(cp.free_bounds);
            debug_assert!(ok);
            self.hints.heads.clear_local();
            self.hints.previous.clear_local();
            self.free_names.retain_below(cp.packed);
            return ok;
        }
        // Unlink hints newest-first BEFORE truncating side arenas so
        // `fingerprint_packed(id)` still sees valid side-pool entries.
        let mut id = self.packed.len();
        while id > cp.packed {
            id -= 1;
            let hash = self.fingerprint_packed(id as u32);
            if !self.hints.pop(hash as u32, id as u32) {
                return false;
            }
        }
        if cp.packed <= self.free_tail_base {
            self.free_tail.clear();
            self.free_tail_base = usize::MAX;
        } else {
            self.free_tail.truncate(cp.packed - self.free_tail_base);
        }
        let ok = self.packed.truncate(cp.packed)
            && self.extra.truncate(cp.extra)
            && self.level_args.truncate(cp.level_args)
            && self.wide_masks.truncate(cp.wide_masks)
            && self.nats.truncate(cp.nats)
            && self.strs.truncate(cp.strs)
            && self.free_bounds.truncate(cp.free_bounds);
        debug_assert!(ok);
        self.free_names.retain_below(cp.packed);
        ok
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_node_is_sixteen_bytes() {
        assert_eq!(std::mem::size_of::<PackedNode>(), 16);
    }

    #[test]
    fn rewind_hint_removal_rejects_an_exposed_base_entry() {
        let mut hints = TermHints::default();
        hints.insert(42, 1);
        let (frozen, lease) = hints.fork_leased();
        hints.insert(42, 2);

        assert!(hints.pop(42, 2));
        assert!(!hints.pop(42, 1));
        assert_eq!(frozen.heads.get(&42), Some(&1));
        drop(frozen);
        hints.retire(lease);
    }

    #[test]
    fn rewind_hint_removal_clears_an_owned_base_and_tail_binding() {
        let mut hints = TermHints::default();
        hints.insert(42, 1);
        let (frozen, lease) = hints.fork_leased();
        hints.insert(42, 2);
        drop(frozen);
        hints.retire(lease);

        assert!(hints.pop(42, 2));
        assert!(hints.pop(42, 1));
        assert!(hints.heads.get(&42).is_none());
    }

    /// The routing a lease changes: an owner whose fork has already gone, but whose lease is not yet retired, sends an
    /// eligible insert to the tail, where an unleased owner writes its base; the lookup is the same, and after the
    /// retirement and a freeze the base is written again.
    #[test]
    fn a_gone_but_unretired_fork_routes_inserts_to_the_tail() {
        let mut hints = TermHints::default();
        hints.insert(1, 10);
        let (fork, lease) = hints.fork_leased();
        drop(fork);
        hints.insert(2, 20);
        assert_eq!(hints.heads.get_local(&2), Some(&20));
        assert_eq!(hints.heads.get(&2), Some(&20));
        hints.retire(lease);
        assert!(hints.heads.freeze() && hints.previous.freeze());
        hints.insert(3, 30);
        assert_eq!(hints.heads.get_local(&3), None);
        assert_eq!(hints.heads.get(&3), Some(&30));
    }

    #[test]
    fn compact_metadata_preserves_large_bounds_and_conservative_masks() {
        assert_eq!(std::mem::size_of::<Meta>(), 16);
        for (bound, mask, expected) in [
            (0, 0, KeySupport::Closed),
            (0, ALL_VARIABLES, KeySupport::Closed),
            (5, 0b10010, KeySupport::Masked),
            (64, u64::MAX, KeySupport::Sparse),
            (1, ALL_VARIABLES, KeySupport::Sparse),
            (65_534, ALL_VARIABLES, KeySupport::Sparse),
            (65_535, ALL_VARIABLES, KeySupport::Sparse),
            (u64::from(u32::MAX) + 1, ALL_VARIABLES, KeySupport::Sparse),
        ] {
            let meta = Meta::new(bound, mask, u32::MAX, true);
            assert_eq!(meta.key_support().0, expected);
            if expected == KeySupport::Masked {
                assert_eq!(meta.key_support().1, mask);
            }
            assert_eq!(
                (meta.loose(), meta.mask(), meta.free, meta.polymorphic),
                (bound, mask, u32::MAX, true),
            );
        }
    }

    #[test]
    fn binder_lowers_wide_bound_into_short_range() {
        let domain = Meta::default();
        let wide = Meta::new(u64::from(u16::MAX), ALL_VARIABLES, 7, true);
        let body = domain.combine(wide, true, wide.free);
        assert_eq!(body.short_bound(), u16::MAX - 1);
        assert_eq!(body.loose(), u64::from(u16::MAX - 1));
        assert_eq!(body.mask(), ALL_VARIABLES);
        assert_eq!(body.key_support().0, KeySupport::Sparse);
        assert_eq!((body.free, body.polymorphic), (7, true));
    }

    #[test]
    fn same_node_with_different_parameter_flags_keeps_newest_eligible_id() {
        let mut store = Storage::default();
        let first = store.node(Node::Sort(0), false, true).unwrap();
        let checkpoint = store.checkpoint();
        let second = store.node(Node::Sort(0), true, true).unwrap();
        assert_ne!(first, second);
        assert_eq!(store.node(Node::Sort(0), false, true), Some(second));
        assert!(store.freeze());
        assert!(store.rewind(checkpoint));
        assert_eq!(store.node(Node::Sort(0), false, true), Some(first));
        assert_eq!(store.node(Node::Sort(0), true, true), Some(second));
    }

    #[test]
    fn packed_roundtrip_covers_all_meta_regimes_const_levels_and_free_boundaries() {
        let mut store = Storage::default();
        let base = store.pack_and_push(Node::Sort(0), Meta::default()).unwrap();

        let nodes = vec![
            Node::Bound(0),
            Node::Bound(63),
            Node::Bound(u32::MAX),
            Node::Free(0),
            Node::Free(61),
            Node::Free(62),
            Node::Free(63),
            Node::Free(1000),
            Node::Sort(0),
            Node::Sort(u32::MAX),
            Node::Const(7, UniverseArgs::new(vec![])),
            Node::Const(7, UniverseArgs::new(vec![0])),
            Node::Const(7, UniverseArgs::new(vec![WIDE_BIT - 1])),
            Node::Const(7, UniverseArgs::new(vec![WIDE_BIT])),
            Node::Const(7, UniverseArgs::new(vec![1, 2, 3, 4, 5])),
            Node::App(base, base),
            Node::Lam(base, base),
            Node::Pi(base, base),
            Node::Let(base, base, base),
            Node::Proj(42, 3, base),
            Node::Nat(Arc::new(BigUint::from(0u32))),
            Node::Nat(Arc::new(BigUint::from(1u32) << 128)),
            Node::Str(Arc::new(String::new())),
            Node::Str(Arc::new("packed-utf8-λ".into())),
        ];
        for n in &nodes {
            let id = store.pack_and_push(n.clone(), Meta::default()).unwrap();
            assert_eq!(store.unpack(id), *n);
            assert_eq!(store.unpack_uncached(id), *n);
            assert!(store.same_node(id, n));
            assert_eq!(store.fingerprint_packed(id), crate::verified_node_eq::fingerprint(n));
        }

        // All 4 Meta regimes + free boundary values (0, 1, 62, 63, 64, u32::MAX).
        let metas = [
            Meta::new(0, 0, 0, false),
            Meta::new(0, ALL_VARIABLES, 0, true), // rng == 0 && mask == ALL_VARIABLES
            Meta::new(1, 1, 1, false),
            Meta::new(31, 1 << 30, 62, true),
            Meta::new(32, 1u64 << 31, 63, false), // wide mask + first saturated free
            Meta::new(64, (1u64 << 0) | (1u64 << 63), 64, true),
            Meta::new(100, ALL_VARIABLES, 1000, false),
            Meta::new(u64::from(u16::MAX) - 1, ALL_VARIABLES, u32::MAX, true),
            Meta::new(u64::from(u16::MAX), ALL_VARIABLES, 0, false),
            Meta::new(u64::from(u32::MAX) + 1, ALL_VARIABLES, 63, true),
        ];
        for m in metas {
            let id = store.pack_and_push(Node::Sort(0), m).unwrap();
            let got = store.meta_at(id);
            assert_eq!(got, m);
            assert_eq!(got.key_support(), m.key_support());
            assert_eq!(got.loose(), m.loose());
            assert_eq!(got.mask(), m.mask());
            assert_eq!(store.free_at(id), m.free);
            assert_eq!(store.has_free_at(id), m.free != 0);
            assert_eq!(store.polymorphic_at(id), m.polymorphic);
            assert_eq!(store.short_bound_at(id), m.short_bound());
        }

        // Rewind removes side-arena entries and saturated free_bounds cleanly; reuse at same id works.
        let cp = store.checkpoint();
        let sat = store.pack_and_push(
            Node::Let(base, base, base),
            Meta::new(u64::from(u16::MAX) + 5, ALL_VARIABLES, 500, true),
        ).unwrap();
        let _multi = store.pack_and_push(
            Node::Const(9, UniverseArgs::new(vec![10, 20, 30])),
            Meta::new(40, 1u64 << 35, 63, false),
        ).unwrap();
        let _nat = store.pack_and_push(Node::Nat(Arc::new(BigUint::from(99u32))), Meta::default()).unwrap();
        let _str = store.pack_and_push(Node::Str(Arc::new("tmp".into())), Meta::default()).unwrap();
        assert!(store.rewind(cp));
        assert_eq!(store.checkpoint(), cp);
        assert!(store.free_bound_lookup(sat).is_none());

        // Reuse `sat` slot with a different saturated free value and with free == 0.
        let reused_sat = store.pack_and_push(Node::Sort(1), Meta::new(0, 0, 777, false)).unwrap();
        assert_eq!(reused_sat, sat);
        assert_eq!(store.free_at(reused_sat), 777);
        assert!(store.rewind(cp));
        let reused_zero = store.pack_and_push(Node::Sort(2), Meta::default()).unwrap();
        assert_eq!(reused_zero, sat);
        assert_eq!(store.free_at(reused_zero), 0);
        assert!(!store.has_free_at(reused_zero));
    }
}
