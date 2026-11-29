//! The environment: constants with their kernel data, the store holding
//! their terms, and the snapshot that maps it from disk.
use crate::expr::{self, Base, Expr, Exprs, Info, KVal, Node};
use crate::level::{LNode, Level, LevelStore, Levels};
use crate::name::{MapPrefix, MapVec, Name, Names};
use num_bigint::BigUint;
use std::path::Path;
use std::sync::{Arc, OnceLock};
use std::sync::atomic::{AtomicPtr, Ordering};
mod index;

/// The environment in which an inductive declaration installs the kernel's generated nested recursors.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NestedRecursors {
    Elaborator,
    Kernel,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[derive(Clone, Debug)]
pub struct RecRule {
    pub ctor: Name,
    pub nfields: u32,
    pub rhs: Expr,
}

/// The mutual block of a definition, theorem or opaque constant (Lean's `all`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Block {
    /// The constant alone: `all = [name]`.
    Alone,
    /// The names of the block in order, the constant's among them; more than one.
    Mutual(Vec<Name>),
}

impl Block {
    /// The block `all` of the constant `name`.
    pub fn of(name: Name, all: Vec<Name>) -> Block {
        if all.len() == 1 && all[0] == name { Block::Alone } else { Block::Mutual(all) }
    }
}

#[derive(Clone, Debug)]
pub enum Kind {
    Axiom,
    /// `partial`: Lean's `DefinitionSafety.partial` (the constant is then not `unsafe_`).
    Def { value: Expr, hints: Hints, all: Block, partial: bool },
    Thm { value: Expr, all: Block },
    Opaque { value: Expr, all: Block },
    /// 0 type, 1 ctor, 2 lift, 3 ind
    Quot(u8),
    Induct { nparams: u32, nindices: u32, all: Vec<Name>, ctors: Vec<Name>, is_rec: bool, reflexive: bool, nnested: u32 },
    Ctor { induct: Name, cidx: u32, nparams: u32, nfields: u32 },
    Rec { all: Vec<Name>, nparams: u32, nindices: u32, nmotives: u32, nminors: u32, rules: Vec<RecRule>, k: bool },
}

#[derive(Clone, Debug)]
pub struct Const {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub kind: Kind,
    pub unsafe_: bool,
}

impl Const {
    pub fn value(&self) -> Option<Expr> {
        match self.kind {
            Kind::Def { value, .. } | Kind::Thm { value, .. } | Kind::Opaque { value, .. } => Some(value),
            _ => None,
        }
    }
    /// Lean's `ConstantInfo.all`.
    pub fn all(&self) -> &[Name] {
        match &self.kind {
            Kind::Def { all: Block::Mutual(all), .. } | Kind::Thm { all: Block::Mutual(all), .. } | Kind::Opaque { all: Block::Mutual(all), .. } => all,
            Kind::Induct { all, .. } => all,
            _ => std::slice::from_ref(&self.name),
        }
    }
    pub fn height(&self) -> u32 {
        match self.kind {
            Kind::Def { hints: Hints::Regular(h), .. } => h,
            Kind::Def { hints: Hints::Abbrev, .. } => u32::MAX,
            _ => 0,
        }
    }

    /// The axiom view of a declaration whose value is hidden by `Lean.addDeclCore`.
    pub(crate) fn exported_axiom(&self) -> Self {
        let unsafe_ = match self.kind {
            Kind::Thm { .. } => false,
            Kind::Def { partial, .. } => self.unsafe_ || partial,
            _ => self.unsafe_,
        };
        Self { name: self.name, lparams: self.lparams.clone(), ty: self.ty, kind: Kind::Axiom, unsafe_ }
    }
}

/// Terms, levels and names, shared by the whole elaborator.
pub struct Store {
    pub names: Names,
    pub lv: LevelStore,
    pub ex: Exprs,
    /// Reusable traversal caches.
    pub pool: MapPool,
    /// Free variables that stand for an older one (the root): Lean declared the same ID again with another type
    /// (`replaceLocalDeclDefEq`), so abstracting either abstracts both.
    pub fvar_alias: rustc_hash::FxHashMap<u32, u32>,
}

impl Store {
    /// The free variable `x` stands for (itself unless it is an alias).
    #[inline]
    pub fn fvar_root(&self, x: u32) -> u32 {
        self.fvar_alias.get(&x).copied().unwrap_or(x)
    }
    #[inline]
    pub fn same_fvar(&self, x: u32, y: u32) -> bool {
        x == y || !self.fvar_alias.is_empty() && self.fvar_root(x) == self.fvar_root(y)
    }

    /// The position in `xs` of the last free variable `x` is or stands for.
    #[inline]
    pub fn fvar_pos(&self, xs: &[u32], x: u32) -> Option<usize> {
        if self.fvar_alias.is_empty() {
            return xs.iter().rposition(|&y| y == x);
        }
        let r = self.fvar_root(x);
        xs.iter().rposition(|&y| self.fvar_root(y) == r)
    }
    /// A store with no names, levels or terms beyond the ones every store has.
    pub fn empty() -> Store {
        let ex = crate::expr::Exprs::new(crate::expr::Base::default(), Vec::new(), Vec::new(), Vec::new());
        Store { names: crate::name::Names::new(), lv: crate::level::LevelStore::new(), ex, pool: Default::default(), fvar_alias: Default::default() }
    }
}

/// Traversal caches handed out to term traversals, so that each traversal neither allocates nor clears one.
#[derive(Default)]
pub struct MapPool {
    free: Vec<Box<TCache>>,
}

impl MapPool {
    pub fn take(&mut self) -> Box<TCache> {
        let mut c = self.free.pop().unwrap_or_else(TCache::new);
        c.begin();
        c
    }
    pub fn give(&mut self, c: Box<TCache>) {
        self.free.push(c);
    }
}

const TCACHE_BITS: u32 = 18;

/// A direct-mapped memo from a term and a caller-supplied key to a term. The key identifies the binder offset
/// during a traversal or the receiving context during free-variable translation. A generation invalidates old
/// entries, and a collision replaces the old entry.
pub struct TCache {
    slots: Box<[(u64, u32, u32); 1 << TCACHE_BITS]>,
    generation: u32,
    /// Level lists already substituted in this traversal (universe instantiation).
    pub lists: Vec<(u32, u32)>,
}

impl TCache {
    fn new() -> Box<TCache> {
        Box::new(TCache { slots: vec![(0, 0, 0); 1 << TCACHE_BITS].into_boxed_slice().try_into().unwrap(), generation: 0, lists: Vec::new() })
    }
    fn begin(&mut self) {
        self.lists.clear();
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill((0, 0, 0));
            self.generation = 1;
        }
    }
    #[inline]
    fn slot(key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - TCACHE_BITS)) as usize
    }
    #[inline]
    pub fn get(&self, e: Expr, off: u32) -> Option<Expr> {
        let key = (e.0 as u64) | (off as u64) << 32;
        let (k, v, g) = self.slots[Self::slot(key)];
        (g == self.generation && k == key).then_some(Expr(v))
    }
    #[inline]
    pub fn put(&mut self, e: Expr, off: u32, r: Expr) {
        let key = (e.0 as u64) | (off as u64) << 32;
        self.slots[Self::slot(key)] = (key, r.0, self.generation);
    }
}

/// A function defined by well-founded recursion as Lean's `WF.EqnInfo` records it, for its equation lemmas: the
/// definition after `cleanPreDef` (`ty`, `value`, with recursive calls to the clique's functions), the clique, the
/// non-recursive definition, and the fixed parameters (their number, each function's map from its parameters to
/// them, the dependencies among them); with the module that defined it.
#[derive(Clone, Debug)]
pub struct WfEqnInfo {
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub decl_names: Vec<Name>,
    pub non_rec: Name,
    pub num_fixed: u32,
    pub perms: Vec<Vec<Option<u32>>>,
    pub rev_deps: Vec<Vec<Vec<u32>>>,
    pub module: u32,
}

/// The pre-definition registered by `Structural.eqnInfoExt`, before smart unfolding removes unused lets.
#[derive(Clone, Debug)]
pub struct StructuralEqnInfo {
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub decl_names: Vec<Name>,
    pub rec_arg_pos: u32,
    pub num_fixed: u32,
    pub perms: Vec<Vec<Option<u32>>>,
    pub rev_deps: Vec<Vec<Vec<u32>>>,
    pub module: u32,
}

/// The constant records of the snapshot in `dir`, after its format word.
fn const_records(dir: &Path) -> &'static [u8] {
    let path = dir.join("consts.bin");
    let bytes = map(&path);
    let format = bytes.get(..4).map(|w| u32::from_le_bytes(w.try_into().unwrap()));
    assert!(format == Some(crate::info::CONSTS_FORMAT), "{} has constant records of another layout than this elaborator's; rebuild the snapshot (build-env from a fresh directory)", path.display());
    &bytes[4..]
}

/// Snapshot declarations retain their wire representation until a caller needs their kernel data.
#[derive(Default)]
struct ImportedConstants {
    bytes: &'static [u8],
    starts: Vec<usize>,
    decoded: Box<[AtomicPtr<Const>]>,
}

impl ImportedConstants {
    fn read(bytes: &'static [u8]) -> Self {
        let mut starts = Vec::new();
        let mut r = R(bytes, 0);
        while !r.done() {
            starts.push(r.1);
            read_const::<false>(&mut r);
        }
        let decoded = (0..starts.len()).map(|_| AtomicPtr::new(std::ptr::null_mut())).collect();
        Self { bytes, starts, decoded }
    }

    fn get(&self, i: usize) -> &Const {
        let slot = &self.decoded[i];
        let mut ptr = slot.load(Ordering::Acquire);
        if ptr.is_null() {
            ptr = self.decode(i, slot);
        }
        // SAFETY: slots publish a fully decoded constant and keep it alive for this cache's lifetime.
        unsafe { &*ptr }
    }

    #[cold]
    fn decode(&self, i: usize, slot: &AtomicPtr<Const>) -> *mut Const {
        let decoded = Box::into_raw(Box::new(read_const::<true>(&mut R(self.bytes, self.starts[i]))));
        match slot.compare_exchange(std::ptr::null_mut(), decoded, Ordering::Release, Ordering::Acquire) {
            Ok(_) => decoded,
            Err(published) => {
                // SAFETY: this decoding was never published and the allocation belongs to this call.
                drop(unsafe { Box::from_raw(decoded) });
                published
            }
        }
    }
}

impl Drop for ImportedConstants {
    fn drop(&mut self) {
        for slot in self.decoded.iter_mut() {
            let ptr = *slot.get_mut();
            if !ptr.is_null() {
                // SAFETY: the cache owns every published allocation and its final owner is releasing it.
                drop(unsafe { Box::from_raw(ptr) });
            }
        }
    }
}

/// The constant index's writes that take it from revision `from` to revision `to`: each name with the value written and
/// the value it replaces, in order. The revision log only grows, so the writes of a pair of revisions never change.
#[derive(Clone)]
pub(crate) struct Walk {
    from: usize,
    to: usize,
    steps: std::rc::Rc<[(Name, u32, u32)]>,
}

const CONSTANT_CHUNK: usize = 256;

#[derive(Clone, Default)]
struct ConstantPrefix {
    chunks: Arc<Vec<Arc<[OnceLock<Const>]>>>,
    len: usize,
}

impl ConstantPrefix {
    #[inline]
    fn at(&self, index: usize) -> &Const {
        assert!(index < self.len, "constant outside the published prefix");
        self.chunks[index / CONSTANT_CHUNK][index % CONSTANT_CHUNK].get().expect("published constant")
    }
}

#[derive(Default)]
struct LocalConstants(ConstantPrefix);

impl LocalConstants {
    fn push(&mut self, constant: Const) {
        let index = self.0.len;
        if index % CONSTANT_CHUNK == 0 {
            let chunk = (0..CONSTANT_CHUNK).map(|_| OnceLock::new()).collect::<Vec<_>>();
            Arc::make_mut(&mut self.0.chunks).push(chunk.into());
        }
        self.0.chunks[index / CONSTANT_CHUNK][index % CONSTANT_CHUNK]
            .set(constant).expect("a new constant position");
        self.0.len += 1;
    }

    fn len(&self) -> usize { self.0.len }

    fn iter(&self) -> impl Iterator<Item = &Const> {
        (0..self.len()).map(|i| self.0.at(i))
    }
}

impl FromIterator<Const> for LocalConstants {
    fn from_iter<T: IntoIterator<Item = Const>>(constants: T) -> Self {
        let mut out = Self::default();
        for constant in constants { out.push(constant); }
        out
    }
}

#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
#[repr(C)]
struct ConstantRevision {
    parent: usize,
    depth: usize,
    name: Name,
    old: u32,
    value: u32,
    padding: u32,
}

enum IndexBase {
    File(std::fs::File),
    Constants(usize),
}

/// Declaration records and name visibility at one environment boundary.
pub(crate) struct PublishedConstants {
    imported: Arc<ImportedConstants>,
    local: ConstantPrefix,
    base: Arc<IndexBase>,
    revisions: MapPrefix<ConstantRevision>,
    revision: usize,
}

/// The reader's name index replays the writer's changes from the same initial snapshot.
pub(crate) struct ConstantReader {
    base: Arc<IndexBase>,
    index: MapVec<u32>,
    revisions: MapPrefix<ConstantRevision>,
    revision: usize,
}

impl ConstantReader {
    pub(crate) fn select(&mut self, view: &PublishedConstants) {
        assert!(Arc::ptr_eq(&self.base, &view.base), "a constant reader belongs to one environment");
        if view.revisions.as_slice().len() > self.revisions.as_slice().len() {
            self.revisions = view.revisions.clone();
        }
        let walk = constant_walk(self.revisions.as_slice(), self.revision, view.revision);
        for &(name, value, _) in walk.steps.iter() {
            Self::write(&mut self.index, name, value);
        }
        self.revision = view.revision;
    }

    pub(crate) fn find(&self, name: Name) -> Option<usize> {
        let position = *self.index.as_slice().get(name.0 as usize)?;
        (position != u32::MAX).then_some(position as usize)
    }

    fn write(index: &mut MapVec<u32>, name: Name, value: u32) {
        let position = name.0 as usize;
        while index.len() <= position { index.push(u32::MAX); }
        index.set(position, value);
    }
}

impl PublishedConstants {
    pub(crate) fn reader(&self) -> ConstantReader {
        let index = match self.base.as_ref() {
            IndexBase::File(file) => MapVec::from_file(file),
            IndexBase::Constants(count) => {
                let mut index = MapVec::default();
                for position in 0..*count {
                    ConstantReader::write(&mut index, self.local.at(position).name, position as u32);
                }
                index
            }
        };
        let mut reader = ConstantReader {
            base: self.base.clone(), index, revisions: self.revisions.clone(), revision: 0,
        };
        reader.select(self);
        reader
    }

    pub(crate) fn at(&self, index: usize) -> Option<&Const> {
        let imported = self.imported.starts.len();
        if index < imported { return Some(self.imported.get(index)); }
        let local = index - imported;
        (local < self.local.len).then(|| self.local.at(local))
    }
}

pub struct Env {
    imported: Arc<ImportedConstants>,
    consts: LocalConstants,
    /// The constant of each name id, `u32::MAX` for names without one: the snapshot's, mapped, then those
    /// [`Env::push`] adds.
    index: MapVec<u32>,
    index_base: Arc<IndexBase>,
    /// The functions defined by well-founded recursion, outside the constant index.
    pub wf: crate::shared::Shared<rustc_hash::FxHashMap<Name, WfEqnInfo>>,
    pub structural: crate::shared::Shared<rustc_hash::FxHashMap<Name, StructuralEqnInfo>>,
    revisions: MapVec<ConstantRevision>,
    revision: usize,
    /// The latest walk [`Env::enter`] took, which the next entry with the same revisions takes again.
    last_walk: Option<Walk>,
    /// Every constant of a name that modules outside each other's import closures both define (Lean allows that),
    /// in the order they were added; the index has the one the current module sees.
    repeated: rustc_hash::FxHashMap<Name, Vec<u32>>,
    /// Local installations kept by the kernel but absent from the declaring module's elaboration environment.
    kernel_only: rustc_hash::FxHashSet<usize>,
}

impl Env {
    pub fn new(consts: Vec<Const>) -> Env {
        let len = consts.iter().map(|c| c.name.0 as usize + 1).max().unwrap_or(0);
        let mut index = crate::name::MapVec::default();
        for _ in 0..len {
            index.push(u32::MAX);
        }
        let mut repeated: rustc_hash::FxHashMap<Name, Vec<u32>> = Default::default();
        for (i, c) in consts.iter().enumerate() {
            let old = index[c.name.0 as usize];
            if old != u32::MAX {
                repeated.entry(c.name).or_insert_with(|| vec![old]).push(i as u32);
            }
            index.set(c.name.0 as usize, i as u32);
        }
        let index_base = Arc::new(IndexBase::Constants(consts.len()));
        Env { imported: Arc::default(), consts: consts.into_iter().collect(), index, index_base, wf: Default::default(),
            structural: Default::default(), revisions: MapVec::default(), revision: 0, last_walk: None, repeated,
            kernel_only: Default::default() }
    }

    pub(crate) fn mark_kernel_only(&mut self, i: usize) {
        self.kernel_only.insert(i);
    }

    pub(crate) fn is_kernel_only(&self, i: usize) -> bool {
        self.has_kernel_only() && self.kernel_only.contains(&i)
    }

    pub(crate) fn has_kernel_only(&self) -> bool {
        !self.kernel_only.is_empty()
    }

    /// Add a constant, after the environment's; its terms must outlive the declaration (persisted). Its
    /// position among the constants is returned.
    pub fn push(&mut self, c: Const) -> usize {
        let (i, n) = (self.len(), c.name.0 as usize);
        while self.index.len() <= n {
            self.index.push(u32::MAX);
        }
        assert!(self.index[n] == u32::MAX, "a second constant of one name");
        self.revise(c.name, i as u32);
        self.consts.push(c);
        i
    }
    /// Add a constant whose name a constant the current module does not see already has: both are kept, and the
    /// index has the new one ([`Env::point`] selects another).
    pub fn push_repeated(&mut self, c: Const) -> usize {
        let i = self.len();
        let old = self.index_of(c.name).expect("a constant of the name") as u32;
        self.repeated.entry(c.name).or_insert_with(|| vec![old]).push(i as u32);
        self.revise(c.name, i as u32);
        self.consts.push(c);
        i
    }
    /// How many constants the snapshot has (the dependencies', the kernel's base).
    pub fn imported_len(&self) -> usize {
        self.imported.starts.len()
    }
    /// Whether more than one constant has name `n`.
    pub fn is_repeated(&self, n: Name) -> bool {
        self.repeated.contains_key(&n)
    }
    /// The positions of the constants named `n` when more than one constant has it.
    pub fn copies(&self, n: Name) -> Option<&[u32]> {
        self.repeated.get(&n).map(Vec::as_slice)
    }
    /// The names more than one constant has, with those constants' positions.
    pub fn repeated(&self) -> impl Iterator<Item = (Name, &[u32])> {
        self.repeated.iter().map(|(&n, is)| (n, is.as_slice()))
    }
    /// The constants of name `n` that `keep` keeps stay the ones the name has besides the indexed one (`repeated`).
    pub fn unlist(&mut self, n: Name, keep: impl Fn(usize) -> bool) {
        if let Some(is) = self.repeated.get_mut(&n) {
            is.retain(|&i| keep(i as usize));
            if is.len() < 2 { self.repeated.remove(&n); }
        }
    }
    /// Make the `i`-th constant the one of its name.
    pub fn point(&mut self, i: usize) {
        let n = self.name_at(i);
        if self.index_of(n) != Some(i) {
            self.revise(n, i as u32);
        }
    }
    pub fn len(&self) -> usize {
        self.imported.starts.len() + self.consts.len()
    }
    #[inline]
    pub fn at(&self, i: usize) -> &Const {
        let count = self.imported.starts.len();
        if i < count { self.imported.get(i) } else { self.consts.0.at(i - count) }
    }
    pub fn name_at(&self, i: usize) -> Name {
        match self.imported.starts.get(i) {
            Some(&start) => Name(R(self.imported.bytes, start).u32()),
            None => self.consts.0.at(i - self.imported.starts.len()).name,
        }
    }
    pub(crate) fn publish(&self) -> PublishedConstants {
        // SAFETY: the journal only appends. Selecting a branch changes the current index and cursor.
        let revisions = unsafe { self.revisions.publish_prefix(self.revisions.len()) };
        PublishedConstants { imported: self.imported.clone(), local: self.consts.0.clone(),
            base: self.index_base.clone(), revisions, revision: self.revision }
    }

    /// The constants from the `i`-th on, in the order they were added.
    pub fn since(&self, i: usize) -> impl ExactSizeIterator<Item = &Const> {
        assert!(i <= self.len());
        (i..self.len()).map(|j| self.at(j))
    }
    /// Drop the constant named `n` from the index: `get` no longer finds it, and a constant of its name may be added.
    pub fn forget(&mut self, n: Name) {
        self.revise(n, u32::MAX);
    }
    fn revise(&mut self, n: Name, value: u32) {
        let old = self.index[n.0 as usize];
        let parent = self.revision;
        let depth = constant_depth(self.revisions.as_slice(), parent) + 1;
        self.revisions.push(ConstantRevision { parent, depth, name: n, old, value, padding: 0 });
        self.revision = self.revisions.len();
        self.index.set(n.0 as usize, value);
    }
    /// The constant index's persistent branch. Constants themselves remain immutable in the store.
    pub(crate) fn revision(&self) -> usize { self.revision }
    /// Names whose selected installation may have left since `previous`. Appending a new name keeps
    /// every earlier installation selected.
    pub(crate) fn unselected_since(&self, mut previous: usize) -> Vec<Name> {
        let mut current = self.revision;
        let revisions = self.revisions.as_slice();
        let mut names = Vec::new();
        while previous != current {
            if constant_depth(revisions, previous) >= constant_depth(revisions, current) {
                let ConstantRevision { parent, name, value, .. } = revisions[previous - 1];
                if value != u32::MAX {
                    names.push(name);
                }
                previous = parent;
            } else {
                let ConstantRevision { parent, name, old, .. } = revisions[current - 1];
                if old != u32::MAX {
                    names.push(name);
                }
                current = parent;
            }
        }
        names
    }

    /// Select an earlier branch, retaining both branches for declaration-time realization environments.
    pub(crate) fn select(&mut self, mut target: usize) {
        let mut forward = Vec::new();
        let revisions = self.revisions.as_slice();
        while self.revision != target {
            if constant_depth(revisions, self.revision) >= constant_depth(revisions, target) {
                let ConstantRevision { parent, name, old, .. } = revisions[self.revision - 1];
                self.index.set(name.0 as usize, old);
                self.revision = parent;
            } else {
                forward.push(target);
                target = revisions[target - 1].parent;
            }
        }
        for v in forward.into_iter().rev() {
            let ConstantRevision { name, value, .. } = revisions[v - 1];
            self.index.set(name.0 as usize, value);
            self.revision = v;
        }
    }
    /// Select revision `target` for a computation that [`Env::leave`]s it again, sharing the walk with the latest
    /// entry between the same revisions.
    pub(crate) fn enter(&mut self, target: usize) -> Walk {
        let walk = match &self.last_walk {
            Some(w) if w.from == self.revision && w.to == target => w.clone(),
            _ => {
                let w = self.walk(target);
                self.last_walk = Some(w.clone());
                w
            }
        };
        for &(n, value, _) in walk.steps.iter() {
            self.index.set(n.0 as usize, value);
        }
        self.revision = target;
        walk
    }
    /// Return from the revision `walk` entered, and the revisions made on top of it, to the one it was entered from.
    pub(crate) fn leave(&mut self, walk: &Walk) {
        self.select(walk.to);
        for &(n, _, old) in walk.steps.iter().rev() {
            self.index.set(n.0 as usize, old);
        }
        self.revision = walk.from;
    }
    /// The writes `select(target)` makes from the current revision.
    fn walk(&self, target: usize) -> Walk {
        constant_walk(self.revisions.as_slice(), self.revision, target)
    }
    #[inline]
    pub fn get(&self, n: Name) -> Option<&Const> {
        self.get_indexed(n).map(|(_, c)| c)
    }
    /// The constant named `n` with its position among the environment's constants.
    #[inline]
    pub fn get_indexed(&self, n: Name) -> Option<(usize, &Const)> {
        let i = self.index_of(n)?;
        Some((i, self.at(i)))
    }
    #[inline]
    pub fn index_of(&self, n: Name) -> Option<usize> {
        let i = *self.index.as_slice().get(n.0 as usize)?;
        (i != u32::MAX).then_some(i as usize)
    }
}

fn constant_depth(revisions: &[ConstantRevision], revision: usize) -> usize {
    if revision == 0 { 0 } else { revisions[revision - 1].depth }
}

fn constant_walk(revisions: &[ConstantRevision], from: usize, to: usize) -> Walk {
    let (mut at, mut target) = (from, to);
    let (mut back, mut forward) = (Vec::new(), Vec::new());
    while at != target {
        if constant_depth(revisions, at) >= constant_depth(revisions, target) {
            let ConstantRevision { parent, name, old, value, .. } = revisions[at - 1];
            back.push((name, old, value));
            at = parent;
        } else {
            let ConstantRevision { parent, name, old, value, .. } = revisions[target - 1];
            forward.push((name, value, old));
            target = parent;
        }
    }
    back.extend(forward.into_iter().rev());
    Walk { from, to, steps: back.into() }
}

// Snapshot format: little-endian u32 streams.

/// The metadata maps `env.bin` ends with.
fn read_kvs(r: &mut R<'_>) -> Vec<Box<[(Name, KVal)]>> {
    (0..r.u32())
        .map(|_| {
            (0..r.u32())
                .map(|_| {
                    let k = Name(r.u32());
                    let v = match r.u32() {
                        0 => KVal::Str(std::str::from_utf8(r.bytes()).expect("UTF-8").into()),
                        1 => KVal::Bool(r.u32() != 0),
                        2 => KVal::Name(Name(r.u32())),
                        3 => KVal::Nat(BigUint::from_bytes_le(r.bytes())),
                        4 => KVal::Int(num_bigint::BigInt::from_signed_bytes_le(r.bytes())),
                        5 => KVal::Syntax(bincode::deserialize(r.bytes()).expect("snapshot syntax")),
                        _ => panic!("unknown metadata value"),
                    };
                    (k, v)
                })
                .collect()
        })
        .collect()
}

struct W(Vec<u8>);
impl W {
    fn u32(&mut self, x: u32) {
        self.0.extend_from_slice(&x.to_le_bytes());
    }
    fn bytes(&mut self, b: &[u8]) {
        self.u32(b.len() as u32);
        self.0.extend_from_slice(b);
    }
    fn names(&mut self, ns: &[Name]) {
        self.u32(ns.len() as u32);
        for n in ns {
            self.u32(n.0);
        }
    }
    /// A block's names, none for a constant alone.
    fn block(&mut self, b: &Block) {
        match b {
            Block::Alone => self.u32(0),
            Block::Mutual(all) => self.names(all),
        }
    }
}

struct R<'a>(&'a [u8], usize);
impl R<'_> {
    fn u32(&mut self) -> u32 {
        let x = u32::from_le_bytes(self.0[self.1..self.1 + 4].try_into().unwrap());
        self.1 += 4;
        x
    }
    fn bytes(&mut self) -> &[u8] {
        let n = self.u32() as usize;
        let b = &self.0[self.1..self.1 + n];
        self.1 += n;
        b
    }
    fn names(&mut self) -> Vec<Name> {
        let n = self.u32();
        (0..n).map(|_| Name(self.u32())).collect()
    }
    fn done(&self) -> bool {
        self.1 >= self.0.len()
    }
}

/// The snapshot's structural pre-definitions and fixed-parameter correspondence.
fn write_structural(dir: &Path, infos: &rustc_hash::FxHashMap<Name, StructuralEqnInfo>) -> std::io::Result<()> {
    let mut w = W(Vec::new());
    let mut entries: Vec<_> = infos.iter().collect();
    entries.sort_by_key(|(n, _)| n.0);
    w.u32(entries.len() as u32);
    for (n, x) in entries {
        w.u32(n.0);
        w.u32(x.module);
        w.names(&x.lparams);
        w.u32(x.ty.0);
        w.u32(x.value.0);
        w.names(&x.decl_names);
        w.u32(x.rec_arg_pos);
        w.u32(x.num_fixed);
        w.u32(x.perms.len() as u32);
        for perm in &x.perms {
            w.u32(perm.len() as u32);
            for k in perm { w.u32(k.map_or(0, |k| k + 1)); }
        }
        w.u32(x.rev_deps.len() as u32);
        for deps in &x.rev_deps {
            w.u32(deps.len() as u32);
            for dep in deps {
                w.u32(dep.len() as u32);
                for &k in dep { w.u32(k); }
            }
        }
    }
    replace(&dir.join("structural.bin"), &w.0)
}

pub fn read_structural(dir: &Path) -> Option<rustc_hash::FxHashMap<Name, StructuralEqnInfo>> {
    let data = std::fs::read(dir.join("structural.bin")).ok()?;
    let mut r = R(&data, 0);
    let mut infos = rustc_hash::FxHashMap::default();
    for _ in 0..r.u32() {
        let n = Name(r.u32());
        let module = r.u32();
        let lparams = r.names();
        let (ty, value) = (Expr(r.u32()), Expr(r.u32()));
        let decl_names = r.names();
        let (rec_arg_pos, num_fixed) = (r.u32(), r.u32());
        let perms = (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32().checked_sub(1)).collect()).collect();
        let rev_deps = (0..r.u32()).map(|_| (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32()).collect()).collect()).collect();
        infos.insert(n, StructuralEqnInfo { lparams, ty, value, decl_names, rec_arg_pos, num_fixed, perms, rev_deps, module });
    }
    Some(infos)
}

/// `wf.bin`: the snapshot's [`WfEqnInfo`]s, each its function's name and module, then its fields.
fn write_wf(dir: &Path, wf: &rustc_hash::FxHashMap<Name, WfEqnInfo>) -> std::io::Result<()> {
    let mut w = W(Vec::new());
    let mut es: Vec<(&Name, &WfEqnInfo)> = wf.iter().collect();
    es.sort_by_key(|(n, _)| n.0);
    w.u32(es.len() as u32);
    for (n, x) in es {
        w.u32(n.0);
        w.u32(x.module);
        w.names(&x.lparams);
        w.u32(x.ty.0);
        w.u32(x.value.0);
        w.names(&x.decl_names);
        w.u32(x.non_rec.0);
        w.u32(x.num_fixed);
        w.u32(x.perms.len() as u32);
        for p in &x.perms {
            w.u32(p.len() as u32);
            for k in p {
                w.u32(k.map_or(0, |k| k + 1));
            }
        }
        w.u32(x.rev_deps.len() as u32);
        for ds in &x.rev_deps {
            w.u32(ds.len() as u32);
            for d in ds {
                w.u32(d.len() as u32);
                for &k in d {
                    w.u32(k);
                }
            }
        }
    }
    replace(&dir.join("wf.bin"), &w.0)
}

/// The snapshot's [`WfEqnInfo`]s (`wf.bin`), none if it has no such file.
pub fn read_wf(dir: &Path) -> Option<rustc_hash::FxHashMap<Name, WfEqnInfo>> {
    let data = std::fs::read(dir.join("wf.bin")).ok()?;
    let mut r = R(&data, 0);
    let mut out = rustc_hash::FxHashMap::default();
    for _ in 0..r.u32() {
        let n = Name(r.u32());
        let module = r.u32();
        let lparams = r.names();
        let (ty, value) = (Expr(r.u32()), Expr(r.u32()));
        let decl_names = r.names();
        let (non_rec, num_fixed) = (Name(r.u32()), r.u32());
        let perms = (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32().checked_sub(1)).collect()).collect();
        let rev_deps = (0..r.u32()).map(|_| (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32()).collect()).collect()).collect();
        out.insert(n, WfEqnInfo { lparams, ty, value, decl_names, non_rec, num_fixed, perms, rev_deps, module });
    }
    Some(out)
}

/// Write the snapshot to `dir`, whose terms mention the first `env_names` names; its stamp, which data built
/// against its name table records (see `load`).
/// A module of the environment as `build-env` ingested it: the hash of its export, and the numbers of names, symbols,
/// levels, level lists, terms, big numbers, strings and constants after it.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct ModuleRec {
    pub hash: u64,
    pub bounds: [u32; 8],
}

/// The constants of the snapshot in `dir` that several modules have (`dups.bin`), as (module, constant) for each
/// module after the first.
pub fn read_dups(dir: &Path) -> Vec<[u32; 2]> {
    match std::fs::read(dir.join("dups.bin")) {
        Ok(b) => b.chunks_exact(8).map(bytemuck::pod_read_unaligned).collect(),
        Err(_) => Vec::new(),
    }
}

/// The modules the snapshot in `dir` was built from (`modules.bin`), none if it records none.
pub fn read_modules(dir: &Path) -> Vec<ModuleRec> {
    match std::fs::read(dir.join("modules.bin")) {
        Ok(b) => b.chunks_exact(size_of::<ModuleRec>()).map(bytemuck::pod_read_unaligned).collect(),
        Err(_) => Vec::new(),
    }
}

/// The snapshot state after the modules whose last record has `bounds`: the snapshot in `dir` up to them, with hash
/// tables of their own, and their constants.
pub fn load_prefix(dir: &Path, bounds: &[u32; 8]) -> (Store, Vec<Const>) {
    let [names, syms, levels, lists, nodes, nbig, nstr, nconsts] = bounds.map(|x| x as usize);
    let data = std::fs::read(dir.join("env.bin")).expect("env.bin");
    let mut r = R(&data, 0);
    r.u32();
    let mut lv = LevelStore::new();
    for i in 0..r.u32() as usize {
        let (t, a, b) = (r.u32(), r.u32(), r.u32());
        if i + 1 < levels {
            lv.mk(match t {
                0 => LNode::Succ(Level(a)),
                1 => LNode::Max(Level(a), Level(b)),
                2 => LNode::IMax(Level(a), Level(b)),
                _ => LNode::Param(Name(a)),
            });
        }
    }
    for i in 0..r.u32() as usize {
        let ls: Vec<Level> = (0..r.u32()).map(|_| Level(r.u32())).collect();
        if i + 1 < lists {
            lv.list(&ls);
        }
    }
    let mut bignats: Vec<BigUint> = (0..r.u32()).map(|_| BigUint::from_bytes_le(r.bytes())).collect();
    let mut lit_strs: Vec<Box<str>> = (0..r.u32()).map(|_| std::str::from_utf8(r.bytes()).unwrap().into()).collect();
    let kvs = read_kvs(&mut r);
    bignats.truncate(nbig);
    lit_strs.truncate(nstr);
    assert!(lv.len() == levels && lv.list_len() == lists && bignats.len() == nbig && lit_strs.len() == nstr, "a prefix beyond the snapshot");
    let mut ex = load_exprs(dir, Some(nodes), bignats, lit_strs, kvs);
    ex.base_limits = [names as u32, levels as u32, lists as u32, nbig as u32, nstr as u32];
    let mut r = R(const_records(dir), 0);
    let consts = (0..nconsts).map(|_| read_const::<true>(&mut r)).collect();
    (Store { names: Names::map_prefix(dir, names, syms), lv, ex, pool: MapPool::default(), fvar_alias: Default::default() }, consts)
}

/// The term table of the snapshot in `dir` as it was after its first `nodes` terms: its table, from which the later
/// terms are removed, last first. The table keeps its size.
pub fn prefix_table(dir: &Path, nodes: usize) -> Vec<u32> {
    let path = dir.join("table.bin");
    let mut f = std::fs::File::open(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mut t = vec![0u32; f.metadata().expect("table.bin").len() as usize / 4];
    std::io::Read::read_exact(&mut f, bytemuck::cast_slice_mut(&mut t)).expect("table.bin");
    let info: &[Info] = bytemuck::cast_slice(map(&dir.join("info.bin")));
    for id in (nodes..info.len()).rev() {
        expr::table_remove_last(&mut t, id as u32, info[id].hash);
    }
    t
}

/// Sparse exports assembled from individual modules may have no common writer identity.
pub(crate) fn export_format(dir: &Path) -> std::io::Result<Option<Vec<u8>>> {
    match std::fs::read(dir.join("export-format")) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

/// Write the snapshot of `st` and `env`, built from the module exports in `export` that `modules` records, to `dir`,
/// with the export's module list and imports. Its `modules.bin` is removed first and written last, so that only a
/// complete snapshot records its modules.
pub fn save(dir: &Path, st: &Store, env: &Env, env_names: u32, export: &Path, modules: &[ModuleRec], table: &[u32], dups: &[[u32; 2]]) -> std::io::Result<u64> {
    std::fs::create_dir_all(dir)?;
    for file in ["modules.bin", "export-format"] {
        match std::fs::remove_file(dir.join(file)) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e),
            _ => {}
        }
    }
    let stamp = save_names(dir, &st.names)?;
    let mut w = W(Vec::new());
    w.u32(env_names);
    // Levels and level lists.
    w.u32(st.lv.len() as u32 - 1);
    for i in 1..st.lv.len() {
        match st.lv.get(Level(i as u32)) {
            LNode::Zero => unreachable!(),
            LNode::Succ(a) => {
                w.u32(0);
                w.u32(a.0);
                w.u32(0);
            }
            LNode::Max(a, b) => {
                w.u32(1);
                w.u32(a.0);
                w.u32(b.0);
            }
            LNode::IMax(a, b) => {
                w.u32(2);
                w.u32(a.0);
                w.u32(b.0);
            }
            LNode::Param(n) => {
                w.u32(3);
                w.u32(n.0);
                w.u32(0);
            }
            LNode::MVar(_) => unreachable!(),
        }
    }
    w.u32(st.lv.list_len() as u32 - 1);
    for i in 1..st.lv.list_len() {
        let ls = st.lv.list_get(Levels(i as u32));
        w.u32(ls.len() as u32);
        for l in ls {
            w.u32(l.0);
        }
    }
    // Literals.
    w.u32(st.ex.bignats.len() as u32);
    for n in &st.ex.bignats {
        w.bytes(&n.to_bytes_le());
    }
    w.u32(st.ex.strs.len() as u32);
    for s in &st.ex.strs {
        w.bytes(s.as_bytes());
    }
    // Metadata maps.
    w.u32(st.ex.kvs.len() as u32);
    for kv in &st.ex.kvs {
        w.u32(kv.len() as u32);
        for (k, v) in kv.iter() {
            w.u32(k.0);
            match v {
                KVal::Str(s) => { w.u32(0); w.bytes(s.as_bytes()) }
                KVal::Bool(b) => { w.u32(1); w.u32(*b as u32) }
                KVal::Name(n) => { w.u32(2); w.u32(n.0) }
                KVal::Nat(n) => { w.u32(3); w.bytes(&n.to_bytes_le()) }
                KVal::Int(i) => { w.u32(4); w.bytes(&i.to_signed_bytes_le()) }
                KVal::Syntax(s) => { w.u32(5); w.bytes(&bincode::serialize(s).expect("serialize syntax")) }
            }
        }
    }
    replace(&dir.join("env.bin"), &w.0)?;
    // Constants and the constant of each name.
    let mut w = W(Vec::new());
    for c in env.consts.iter() {
        write_const(&mut w, c);
    }
    replace_parts(&dir.join("consts.bin"), &[&crate::info::CONSTS_FORMAT.to_le_bytes(), env.imported.bytes, &w.0])?;
    replace(&dir.join("const_index.bin"), bytemuck::cast_slice(env.index.as_slice()))?;

    // Expression nodes, infos and their index.
    replace_with(&dir.join("nodes.bin"), |out| st.ex.write_nodes(out))?;
    replace_with(&dir.join("info.bin"), |out| st.ex.write_info(out))?;
    replace(&dir.join("table.bin"), bytemuck::cast_slice(table))?;
    for f in ["modules.txt", "imports.txt", "visibility.jsonl"] {
        replace(&dir.join(f), &std::fs::read(export.join(f))?)?;
    }
    replace(&dir.join("dups.bin"), bytemuck::cast_slice(dups))?;
    replace(&dir.join("modules.bin"), bytemuck::cast_slice(modules))?;
    write_wf(dir, &env.wf)?;
    write_structural(dir, &env.structural)?;
    if let Some(format) = export_format(export)? {
        replace(&dir.join("export-format"), &format)?;
    }
    Ok(stamp)
}

/// Write `bytes` to `path` as a new file renamed over the old one: snapshot files are never modified in place, so
/// that processes which mapped the old file keep reading it.
pub(crate) fn replace(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    replace_parts(path, &[bytes])
}

/// `replace` with the concatenation of `parts`.
pub(crate) fn replace_parts(path: &Path, parts: &[&[u8]]) -> std::io::Result<()> {
    replace_with(path, |out| {
        for p in parts { std::io::Write::write_all(out, p)?; }
        Ok(())
    })
}

fn replace_with<T>(path: &Path, write: impl FnOnce(&mut std::fs::File) -> std::io::Result<T>) -> std::io::Result<T> {
    static SERIAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let mut tmp = path.as_os_str().to_owned();
    tmp.push(format!(".{}.{}.new", std::process::id(), SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)));
    let result = (|| {
        let mut f = std::fs::OpenOptions::new().read(true).write(true).create_new(true).open(&tmp)?;
        let value = write(&mut f)?;
        // A cache file whose rename survives a reboot must contain the complete payload.
        f.sync_data()?;
        drop(f);
        std::fs::rename(&tmp, path)?;
        Ok(value)
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    result
}

/// Whether `tmp` is a temporary of `replace_with` (`NAME.PID.SERIAL.new`) whose process has exited, so that no rename
/// will publish it.
fn abandoned(tmp: &Path) -> bool {
    let Some(name) = tmp.file_name().and_then(|n| n.to_str()) else { return false };
    let mut parts = name.rsplitn(4, '.');
    let (Some("new"), Some(serial), Some(pid), Some(_)) = (parts.next(), parts.next(), parts.next(), parts.next()) else { return false };
    let (Ok(_), Ok(pid)) = (serial.parse::<u64>(), pid.parse::<libc::pid_t>()) else { return false };
    let signalled = unsafe { libc::kill(pid, 0) };
    signalled != 0 && std::io::Error::last_os_error().raw_os_error() == Some(libc::ESRCH)
}

#[repr(align(64))]
struct AlignedEmpty([u8; 64]);
static ALIGNED_EMPTY: AlignedEmpty = AlignedEmpty([0; 64]);

fn snapshot_mapping(path: &Path) -> Option<memmap2::Mmap> {
    let f = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    if f.metadata().unwrap_or_else(|e| panic!("{}: {e}", path.display())).len() == 0 {
        return None;
    }
    // SAFETY: snapshot files are only ever replaced (`replace`), never modified in place.
    let m = unsafe { memmap2::Mmap::map(&f) }.expect("mmap");
    // Lookups read a snapshot's tables scattered over them: readahead around each fault would read most of each file.
    m.advise(memmap2::Advice::Random).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    Some(m)
}

pub(crate) fn map(path: &Path) -> &'static [u8] {
    snapshot_mapping(path).map_or(&ALIGNED_EMPTY.0[..0], |map| &Box::leak(Box::new(map))[..])
}

fn load_exprs(dir: &Path, prefix: Option<usize>, bignats: Vec<BigUint>, strs: Vec<Box<str>>, kvs: Vec<Box<[(Name, KVal)]>>) -> Exprs {
    let nodes = expr::BaseNodes::from_snapshot(snapshot_mapping(&dir.join("nodes.bin")), prefix);
    let (info, table, properties) = index::load(dir, nodes.len());
    Exprs::new(Base { nodes, info, table, properties }, bignats, strs, kvs)
}

/// Write the name table of the snapshot in `dir` with a new stamp, which it returns.
pub fn save_names(dir: &Path, names: &Names) -> std::io::Result<u64> {
    names.save(dir)?;
    let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).expect("clock");
    let stamp = (t.as_nanos() as u64) ^ (std::process::id() as u64) << 48;
    replace(&dir.join("stamp.bin"), &stamp.to_le_bytes())?;
    Ok(stamp)
}

/// The names the terms of the snapshot in `dir` mention, without those its elaboration data added.
pub fn env_names(dir: &Path) -> Names {
    let data = std::fs::read(dir.join("env.bin")).expect("env.bin");
    let n = R(&data, 0).u32();
    let all = Names::map_base(dir);
    let mut names = Names::new();
    for i in 1..n {
        let part = match all.part(Name(i)) {
            crate::name::Part::Str(s) => crate::name::Part::Str(names.sym(all.sym_str(s))),
            p => p,
        };
        let m = names.mk(all.prefix(Name(i)), part);
        assert_eq!(m, Name(i), "names of the environment in order");
    }
    names
}

/// The snapshot in `dir` and its stamp.
pub fn load(dir: &Path) -> (Store, Env, u64) {
    let data = std::fs::read(dir.join("env.bin")).expect("env.bin");
    let mut r = R(&data, 0);
    let env_names = r.u32();
    let names = Names::map_base(dir);
    let mut lv = LevelStore::new();
    let nl = r.u32();
    for _ in 0..nl {
        let (t, a, b) = (r.u32(), r.u32(), r.u32());
        lv.mk(match t {
            0 => LNode::Succ(Level(a)),
            1 => LNode::Max(Level(a), Level(b)),
            2 => LNode::IMax(Level(a), Level(b)),
            _ => LNode::Param(Name(a)),
        });
    }
    let nlists = r.u32();
    for _ in 0..nlists {
        let k = r.u32();
        let ls: Vec<Level> = (0..k).map(|_| Level(r.u32())).collect();
        lv.list(&ls);
    }
    let nb = r.u32();
    let bignats = (0..nb).map(|_| BigUint::from_bytes_le(r.bytes())).collect();
    let ns = r.u32();
    let lit_strs = (0..ns).map(|_| std::str::from_utf8(r.bytes()).unwrap().into()).collect();
    let kvs = read_kvs(&mut r);
    assert!(r.done());
    let mut ex = load_exprs(dir, None, bignats, lit_strs, kvs);
    // What the environment's terms can mention, so that interning probes the environment's table only for nodes
    // that may be there.
    ex.base_limits = [env_names, lv.len() as u32, lv.list_len() as u32, ex.bignats.len() as u32, ex.strs.len() as u32];
    let stamp = u64::from_le_bytes(std::fs::read(dir.join("stamp.bin")).expect("stamp.bin").try_into().expect("stamp"));
    let index_path = dir.join("const_index.bin");
    let index_file = std::fs::File::open(&index_path).unwrap_or_else(|e| panic!("{}: {e}", index_path.display()));
    let index = MapVec::from_file(&index_file);
    let env = Env { imported: Arc::new(ImportedConstants::read(const_records(dir))), consts: LocalConstants::default(),
        index, index_base: Arc::new(IndexBase::File(index_file)), wf: read_wf(dir).expect("wf.bin").into(),
        structural: read_structural(dir).expect("structural.bin").into(), revisions: MapVec::default(),
        revision: 0, last_walk: None, repeated: Default::default(), kernel_only: Default::default() };
    (Store { names, lv, ex, pool: MapPool::default(), fvar_alias: Default::default() }, env, stamp)
}

/// Recompute the hashes of a snapshot's nodes and its index (after a change of `hash_node`).
pub fn rehash(dir: &Path) -> std::io::Result<()> {
    let nodes: &[Node] = bytemuck::cast_slice(map(&dir.join("nodes.bin")));
    let old: &[Info] = bytemuck::cast_slice(map(&dir.join("info.bin")));
    let info: Vec<Info> = nodes.iter().zip(old).map(|(n, i)| Info { hash: expr::hash_node(n), data: i.data }).collect();
    let table = expr::build_table(info.len(), info.iter().map(|inf| inf.hash));
    replace(&dir.join("info.bin"), bytemuck::cast_slice(&info))?;
    replace(&dir.join("table.bin"), bytemuck::cast_slice(&table))
}

fn write_const(w: &mut W, c: &Const) {
    w.u32(c.name.0);
    w.names(&c.lparams);
    w.u32(c.ty.0);
    w.u32(c.unsafe_ as u32);
    match &c.kind {
        Kind::Axiom => w.u32(0),
        Kind::Def { value, hints, all, partial } => {
            w.u32(1);
            w.u32(value.0);
            match hints {
                Hints::Opaque => w.u32(0),
                Hints::Abbrev => w.u32(1),
                Hints::Regular(h) => {
                    w.u32(2);
                    w.u32(*h)
                }
            }
            w.u32(*partial as u32);
            w.block(all);
        }
        Kind::Thm { value, all } => {
            w.u32(2);
            w.u32(value.0);
            w.block(all);
        }
        Kind::Opaque { value, all } => {
            w.u32(3);
            w.u32(value.0);
            w.block(all);
        }
        Kind::Quot(k) => {
            w.u32(4);
            w.u32(*k as u32);
        }
        Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => {
            w.u32(5);
            w.u32(*nparams);
            w.u32(*nindices);
            w.names(all);
            w.names(ctors);
            w.u32(*is_rec as u32);
            w.u32(*reflexive as u32);
            w.u32(*nnested);
        }
        Kind::Ctor { induct, cidx, nparams, nfields } => {
            w.u32(6);
            w.u32(induct.0);
            w.u32(*cidx);
            w.u32(*nparams);
            w.u32(*nfields);
        }
        Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
            w.u32(7);
            w.names(all);
            w.u32(*nparams);
            w.u32(*nindices);
            w.u32(*nmotives);
            w.u32(*nminors);
            w.u32(*k as u32);
            w.u32(rules.len() as u32);
            for r in rules {
                w.u32(r.ctor.0);
                w.u32(r.nfields);
                w.u32(r.rhs.0);
            }
        }
    }
}

/// Scan and decode share the record layout. Scanning advances over counted arrays without allocating them.
fn record_array<const DECODE: bool, T>(r: &mut R, words: usize, read: impl Fn(&mut R) -> T) -> Vec<T> {
    let count = r.u32() as usize;
    if DECODE { return (0..count).map(|_| read(r)).collect(); }
    r.1 += count * words * 4;
    assert!(r.1 <= r.0.len(), "truncated constant array");
    Vec::new()
}

/// A block as `W::block` writes it.
fn read_block<const DECODE: bool>(r: &mut R, name: Name) -> Block {
    let all = record_array::<DECODE, _>(r, 1, |r| Name(r.u32()));
    if all.is_empty() { Block::Alone } else { Block::of(name, all) }
}

fn read_const<const DECODE: bool>(r: &mut R) -> Const {
    let name = Name(r.u32());
    let lparams = record_array::<DECODE, _>(r, 1, |r| Name(r.u32()));
    let ty = Expr(r.u32());
    let unsafe_ = r.u32() != 0;
    let kind = match r.u32() {
        0 => Kind::Axiom,
        1 => {
            let value = Expr(r.u32());
            let hints = match r.u32() {
                0 => Hints::Opaque,
                1 => Hints::Abbrev,
                _ => Hints::Regular(r.u32()),
            };
            let partial = r.u32() != 0;
            Kind::Def { value, hints, all: read_block::<DECODE>(r, name), partial }
        }
        2 => Kind::Thm { value: Expr(r.u32()), all: read_block::<DECODE>(r, name) },
        3 => Kind::Opaque { value: Expr(r.u32()), all: read_block::<DECODE>(r, name) },
        4 => Kind::Quot(r.u32() as u8),
        5 => Kind::Induct {
            nparams: r.u32(),
            nindices: r.u32(),
            all: record_array::<DECODE, _>(r, 1, |r| Name(r.u32())),
            ctors: record_array::<DECODE, _>(r, 1, |r| Name(r.u32())),
            is_rec: r.u32() != 0,
            reflexive: r.u32() != 0,
            nnested: r.u32(),
        },
        6 => Kind::Ctor { induct: Name(r.u32()), cidx: r.u32(), nparams: r.u32(), nfields: r.u32() },
        _ => {
            let all = record_array::<DECODE, _>(r, 1, |r| Name(r.u32()));
            let nparams = r.u32();
            let nindices = r.u32();
            let nmotives = r.u32();
            let nminors = r.u32();
            let k = r.u32() != 0;
            let rules = record_array::<DECODE, _>(r, 3, |r| RecRule { ctor: Name(r.u32()), nfields: r.u32(), rhs: Expr(r.u32()) });
            Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k }
        }
    };
    Const { name, lparams, ty, kind, unsafe_ }
}

/// Retain the metadata carried by module exports throughout the expression.
pub fn strip_unexported_mdata(st: &mut Store, e: Expr) -> Expr {
    st.strip_mdata_if(e, &|st, kv| !st.is_exported_mdata(kv))
}

#[cfg(test)]
mod structural_source_tests {
    use super::*;

    #[test]
    fn published_constant_index_switches_between_branches() {
        let declaration = |id| Const {
            name: Name(id), lparams: Vec::new(), ty: Expr(0), kind: Kind::Axiom, unsafe_: false,
        };
        let mut env = Env::new(vec![declaration(1)]);
        let first = env.push(declaration(2));
        let one = env.publish();
        env.select(0);
        let second = env.push(declaration(2));
        let third = env.push(declaration(3));
        let two = env.publish();
        drop(env);
        std::thread::spawn(move || {
            let mut reader = one.reader();
            assert_eq!(reader.find(Name(1)), Some(0));
            assert_eq!(reader.find(Name(2)), Some(first));
            assert_eq!(reader.find(Name(3)), None);
            reader.select(&two);
            assert_eq!(reader.find(Name(2)), Some(second));
            assert_eq!(reader.find(Name(3)), Some(third));
            reader.select(&one);
            assert_eq!(reader.find(Name(2)), Some(first));
            assert_eq!(reader.find(Name(3)), None);
        }).join().unwrap();
    }

    #[test]
    fn published_constants_hold_their_prefix_across_growth() {
        let declaration = |id| Const {
            name: Name(id), lparams: Vec::new(), ty: Expr(0), kind: Kind::Axiom, unsafe_: false,
        };
        let mut env = Env::new((1..CONSTANT_CHUNK as u32).map(declaration).collect());
        let view = env.publish();
        env.push(declaration(CONSTANT_CHUNK as u32));
        env.push(declaration(CONSTANT_CHUNK as u32 + 1));
        let last = CONSTANT_CHUNK - 2;
        let address = env.at(last) as *const Const as usize;
        drop(env);
        std::thread::spawn(move || {
            let constant = view.at(last).unwrap();
            assert_eq!(constant as *const Const as usize, address);
            assert_eq!(constant.name, Name(last as u32 + 1));
            assert!(view.at(last + 1).is_none());
        }).join().unwrap();
    }


    #[test]
    fn released_snapshot_pages_still_read_the_open_inode() {
        let dir = std::env::temp_dir().join(format!("leap-release-nodes-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("nodes.bin");
        let nodes: Vec<_> = (0..4096).map(|i| Node::of(expr::E::Nat(i))).collect();
        replace(&path, bytemuck::cast_slice(&nodes)).unwrap();
        let mut view = expr::BaseNodes::from_snapshot(snapshot_mapping(&path), Some(3500));
        assert_eq!(&*view, &nodes[..3500]);
        replace(&path, &[]).unwrap();
        view.release_pages();
        assert_eq!(&*view, &nodes[..3500]);
        assert!(snapshot_mapping(&path).is_none());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn mapped_constants_decode_only_the_selected_record() {
        let c = |n, kind| Const { name: Name(n), lparams: vec![Name(10), Name(11)], ty: Expr(13), unsafe_: false, kind };
        let cs = [
            c(1, Kind::Rec { all: vec![Name(5)], nparams: 1, nindices: 2, nmotives: 3, nminors: 4,
                rules: vec![RecRule { ctor: Name(7), nfields: 2, rhs: Expr(8) }], k: true }),
            c(2, Kind::Induct { nparams: 1, nindices: 0, all: vec![Name(5)], ctors: vec![Name(7), Name(8)],
                is_rec: true, reflexive: false, nnested: 2 }),
            c(3, Kind::Def { value: Expr(16), hints: Hints::Regular(9), all: Block::Alone, partial: false }),
            c(4, Kind::Def { value: Expr(17), hints: Hints::Opaque, all: Block::Mutual(vec![Name(4), Name(6)]), partial: true }),
            c(5, Kind::Thm { value: Expr(18), all: Block::Mutual(vec![Name(9), Name(5)]) }),
            c(6, Kind::Opaque { value: Expr(19), all: Block::Alone }),
        ];
        let mut wire = W(Vec::new());
        for decl in &cs { write_const(&mut wire, decl); }
        let base = ImportedConstants::read(wire.0.leak());
        assert_eq!(base.starts.len(), cs.len());
        assert!(base.decoded.iter().all(|cell| cell.load(Ordering::Relaxed).is_null()));
        for i in (0..cs.len()).rev() {
            assert!(base.decoded[i].load(Ordering::Relaxed).is_null());
            std::thread::scope(|scope| {
                let reader = scope.spawn(|| base.get(i));
                let decoded = base.get(i);
                assert!(std::ptr::eq(reader.join().unwrap(), decoded));
            });
            let mut encoded = W(Vec::new());
            write_const(&mut encoded, base.get(i));
            let end = base.starts.get(i + 1).copied().unwrap_or(base.bytes.len());
            assert_eq!(encoded.0, &base.bytes[base.starts[i]..end]);
            assert!(std::ptr::eq(base.get(i), base.get(i)));
            assert_eq!(base.get(i).all(), cs[i].all());
        }
        let at = |n: u32| cs.iter().position(|c| c.name == Name(n)).unwrap();
        assert!(matches!(base.get(at(4)).kind, Kind::Def { partial: true, .. }));
        assert_eq!(base.get(at(3)).all(), &[Name(3)]);
    }

    #[test]
    fn structural_equation_source_survives_snapshot_transport() {
        let mut st = Store::empty();
        let n = st.names.of("source");
        let ty = st.prop();
        let info = StructuralEqnInfo { lparams: vec![n], ty, value: ty, decl_names: vec![n],
            rec_arg_pos: 2, num_fixed: 1, perms: vec![vec![Some(0), None]],
            rev_deps: vec![vec![vec![1], vec![]]], module: 17 };
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(format!("leap-structural-{}-{nonce}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        write_structural(&dir, &rustc_hash::FxHashMap::from_iter([(n, info.clone())])).unwrap();
        let actual = read_structural(&dir).unwrap().remove(&n).unwrap();
        std::fs::remove_dir_all(dir).unwrap();
        assert_eq!(actual.lparams, info.lparams);
        assert_eq!(actual.ty, info.ty);
        assert_eq!(actual.value, info.value);
        assert_eq!(actual.decl_names, info.decl_names);
        assert_eq!(actual.rec_arg_pos, info.rec_arg_pos);
        assert_eq!(actual.num_fixed, info.num_fixed);
        assert_eq!(actual.perms, info.perms);
        assert_eq!(actual.rev_deps, info.rev_deps);
        assert_eq!(actual.module, info.module);
    }

    #[test]
    fn an_entered_revision_is_left_as_select_leaves_it() {
        let c = |n: u32| Const { name: Name(n), lparams: Vec::new(), ty: expr::Expr(0), kind: Kind::Axiom, unsafe_: false };
        let mut env = Env::new(Vec::new());
        for n in 1..4 { env.push(c(n)); }
        let frozen = env.revision();
        env.forget(Name(2));
        for n in 4..7 { env.push(c(n)); }
        let index = |env: &Env| (0..8).map(|n| env.index_of(Name(n))).collect::<Vec<_>>();
        let module = (env.revision(), index(&env));
        let mut expected = Env::new(Vec::new());
        for n in 1..4 { expected.push(c(n)); }
        for _ in 0..2 {
            let walk = env.enter(frozen);
            assert_eq!(env.revision(), frozen);
            assert_eq!(index(&env), index(&expected));
            env.push(c(7));
            env.forget(Name(1));
            env.leave(&walk);
            assert_eq!((env.revision(), index(&env)), module);
        }
    }
}
