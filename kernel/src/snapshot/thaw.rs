//! The in-memory side of a snapshot: freezing a quiescent input into a [`Frozen`] base, thawing inputs from one,
//! and the input a loaded image gives.
use super::decode::*;
use crate::{
    arena::{Arena, Interner},
    env::{Decl, Environment, NameKey},
    flat::{Image, *},
    parse::Input,
    scope_backend::{PackedNode, Storage, TermHints},
    storage::{Base, Decoder, Map},
    term::{Terms, Univ, Universes},
};
use num_bigint::BigUint;
use std::{io, num::NonZeroUsize, sync::Arc};

/// A quiescent input's snapshot projection kept in memory: the declarations, names, terms, levels, module registry
/// and ownership that [`write_bootstrap`](super::write_bootstrap) writes and [`load_bootstrap_mapped`](super::load_bootstrap_mapped) reads back, without the codec, and no
/// export indices, value stores or traversal caches. It keeps every native module identity named, as a fork of the
/// input would, where an image keeps those of its sections. Nothing mutates it; every input [`thaw`] makes reads its tables:
/// an image's records through one decode cache, the values written since as sealed chunks, and a copy of each map's
/// entries since the image.
pub struct Frozen {
    pub(super) packed: Base<PackedNode>,
    pub(super) extra: Base<[u32; 2]>,
    pub(super) level_args: Base<u32>,
    pub(super) wide_masks: Base<u64>,
    pub(super) nats: Base<Arc<BigUint>>,
    pub(super) strs: Base<Arc<String>>,
    pub(super) free_bounds: Base<[u32; 2]>,
    pub(super) hints: Option<Arc<crate::hint_index::HintIndex>>,
    pub(super) free_names: crate::verified_cache::Cache,
    pub(super) levels: Base<Univ>,
    pub(super) level_map: Map<Univ, u32>,
    pub(super) names: Base<Arc<str>>,
    pub(super) name_keys: Base<NameKey>,
    pub(super) name_map: Map<Arc<str>, crate::term::Name>,
    pub(super) name_intern: Map<NameKey, crate::term::Name>,
    pub(super) decls: Map<crate::term::Name, Arc<Decl>>,
    pub(super) views: crate::parse::FrozenViews,
    pub(super) count: usize,
    /// The native verdicts of the operations the view resolves, and the engine-known names they were checked with
    /// (`native`).
    pub(super) verdicts: (crate::nbe::Known, rustc_hash::FxHashMap<crate::term::Name, bool>),
}

/// Freeze `input`, which must be quiescent ([`Input::ensure_quiescent`]) and not an import root's, and which no fork
/// or checking family may hold: what [`write_bootstrap`](super::write_bootstrap) would write of it, kept in memory. A refused input comes back
/// unchanged.
pub fn freeze(input: Input) -> Result<Arc<Frozen>, (io::Error, Input)> {
    freeze_within(input, crate::parse::pages::LIMIT)
}

/// [`freeze`], giving the base fresh image caches when the shared ones hold more than `budget` decoded bytes.
pub(super) fn freeze_within(mut input: Input, budget: usize) -> Result<Arc<Frozen>, (io::Error, Input)> {
    if let Err(error) = input.ensure_quiescent() {
        return Err((error, input));
    }
    if input.in_module() {
        return Err((refused("freezing an input inside a module"), input));
    }
    // Every refusal before anything is sealed: a refused input keeps its rewind floor.
    let t = &input.t;
    if t.scope.leased() || t.u.levels.leased() || t.u.map.leased() || input.env.held() {
        return Err((held(), input));
    }
    // The native verdicts of the operations the view resolves, those the input's stores hold and the rest checked
    // now, for every input thawed from the base to start with.
    let context = input.context();
    let known = context.known();
    let mut verdicts = input.pooled_verdicts(known);
    let operations = input.visible_operations();
    crate::native::record(&mut input.t, &input.env, &context, &mut verdicts, &operations);
    let Some(packed) = input.t.scope.packed.seal_shared() else { return Err((held(), input)) };
    let Some(extra) = input.t.scope.extra.seal_shared() else { return Err((held(), input)) };
    let Some(level_args) = input.t.scope.level_args.seal_shared() else { return Err((held(), input)) };
    let Some(wide_masks) = input.t.scope.wide_masks.seal_shared() else { return Err((held(), input)) };
    let Some(nats) = input.t.scope.nats.seal_shared() else { return Err((held(), input)) };
    let Some(strs) = input.t.scope.strs.seal_shared() else { return Err((held(), input)) };
    let Some(free_bounds) = input.t.scope.free_bounds.seal_shared() else { return Err((held(), input)) };
    let Some(levels) = input.t.u.levels.seal_shared() else { return Err((held(), input)) };
    let Some(level_map) = input.t.u.map.frozen_map() else { return Err((held(), input)) };
    let Some((names, name_keys, name_map, name_intern, decls)) = input.env.freeze_tables() else {
        return Err((held(), input));
    };
    let views = input.freeze_views();
    let mut frozen = Frozen {
        packed,
        extra,
        level_args,
        wide_masks,
        nats,
        strs,
        free_bounds,
        hints: input.t.scope.hints.packed.clone(),
        free_names: input.t.scope.free_names.fork(),
        levels,
        level_map,
        names,
        name_keys,
        name_map,
        name_intern,
        decls,
        views,
        count: input.count,
        verdicts: (known, verdicts),
    };
    // The input's own handles are gone before the caches are weighed: only other inputs' readers count.
    drop(input);
    // Nothing is evicted from a cache other inputs read: past the budget, the new base reads its image through
    // fresh caches, and the old ones end with the inputs reading them.
    if frozen.shared_page_bytes() > budget {
        frozen.renew_pages();
    }
    Ok(Arc::new(frozen))
}

/// A refused freeze's error.
fn refused(message: &str) -> io::Error {
    io::Error::other(message)
}

/// The refusal of an input a fork or a checking family holds.
fn held() -> io::Error {
    refused("freezing an input that a fork or a checking family holds")
}

impl Frozen {
    /// The bytes decoded in this base's image caches that other inputs read through too.
    fn shared_page_bytes(&self) -> usize {
        self.packed.shared_page_bytes()
            + self.extra.shared_page_bytes()
            + self.level_args.shared_page_bytes()
            + self.wide_masks.shared_page_bytes()
            + self.nats.shared_page_bytes()
            + self.strs.shared_page_bytes()
            + self.free_bounds.shared_page_bytes()
            + self.levels.shared_page_bytes()
            + self.names.shared_page_bytes()
            + self.name_keys.shared_page_bytes()
            + self.level_map.shared_page_bytes()
            + self.name_map.shared_page_bytes()
            + self.name_intern.shared_page_bytes()
            + self.decls.shared_page_bytes()
    }
    fn renew_pages(&mut self) {
        self.packed.renew_pages();
        self.extra.renew_pages();
        self.level_args.renew_pages();
        self.wide_masks.renew_pages();
        self.nats.renew_pages();
        self.strs.renew_pages();
        self.free_bounds.renew_pages();
        self.levels.renew_pages();
        self.names.renew_pages();
        self.name_keys.renew_pages();
        self.level_map.renew_pages();
        self.name_map.renew_pages();
        self.name_intern.renew_pages();
        self.decls.renew_pages();
    }
}

/// A fresh input over `base`: what [`load_bootstrap_mapped`](super::load_bootstrap_mapped) gives for the image [`write_bootstrap`](super::write_bootstrap) would write of
/// the frozen input, the same handles and declarations, with `threads` checking threads. Inputs thawed from one base
/// are independent of each other and of it.
pub fn thaw(base: &Arc<Frozen>, threads: NonZeroUsize) -> Input {
    let mut terms = Terms::new();
    terms.scope = Storage {
        packed: Arena::from_base(base.packed.share()),
        extra: Arena::from_base(base.extra.share()),
        level_args: Arena::from_base(base.level_args.share()),
        wide_masks: Arena::from_base(base.wide_masks.share()),
        nats: Arena::from_base(base.nats.share()),
        strs: Arena::from_base(base.strs.share()),
        free_bounds: Arena::from_base(base.free_bounds.share()),
        hints: TermHints { packed: base.hints.clone(), ..TermHints::default() },
        free_names: base.free_names.fork(),
        ..Storage::default()
    };
    terms.u = Universes { levels: Arena::from_base(base.levels.share()), map: Interner::from_base(base.level_map.clone()) };
    let mut input = Input::new(threads);
    input.t = terms;
    input.env = Environment::from_loaded(
        Arena::from_base(base.names.share()),
        Arena::from_base(base.name_keys.share()),
        base.name_map.clone(),
        base.name_intern.clone(),
        base.decls.clone(),
    );
    input.count = base.count;
    input.thaw_views(&base.views);
    input.base_verdicts = base.verdicts.clone();
    input.refresh_context(false);
    input
}

/// The input over a loaded image: its records read through the image's pages, its maps over the image's tables.
pub(super) fn from_image(image: Arc<Image>, threads: NonZeroUsize) -> io::Result<Input> {
    let packed = Arena::from_base(base::<_, PackedNodes>(image.clone(), image.records(PACKED_NODES)));
    let extra = Arena::from_base(base::<_, Extras>(image.clone(), image.records(EXTRA)));
    let level_args = Arena::from_base(base::<_, LevelArgs>(image.clone(), image.records(LEVEL_ARGS)));
    let wide_masks = Arena::from_base(base::<_, WideMasks>(image.clone(), image.records(WIDE_MASKS)));
    let nats = Arena::from_base(base::<_, Nats>(image.clone(), image.records(NATS)));
    let strs = Arena::from_base(base::<_, Strs>(image.clone(), image.records(STRS)));
    let hints = crate::hint_index::HintIndex::new(image.clone());
    let levels = Arena::from_base(base::<_, Levels>(image.clone(), image.records(LEVELS)));
    let level_map = Map::from_mapped_hash(
        base::<_, LevelEntries>(image.clone(), image.records(LEVELS)),
        crate::storage::packed::HashSlots::new(&image, LEVEL_TABLE),
    );
    let mut terms = Terms::new();
    terms.scope = Storage {
        packed,
        extra,
        level_args,
        wide_masks,
        nats,
        strs,
        hints: TermHints::from_packed(hints),
        ..Storage::default()
    };
    let pairs = image.u32s(FREE_NAMES);
    let mut i = 0;
    while i + 1 < pairs.len() {
        terms.scope.free_names.insert((pairs[i], 0, 0), pairs[i + 1]);
        i += 2;
    }
    let bounds = image.u32s(FREE_BOUNDS);
    let packed_len = image.records(PACKED_NODES);
    let mut prev_id: Option<u32> = None;
    let mut j = 0;
    while j + 1 < bounds.len() {
        let id = bounds[j];
        let bound = bounds[j + 1];
        if (id as usize) >= packed_len
            || bound < u32::from(crate::scope_backend::FREE_SAT)
            || prev_id.is_some_and(|prev| id <= prev)
        {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid free_bounds entry"));
        }
        terms.scope.free_bounds.push([id, bound]);
        prev_id = Some(id);
        j += 2;
    }
    terms.scope.free_bounds.freeze();
    terms.u = Universes {
        levels,
        map: Interner::from_base(level_map),
    };
    let names = Arena::from_base(base::<_, Displays>(image.clone(), image.records(NAMES)));
    let name_keys = Arena::from_base(base::<_, NameKeys>(image.clone(), image.records(NAMES)));
    let name_map = Map::from_mapped_hash(
        base::<_, DisplayEntries>(image.clone(), image.records(NAMES)),
        crate::storage::packed::HashSlots::new(&image, DISPLAY_TABLE),
    );
    let name_intern = Map::from_mapped_hash(
        base::<_, NameEntries>(image.clone(), image.records(NAMES)),
        crate::storage::packed::HashSlots::new(&image, NAME_TABLE),
    );
    let decls = Map::from_mapped_dense(
        base::<_, DeclEntries>(image.clone(), image.records(DECLS)),
        crate::storage::packed::DenseIndex::new(&image, DECL_INDEX),
    );
    let mut input = Input::new(threads);
    input.t = terms;
    input.env = Environment::from_loaded(names, name_keys, name_map, name_intern, decls);
    input.count = image.count;
    input.refresh_context(false);
    Ok(input)
}

/// The `len` records of `image` that `D` decodes, as a base.
pub(super) fn base<T, D: Decoder<T>>(image: Arc<Image>, len: usize) -> Base<T> {
    Base::from_packed(len, crate::storage::page_cache::Pages::new::<D>(image, len))
}
