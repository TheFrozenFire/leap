//! Trusted packed-page implementation. A Pages<T> denotes one immutable
//! sequence; get(i) returns its ith value, independently of page-cache state.
//! Decoder function pointers and OnceLock initialization stay behind this API.
//! The decoded pages are a cache shared by every Pages made from one by
//! `share`: inputs thawed from one frozen base read through one cache, which
//! nothing evicts while it is shared.
use crate::flat::{Data, Image};
use rustc_hash::FxHashMap;
use std::{
    collections::VecDeque,
    ops::Range,
    sync::{Arc, Mutex, OnceLock},
};

// Isolated lookups should decode only a small run of neighboring records.
const PAGE: usize = 64;
// Group page slots into lazily allocated super-blocks (4,096 records each) so
// large mapped bases do not allocate an eager flat OnceLock array per 64 records.
const SUPER_PAGES: usize = 64;
struct Residents<T> {
    bytes: usize,
    active: VecDeque<(usize, usize)>,
    // The oldest active pages pass through probation before eviction. Clearing
    // their OnceLocks makes the first reuse observable without taxing hot hits.
    probation: VecDeque<(usize, usize)>,
    probation_bytes: usize,
    parked: FxHashMap<usize, Box<[T]>>,
}

/// The sequence over its image, and its decode cache, which every handle `share` gives reads.
pub(crate) struct Pages<T> {
    cache: Arc<Cache<T>>,
}

struct Cache<T> {
    residents: Mutex<Residents<T>>,
    decoded_bytes: fn(&[T]) -> usize,
    image: Arc<Image>,
    len: usize,
    num_pages: usize,
    cache: Box<[OnceLock<Box<[OnceLock<Box<[T]>>]>>]>,
    decode: fn(&Image, usize) -> T,
}
impl<T> Pages<T> {
    pub(crate) fn new(
        image: Arc<Image>,
        len: usize,
        decode: fn(&Image, usize) -> T,
        decoded_bytes: fn(&[T]) -> usize,
    ) -> Self {
        Self { cache: Arc::new(Cache::new(image, len, decode, decoded_bytes)) }
    }
    #[inline]
    pub(crate) fn get(&self, i: usize) -> &T {
        self.cache.get(i)
    }
    /// Decode record `i` directly from the image without populating the page cache.
    pub(crate) fn decode_uncached(&self, i: usize) -> T {
        self.cache.decode_uncached(i)
    }
    /// The immutable flat image backing this packed sequence.
    pub(crate) fn image(&self) -> &Arc<Image> {
        &self.cache.image
    }
    pub(crate) fn bytes(&self) -> usize {
        self.cache.bytes()
    }
    /// The same sequence reading through the same decode cache.
    pub(crate) fn share(&self) -> Self {
        Self { cache: Arc::clone(&self.cache) }
    }
    /// The same sequence over a decode cache of its own, empty.
    pub(crate) fn renewed(&self) -> Self {
        let c = &self.cache;
        Self::new(Arc::clone(&c.image), c.len, c.decode, c.decoded_bytes)
    }
    /// Whether another handle reads through this decode cache.
    pub(crate) fn is_shared(&self) -> bool {
        Arc::strong_count(&self.cache) > 1
    }
    /// Evict decoded pages down to `limit` bytes, when no other handle shares the cache: a shared cache keeps
    /// what its readers may hold references into, and is replaced rather than trimmed.
    pub(crate) fn trim(&mut self, limit: usize) {
        if let Some(cache) = Arc::get_mut(&mut self.cache) {
            cache.trim(limit);
        }
    }
    #[cfg(test)]
    pub(crate) fn decoded_pages(&self) -> usize {
        self.cache.decoded_pages()
    }
    /// Whether `other` reads through this handle's decode cache.
    #[cfg(test)]
    pub(crate) fn same_cache(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.cache, &other.cache)
    }
}

impl<T> Cache<T> {
    fn new(
        image: Arc<Image>,
        len: usize,
        decode: fn(&Image, usize) -> T,
        decoded_bytes: fn(&[T]) -> usize,
    ) -> Self {
        let num_pages = len.div_ceil(PAGE);
        let num_super = num_pages.div_ceil(SUPER_PAGES);
        Self {
            image,
            len,
            num_pages,
            residents: Mutex::new(Residents {
                bytes: 0,
                active: VecDeque::new(),
                probation: VecDeque::new(),
                probation_bytes: 0,
                parked: FxHashMap::default(),
            }),
            decoded_bytes,
            cache: (0..num_super).map(|_| OnceLock::new()).collect(),
            decode,
        }
    }
    #[inline]
    fn get(&self, i: usize) -> &T {
        let page = i / PAGE;
        let super_idx = page / SUPER_PAGES;
        let sub_idx = page % SUPER_PAGES;
        let sub = self.cache[super_idx].get_or_init(|| {
            let base = super_idx * SUPER_PAGES;
            let count = (self.num_pages - base).min(SUPER_PAGES);
            (0..count).map(|_| OnceLock::new()).collect()
        });
        let values = sub[sub_idx].get_or_init(|| self.decode_page(page));
        &values[i % PAGE]
    }
    fn decode_uncached(&self, i: usize) -> T {
        (self.decode)(&self.image, i)
    }
    fn decode_page(&self, page: usize) -> Box<[T]> {
        // A probationary hit restores the same allocation. Its queue entry
        // stays in place until the next eviction sweep recognizes the reuse.
        if let Some(values) = self.residents.lock().unwrap().parked.remove(&page) {
            return values;
        }
        let start = page * PAGE;
        let end = (start + PAGE).min(self.len);
        let mut values = Vec::with_capacity(end - start);
        for i in start..end {
            values.push((self.decode)(&self.image, i));
        }
        let values = values.into_boxed_slice();
        let bytes = (self.decoded_bytes)(&values);
        let mut residents = self.residents.lock().unwrap();
        residents.bytes += bytes;
        residents.active.push_back((page, bytes));
        values
    }
    fn bytes(&self) -> usize {
        self.residents.lock().unwrap().bytes
    }

    fn trim(&mut self, limit: usize) {
        let Self { residents, cache, .. } = self;
        let residents = residents.get_mut().unwrap();
        let take_slot = |cache: &mut Box<[OnceLock<Box<[OnceLock<Box<[T]>>]>>]>, page: usize| {
            cache[page / SUPER_PAGES]
                .get_mut()
                .and_then(|sub| sub[page % SUPER_PAGES].take())
        };
        while residents.bytes > limit {
            if let Some((page, bytes)) = residents.probation.pop_front() {
                residents.probation_bytes -= bytes;
                if residents.parked.remove(&page).is_none() {
                    residents.active.push_back((page, bytes));
                    continue;
                }
                residents.bytes -= bytes;
            } else {
                let (page, bytes) = residents.active.pop_front().unwrap();
                take_slot(cache, page);
                residents.bytes -= bytes;
            }
        }
        // Keep one quarter of the budget available for observing reuse between
        // sweeps. Only exclusive access can move an initialized slot to probation.
        let target = residents.bytes / 4;
        while residents.probation_bytes < target {
            let (page, bytes) = residents.active.pop_front().unwrap();
            let values = take_slot(cache, page).unwrap();
            residents.parked.insert(page, values);
            residents.probation.push_back((page, bytes));
            residents.probation_bytes += bytes;
        }
    }

    #[cfg(test)]
    fn decoded_pages(&self) -> usize {
        let residents = self.residents.lock().unwrap();
        residents.active.len() + residents.probation.len()
    }
}

/// A hash index sharing the immutable image backing.
#[derive(Clone)]
pub(crate) struct HashSlots(Data);

impl HashSlots {
    pub(crate) fn new(image: &Image, section: usize) -> Self {
        Self(image.section(section))
    }

    pub(super) fn as_slice(&self) -> &[u64] {
        bytemuck::cast_slice(self.0.bytes())
    }
}

#[cfg(test)]
impl HashSlots {
    /// The hash index `slots`, held in memory.
    pub(crate) fn owned(slots: Vec<u64>) -> Self {
        Self(Data::U64(std::sync::Arc::new(slots)))
    }
}

/// A dense `u32` index sharing the immutable image backing (e.g. `DECL_INDEX`).
#[derive(Clone)]
pub(crate) struct DenseIndex(Data);

impl DenseIndex {
    pub(crate) fn new(image: &Image, section: usize) -> Self {
        Self(image.section(section))
    }

    pub(super) fn as_slice(&self) -> &[u32] {
        bytemuck::cast_slice(self.0.bytes())
    }
}

/// Sentinel row value for declarations owned by a non-native/base module (no section-local row).
pub(crate) const NO_DECLARATION_ROW: u32 = u32::MAX;

/// Immutable mmap-backed declaration ownership `(ordinal, row)` table indexed via `DECL_INDEX`.
struct MappedOwnerBase {
    decl_index: DenseIndex,
    owners: Data,
    range: Range<usize>,
    len: usize,
}

impl MappedOwnerBase {
    #[inline]
    fn get(&self, name: u32) -> Option<(u32, u32)> {
        let slot = *self.decl_index.as_slice().get(name as usize)?;
        if slot == 0 {
            return None;
        }
        let record = (slot - 1) as usize;
        if record >= self.len {
            return None;
        }
        let words: &[u32] = bytemuck::cast_slice(&self.owners.bytes()[self.range.clone()]);
        let off = record.checked_mul(2)?;
        let ordinal = *words.get(off)?;
        let row = *words.get(off.checked_add(1)?)?;
        Some((ordinal, row))
    }
}

#[derive(Clone)]
struct OwnerUndo {
    entries: Vec<(u32, Option<(u32, u32)>)>,
    checkpoints: Vec<(usize, usize)>,
}

/// Unified declaration ownership `(ordinal, row)` map backed by mmap'd `DECL_INDEX` + `BOOTSTRAP`
/// for image declarations and a small local overlay for tail modules, with checkpoint/rollback.
#[derive(Clone, Default)]
pub(crate) struct OwnerMap {
    base: Option<Arc<MappedOwnerBase>>,
    local: FxHashMap<u32, (u32, u32)>,
    len: usize,
    undo: Option<OwnerUndo>,
}

impl OwnerMap {
    pub(crate) fn from_mapped(
        decl_index: DenseIndex,
        owners: Data,
        range: Range<usize>,
        len: usize,
    ) -> Self {
        assert_eq!(range.len(), len.checked_mul(8).expect("owner table size overflow"));
        assert!(range.end <= owners.bytes().len(), "owner table range out of bounds");
        let _check: &[u32] = bytemuck::cast_slice(&owners.bytes()[range.clone()]);
        Self {
            base: Some(Arc::new(MappedOwnerBase { decl_index, owners, range, len })),
            local: FxHashMap::default(),
            len,
            undo: None,
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        if self.base.is_none() { self.local.len() } else { self.len }
    }

    #[inline]
    pub(crate) fn lookup_entry(&self, name: u32) -> Option<(u32, u32)> {
        if let Some(&v) = self.local.get(&name) {
            return Some(v);
        }
        self.base.as_ref()?.get(name)
    }

    #[inline]
    pub(crate) fn owner(&self, name: u32) -> Option<u32> {
        self.lookup_entry(name).map(|(o, _)| o)
    }

    #[inline]
    pub(crate) fn declaration_row(&self, name: u32) -> Option<(u32, u32)> {
        self.lookup_entry(name).and_then(|(o, r)| (r != NO_DECLARATION_ROW).then_some((o, r)))
    }

    #[inline]
    pub(crate) fn contains_key(&self, name: u32) -> bool {
        self.lookup_entry(name).is_some()
    }

    #[inline]
    pub(crate) fn insert(&mut self, name: u32, value: (u32, u32)) {
        if self.base.is_none() && self.undo.is_none() {
            self.local.insert(name, value);
            return;
        }
        let existed = self.contains_key(name);
        if self.base.is_some() && !existed {
            self.len += 1;
        }
        let old = self.local.insert(name, value);
        if let Some(undo) = &mut self.undo {
            undo.entries.push((name, old));
        }
    }

    pub(crate) fn begin(&mut self) {
        let len = self.len;
        let undo = self.undo.get_or_insert_with(|| OwnerUndo {
            entries: Vec::new(),
            checkpoints: Vec::new(),
        });
        undo.checkpoints.push((undo.entries.len(), len));
    }

    pub(crate) fn commit(&mut self) {
        let Some(undo) = &mut self.undo else {
            panic!("commit without checkpoint");
        };
        undo.checkpoints.pop().expect("commit without checkpoint");
        if undo.checkpoints.is_empty() {
            self.undo = None;
        }
    }

    pub(crate) fn rollback(&mut self) {
        let Some(undo) = &mut self.undo else {
            panic!("rollback without checkpoint");
        };
        let (mark, old_len) = undo.checkpoints.pop().expect("rollback without checkpoint");
        while undo.entries.len() > mark {
            let (key, old) = undo.entries.pop().unwrap();
            match old {
                Some(v) => {
                    self.local.insert(key, v);
                }
                None => {
                    self.local.remove(&key);
                }
            }
        }
        self.len = old_len;
        if undo.checkpoints.is_empty() {
            self.undo = None;
        }
    }

    #[cfg(test)]
    pub(crate) fn declaration_rows_count(&self) -> usize {
        let base_rows = self.base.as_ref().map_or(0, |b| {
            let words: &[u32] = bytemuck::cast_slice(&b.owners.bytes()[b.range.clone()]);
            (0..b.len).filter(|&i| words[i * 2 + 1] != NO_DECLARATION_ROW).count()
        });
        let mut count = base_rows;
        for (&name, &(_, row)) in &self.local {
            let had_row = self
                .base
                .as_ref()
                .and_then(|b| b.get(name))
                .is_some_and(|(_, r)| r != NO_DECLARATION_ROW);
            if had_row && row == NO_DECLARATION_ROW {
                count -= 1;
            } else if !had_row && row != NO_DECLARATION_ROW {
                count += 1;
            }
        }
        count
    }
}

/// Section-local row tables backed by the immutable stock image registry or exact-sized packed bytes.
pub(crate) struct MappedArtifactRows {
    pub(crate) data: Data,
    pub(crate) names: Range<usize>,
    pub(crate) levels: Range<usize>,
    pub(crate) terms: Range<usize>,
    pub(crate) declarations: Range<usize>,
    pub(crate) name_bound: usize,
    pub(crate) level_bound: usize,
    pub(crate) term_bound: usize,
}

impl MappedArtifactRows {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn from_owned(
        names: &[u32],
        levels: &[u32],
        level_parameters: &[bool],
        terms: &[u32],
        declarations: &[u32],
        display_names: &[u32],
        addresses: &[([u8; 32], u32)],
        name_bound: usize,
        level_bound: usize,
        term_bound: usize,
    ) -> Self {
        assert_eq!(levels.len(), level_parameters.len());
        assert_eq!(declarations.len(), display_names.len());
        assert_eq!(declarations.len(), addresses.len());
        let names_bytes = names.len().checked_mul(4).expect("artifact names size overflow");
        let levels_bytes = levels.len().checked_mul(5).expect("artifact levels size overflow");
        let terms_bytes = terms.len().checked_mul(4).expect("artifact terms size overflow");
        let decls_bytes = declarations.len().checked_mul(44).expect("artifact decls size overflow");
        let total = 16usize
            .checked_add(names_bytes)
            .and_then(|n| n.checked_add(levels_bytes))
            .and_then(|n| n.checked_add(terms_bytes))
            .and_then(|n| n.checked_add(decls_bytes))
            .expect("artifact table size overflow");
        let mut buf = Vec::with_capacity(total);
        buf.extend_from_slice(&u32::try_from(names.len()).expect("name count").to_le_bytes());
        let names_start = buf.len();
        for &id in names {
            buf.extend_from_slice(&id.to_le_bytes());
        }
        let names_range = names_start..buf.len();

        buf.extend_from_slice(&u32::try_from(levels.len()).expect("level count").to_le_bytes());
        let levels_start = buf.len();
        for (&id, &has_param) in levels.iter().zip(level_parameters) {
            buf.extend_from_slice(&id.to_le_bytes());
            buf.push(u8::from(has_param));
        }
        let levels_range = levels_start..buf.len();

        buf.extend_from_slice(&u32::try_from(terms.len()).expect("term count").to_le_bytes());
        let terms_start = buf.len();
        for &id in terms {
            buf.extend_from_slice(&id.to_le_bytes());
        }
        let terms_range = terms_start..buf.len();

        buf.extend_from_slice(&u32::try_from(declarations.len()).expect("decl count").to_le_bytes());
        let decls_start = buf.len();
        for ((&name, &display), (address, member)) in
            declarations.iter().zip(display_names).zip(addresses)
        {
            buf.extend_from_slice(&name.to_le_bytes());
            buf.extend_from_slice(&display.to_le_bytes());
            buf.extend_from_slice(address);
            buf.extend_from_slice(&member.to_le_bytes());
        }
        let decls_range = decls_start..buf.len();
        debug_assert_eq!(buf.len(), total);

        Self {
            data: Data::Bytes(Arc::new(buf)),
            names: names_range,
            levels: levels_range,
            terms: terms_range,
            declarations: decls_range,
            name_bound,
            level_bound,
            term_bound,
        }
    }

    pub(crate) fn declaration_count(&self) -> usize {
        self.declarations.len() / 44
    }

    fn row(&self, table: &Range<usize>, width: usize, index: usize) -> Option<&[u8]> {
        if index >= table.len() / width {
            return None;
        }
        let start = table.start + index * width;
        Some(&self.data.bytes()[start..start + width])
    }

    pub(crate) fn name(&self, index: usize) -> Option<u32> {
        let id = artifact_id(self.row(&self.names, 4, index)?);
        ((id as usize) < self.name_bound).then_some(id)
    }

    pub(crate) fn level(&self, index: usize) -> Option<(u32, bool)> {
        let row = self.row(&self.levels, 5, index)?;
        let id = artifact_id(row);
        if id as usize >= self.level_bound || row[4] > 1 {
            return None;
        }
        Some((id, row[4] == 1))
    }

    pub(crate) fn term(&self, index: usize) -> Option<u32> {
        let id = artifact_id(self.row(&self.terms, 4, index)?);
        ((id as usize) < self.term_bound).then_some(id)
    }

    pub(crate) fn declaration(&self, index: usize) -> Option<u32> {
        Some(artifact_id(self.row(&self.declarations, 44, index)?))
    }

    pub(crate) fn address(&self, index: usize) -> Option<([u8; 32], u32)> {
        let row = self.row(&self.declarations, 44, index)?;
        let mut digest = [0; 32];
        digest.copy_from_slice(&row[8..40]);
        Some((digest, artifact_id(&row[40..])))
    }

    pub(crate) fn encoded_tables(&self) -> &[u8] {
        &self.data.bytes()[self.names.start - 4..self.declarations.end]
    }
}

fn artifact_id(bytes: &[u8]) -> u32 {
    u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn probationary_hit_keeps_the_allocation_and_survives_eviction() {
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        let mut pages = Pages::new(image, 8 * PAGE, |_, i| i, std::mem::size_of_val);
        for i in 0..8 {
            assert_eq!(*pages.get(i * PAGE), i * PAGE);
        }
        let page_bytes = PAGE * size_of::<usize>();
        let first = std::ptr::from_ref(pages.get(0));
        pages.trim(8 * page_bytes);
        assert!(pages.cache.cache[0].get().unwrap()[0].get().is_none());
        assert_eq!(std::ptr::from_ref(pages.get(0)), first);
        pages.trim(7 * page_bytes);
        assert_eq!(pages.decoded_pages(), 7);
        assert_eq!(std::ptr::from_ref(pages.get(0)), first);
        assert_eq!(pages.bytes(), 7 * page_bytes);
        assert_eq!(*pages.get(PAGE), PAGE);
        assert_eq!(pages.bytes(), 8 * page_bytes);
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 0);
        assert_eq!(pages.bytes(), 0);
    }

    #[test]
    fn shared_pages_decode_once_and_are_not_trimmed_under_a_reader() {
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        let mut pages = Pages::new(image, 4 * PAGE, |_, i| 3 * i, std::mem::size_of_val);
        let reader = pages.share();
        assert!(pages.is_shared() && reader.is_shared());
        let first = std::ptr::from_ref(reader.get(PAGE + 1));
        assert_eq!(*reader.get(PAGE + 1), 3 * (PAGE + 1));
        assert_eq!(std::ptr::from_ref(pages.get(PAGE + 1)), first);
        assert_eq!(pages.decoded_pages(), 1);
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 1);
        assert_eq!(std::ptr::from_ref(reader.get(PAGE + 1)), first);
        let fresh = pages.renewed();
        assert_eq!((fresh.decoded_pages(), *fresh.get(2)), (0, 6));
        drop(reader);
        assert!(!pages.is_shared());
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 0);
    }

    #[test]
    fn two_level_directory_allocates_sub_blocks_on_demand() {
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        let total = 100_000usize;
        let mut pages = Pages::new(image, total, |_, i| i * 7 + 1, std::mem::size_of_val);
        let expected_super = total.div_ceil(PAGE).div_ceil(SUPER_PAGES);
        assert_eq!(pages.cache.cache.len(), expected_super);
        assert!(pages.cache.cache.iter().all(|s| s.get().is_none()));
        // Touch first, middle, and very last record (partial trailing page and partial trailing super-block).
        for idx in [0, 50_000, total - 1] {
            assert_eq!(*pages.get(idx), idx * 7 + 1);
        }
        let populated = pages.cache.cache.iter().filter(|s| s.get().is_some()).count();
        assert_eq!(populated, 3);
        assert_eq!(pages.decoded_pages(), 3);
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 0);
        assert_eq!(pages.bytes(), 0);
        assert_eq!(*pages.get(total - 1), (total - 1) * 7 + 1);
    }

    #[test]
    fn owner_map_mapped_overlay_and_rollback_roundtrip() {
        // DECL_INDEX: name 1 -> record 0 (slot 1), name 3 -> record 1 (slot 2), others 0.
        let decl_index = DenseIndex(Data::U32(Arc::new(vec![0, 1, 0, 2, 0])));
        // Owners: record 0 -> (mod 10, row 0), record 1 -> (mod 20, NO_DECLARATION_ROW).
        let owners_data = Data::U32(Arc::new(vec![10, 0, 20, NO_DECLARATION_ROW]));
        let mut map = OwnerMap::from_mapped(decl_index, owners_data, 0..16, 2);
        assert_eq!(map.len(), 2);
        assert_eq!(map.owner(0), None);
        assert_eq!(map.owner(1), Some(10));
        assert_eq!(map.declaration_row(1), Some((10, 0)));
        assert_eq!(map.owner(3), Some(20));
        assert_eq!(map.declaration_row(3), None);
        assert_eq!(map.declaration_rows_count(), 1);

        map.begin();
        map.insert(2, (30, 5));
        assert_eq!(map.len(), 3);
        assert_eq!(map.declaration_row(2), Some((30, 5)));
        assert_eq!(map.declaration_rows_count(), 2);
        map.begin();
        map.insert(4, (30, NO_DECLARATION_ROW));
        assert_eq!(map.len(), 4);
        assert_eq!(map.owner(4), Some(30));
        assert_eq!(map.declaration_row(4), None);
        map.rollback();
        assert_eq!(map.len(), 3);
        assert_eq!(map.owner(4), None);
        map.commit();
        assert_eq!(map.len(), 3);
        assert_eq!(map.declaration_row(2), Some((30, 5)));
    }

    #[test]
    fn mapped_artifact_rows_from_owned_roundtrips_tables() {
        let addr = ([7u8; 32], 3u32);
        let rows = MappedArtifactRows::from_owned(
            &[1, 4],
            &[0, 2],
            &[false, true],
            &[5, 6, 7],
            &[4],
            &[1],
            &[addr],
            10,
            10,
            10,
        );
        assert_eq!(rows.name(0), Some(1));
        assert_eq!(rows.name(1), Some(4));
        assert_eq!(rows.name(2), None);
        assert_eq!(rows.level(0), Some((0, false)));
        assert_eq!(rows.level(1), Some((2, true)));
        assert_eq!(rows.level(2), None);
        assert_eq!(rows.term(0), Some(5));
        assert_eq!(rows.term(2), Some(7));
        assert_eq!(rows.term(3), None);
        assert_eq!(rows.declaration_count(), 1);
        assert_eq!(rows.declaration(0), Some(4));
        assert_eq!(rows.address(0), Some(addr));
        assert_eq!(rows.encoded_tables().len(), 4 + 8 + 4 + 10 + 4 + 12 + 4 + 44);
    }
}
