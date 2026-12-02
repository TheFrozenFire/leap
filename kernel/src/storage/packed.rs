//! Trusted packed-page implementation. A Pages<T> denotes one immutable
//! sequence; get(i) returns its ith value, independently of page-cache state.
//! Decoder function pointers and OnceLock initialization stay behind this API.
use crate::flat::{Data, Image};
use rustc_hash::FxHashMap;
use std::{
    collections::VecDeque,
    ops::Range,
    sync::{Arc, Mutex, OnceLock},
};

// Isolated lookups should decode only a small run of neighboring records.
const PAGE: usize = 64;
struct Residents<T> {
    bytes: usize,
    active: VecDeque<(usize, usize)>,
    // The oldest active pages pass through probation before eviction. Clearing
    // their OnceLocks makes the first reuse observable without taxing hot hits.
    probation: VecDeque<(usize, usize)>,
    probation_bytes: usize,
    parked: FxHashMap<usize, Box<[T]>>,
}

pub(crate) struct Pages<T> {
    residents: Mutex<Residents<T>>,
    decoded_bytes: fn(&[T]) -> usize,
    image: Arc<Image>,
    len: usize,
    cache: Box<[OnceLock<Box<[T]>>]>,
    decode: fn(&Image, usize) -> T,
}
impl<T> Pages<T> {
    pub(crate) fn new(
        image: Arc<Image>,
        len: usize,
        decode: fn(&Image, usize) -> T,
        decoded_bytes: fn(&[T]) -> usize,
    ) -> Self {
        Self {
            image,
            len,
            residents: Mutex::new(Residents {
                bytes: 0,
                active: VecDeque::new(),
                probation: VecDeque::new(),
                probation_bytes: 0,
                parked: FxHashMap::default(),
            }),
            decoded_bytes,
            cache: (0..len.div_ceil(PAGE)).map(|_| OnceLock::new()).collect(),
            decode,
        }
    }
    #[inline]
    pub(crate) fn get(&self, i: usize) -> &T {
        let page = i / PAGE;
        let values = self.cache[page].get_or_init(|| self.decode_page(page));
        &values[i % PAGE]
    }
    /// Decode record `i` directly from the image without populating the page cache.
    pub(crate) fn decode_uncached(&self, i: usize) -> T {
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
    pub(crate) fn bytes(&self) -> usize {
        self.residents.lock().unwrap().bytes
    }

    pub(crate) fn trim(&mut self, limit: usize) {
        let residents = self.residents.get_mut().unwrap();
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
                self.cache[page].take();
                residents.bytes -= bytes;
            }
        }
        // Keep one quarter of the budget available for observing reuse between
        // sweeps. Only exclusive access can move an initialized slot to probation.
        let target = residents.bytes / 4;
        while residents.probation_bytes < target {
            let (page, bytes) = residents.active.pop_front().unwrap();
            let values = self.cache[page].take().unwrap();
            residents.parked.insert(page, values);
            residents.probation.push_back((page, bytes));
            residents.probation_bytes += bytes;
        }
    }

    #[cfg(test)]
    pub(crate) fn decoded_pages(&self) -> usize {
        let residents = self.residents.lock().unwrap();
        residents.active.len() + residents.probation.len()
    }
}

/// A hash index sharing the immutable image backing.
pub(crate) struct HashSlots(Data);

impl HashSlots {
    pub(crate) fn new(image: &Image, section: usize) -> Self {
        Self(image.section(section))
    }

    pub(super) fn as_slice(&self) -> &[u64] {
        bytemuck::cast_slice(self.0.bytes())
    }
}

/// Section-local row tables backed by the immutable stock image registry.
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
        assert!(pages.cache[0].get().is_none());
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
}
