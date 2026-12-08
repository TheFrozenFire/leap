//! Addresses of immutable converted objects whose owners made them persistent. Runtime allocations are
//! eight-byte aligned; each bitmap covers a 4 KiB address range without retaining the objects themselves.
#![forbid(unsafe_code)]
use rustc_hash::FxHashMap;

use std::cell::Cell;

pub(super) struct Persistent {
    pages: FxHashMap<usize, [u64; 8]>,
    len: usize,
    last_miss: Cell<usize>,
    last_hit_page: Cell<usize>,
    last_hit_bits: Cell<[u64; 8]>,
}

impl Default for Persistent {
    fn default() -> Self {
        Self {
            pages: FxHashMap::default(),
            len: 0,
            last_miss: Cell::new(usize::MAX),
            last_hit_page: Cell::new(usize::MAX),
            last_hit_bits: Cell::new([0; 8]),
        }
    }
}

impl Persistent {
    pub(super) fn len(&self) -> usize { self.len }

    #[inline(always)]
    pub(super) fn contains(&self, address: usize) -> bool {
        debug_assert_eq!(address & 7, 0);
        if self.pages.is_empty() { return false; }
        let page_key = address >> 12;
        if page_key == self.last_miss.get() { return false; }
        let bit = address >> 3 & 511;
        if page_key == self.last_hit_page.get() {
            return self.last_hit_bits.get()[bit >> 6] & (1 << (bit & 63)) != 0;
        }
        self.contains_slow(page_key, bit)
    }

    #[inline(never)]
    fn contains_slow(&self, page_key: usize, bit: usize) -> bool {
        if let Some(&page) = self.pages.get(&page_key) {
            self.last_hit_page.set(page_key);
            self.last_hit_bits.set(page);
            page[bit >> 6] & (1 << (bit & 63)) != 0
        } else {
            self.last_miss.set(page_key);
            false
        }
    }

    pub(super) fn insert(&mut self, address: usize) -> bool {
        debug_assert_eq!(address & 7, 0);
        let page_key = address >> 12;
        let bit = address >> 3 & 511;
        let page = self.pages.entry(page_key).or_default();
        let word = &mut page[bit >> 6];
        let mask = 1 << (bit & 63);
        let fresh = *word & mask == 0;
        *word |= mask;
        if fresh {
            self.len += 1;
            if self.last_miss.get() == page_key {
                self.last_miss.set(usize::MAX);
            }
            if self.last_hit_page.get() == page_key {
                self.last_hit_bits.set(*page);
            }
        }
        fresh
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aligned_addresses_keep_distinct_bits_across_sparse_pages() {
        let mut addresses = Persistent::default();
        let mut expected = rustc_hash::FxHashSet::default();
        let mut seed = 0x123456789abcdefusize;
        let mut samples = vec![0, 8, 504, 512, 4088, 4096, usize::MAX & !7];
        for i in 0..8192 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            samples.push(if i % 2 == 0 { seed & !7 } else { seed & 0xfff8 });
        }
        for &address in &samples {
            assert_eq!(addresses.contains(address), expected.contains(&address));
            assert_eq!(addresses.insert(address), expected.insert(address));
            assert_eq!(addresses.len(), expected.len());
            assert!(addresses.contains(address));
        }
        for &address in &samples {
            for bit in 0..512 {
                let adjacent = address & !4095 | bit * 8;
                assert_eq!(addresses.contains(adjacent), expected.contains(&adjacent));
            }
        }
    }
}
