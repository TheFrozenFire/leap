//! An exact memo keyed by a term and a small tag (a transparency, a flag), by linear probing. Whether it holds an entry
//! depends on the keys put since it was last emptied alone, not on term numbering or on what the process did before, as
//! a direct-mapped table's collisions would (ideas/heartbeats.md, rule 6): it grows at half load, and once it holds
//! [`MAX_ENTRIES`] it forgets them all, both by its count of entries.

/// The bits of a new memo.
const MIN_BITS: u32 = 10;
/// The bits a memo keeps when it is cleared; a larger one goes back to [`MIN_BITS`].
const KEEP_BITS: u32 = 12;
/// The entries at which a memo forgets them all rather than grow.
const MAX_ENTRIES: usize = 1 << 19;

pub(crate) struct IdMemo<V: Copy> {
    slots: Box<[(u64, u32, V)]>,
    shift: u32,
    generation: u32,
    len: usize,
}

impl<V: Copy + Default> IdMemo<V> {
    pub(crate) fn new() -> Self {
        IdMemo { slots: Box::new([]), shift: 64, generation: 1, len: 0 }
    }
    #[cfg(test)]
    pub(crate) fn slots_ptr(&self) -> *const () {
        self.slots.as_ptr().cast()
    }
    fn with_bits(bits: u32) -> Self {
        IdMemo { slots: vec![(0, 0, V::default()); 1 << bits].into_boxed_slice(), shift: 64 - bits, generation: 1, len: 0 }
    }
    /// Forget every entry.
    #[inline]
    pub(crate) fn clear(&mut self) {
        if self.slots.len() > 1 << KEEP_BITS {
            *self = Self::new();
        } else if !self.slots.is_empty() {
            self.forget();
        }
    }
    fn forget(&mut self) {
        self.len = 0;
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill((0, 0, V::default()));
            self.generation = 1;
        }
    }
    #[inline]
    fn slot(&self, key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }
    #[inline]
    pub(crate) fn get(&self, key: u64) -> Option<V> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut i = self.slot(key);
        loop {
            let (k, g, v) = self.slots[i];
            if g != self.generation {
                return None;
            }
            if k == key {
                return Some(v);
            }
            i = (i + 1) & mask;
        }
    }
    /// Set `key`'s entry, replacing the one it has.
    #[inline]
    pub(crate) fn put(&mut self, key: u64, v: V) {
        if self.slots.is_empty() {
            *self = Self::with_bits(MIN_BITS);
        }
        let mask = self.slots.len() - 1;
        let mut i = self.slot(key);
        loop {
            let (k, g, _) = self.slots[i];
            if g != self.generation {
                break;
            }
            if k == key {
                self.slots[i] = (key, self.generation, v);
                return;
            }
            i = (i + 1) & mask;
        }
        if 2 * (self.len + 1) > self.slots.len() {
            self.make_room();
            return self.put(key, v);
        }
        self.slots[i] = (key, self.generation, v);
        self.len += 1;
    }
    #[inline(never)]
    fn make_room(&mut self) {
        if self.len >= MAX_ENTRIES {
            self.forget();
            return;
        }
        let bits = 64 - self.shift + 1;
        let old = std::mem::replace(self, Self::with_bits(bits));
        for (k, g, v) in old.slots.iter().copied() {
            if g == old.generation {
                self.put(k, v);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{IdMemo, MAX_ENTRIES};

    #[test]
    fn keeps_every_entry_until_cleared() {
        let mut m: IdMemo<u32> = IdMemo::new();
        for k in 0..100_000u64 {
            m.put(k * 7, k as u32);
        }
        assert!((0..100_000u64).all(|k| m.get(k * 7) == Some(k as u32)));
        m.put(7, 5);
        assert_eq!(m.get(7), Some(5));
        m.clear();
        assert_eq!(m.get(7), None);
    }

    #[test]
    fn forgets_everything_at_its_bound_and_shrinks_when_cleared() {
        let mut m: IdMemo<u32> = IdMemo::new();
        for k in 0..MAX_ENTRIES as u64 {
            m.put(k, 1);
        }
        assert_eq!(m.get(0), Some(1));
        m.put(u64::MAX, 2);
        assert_eq!((m.get(0), m.get(u64::MAX)), (None, Some(2)));
        assert_eq!(m.slots.len(), 2 * MAX_ENTRIES);
        m.clear();
        assert_eq!(m.slots.len(), 0);
    }
}
