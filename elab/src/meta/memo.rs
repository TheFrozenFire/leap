//! An exact memo keyed by a term and a small tag (a transparency, a flag), by linear probing. It keeps every entry
//! until it is cleared, so whether a computation is done again depends on the terms alone, not on term numbering or
//! on what the process did before, as a direct-mapped table's collisions would (ideas/heartbeats.md, rule 6).

/// The slots a key's probe may take before the memo grows.
const PROBE: usize = 8;
/// The bits of a new memo.
const MIN_BITS: u32 = 14;

pub(crate) struct IdMemo<V: Copy> {
    slots: Box<[(u64, u32, V)]>,
    shift: u32,
    generation: u32,
}

impl<V: Copy + Default> IdMemo<V> {
    pub(crate) fn new() -> Self {
        IdMemo { slots: vec![(0, 0, V::default()); 1 << MIN_BITS].into_boxed_slice(), shift: 64 - MIN_BITS, generation: 1 }
    }
    /// Forget every entry.
    #[inline]
    pub(crate) fn clear(&mut self) {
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
        let mask = self.slots.len() - 1;
        let mut i = self.slot(key);
        for _ in 0..PROBE {
            let (k, g, v) = self.slots[i];
            if g != self.generation {
                return None;
            }
            if k == key {
                return Some(v);
            }
            i = (i + 1) & mask;
        }
        None
    }
    /// Set `key`'s entry, replacing the one it has.
    #[inline]
    pub(crate) fn put(&mut self, key: u64, v: V) {
        let mask = self.slots.len() - 1;
        let mut i = self.slot(key);
        for _ in 0..PROBE {
            let (k, g, _) = self.slots[i];
            if g != self.generation || k == key {
                self.slots[i] = (key, self.generation, v);
                return;
            }
            i = (i + 1) & mask;
        }
        self.grow();
        self.put(key, v);
    }
    #[inline(never)]
    fn grow(&mut self) {
        let bits = 64 - self.shift + 2;
        let old = std::mem::replace(&mut self.slots, vec![(0, 0, V::default()); 1 << bits].into_boxed_slice());
        self.shift = 64 - bits;
        let generation = self.generation;
        self.generation = 1;
        for (k, g, v) in old.iter().copied() {
            if g == generation {
                self.put(k, v);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::IdMemo;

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
}
