//! An open-addressing hash table for keys packed into a `u64`.
//!
//! Lookups hash with one multiplication and probe linearly through slots that
//! hold key and value side by side, so a hit usually touches one cache line.
//! `u64::MAX` marks an empty slot and is not a valid key. The table stays at
//! most three quarters full; clearing keeps the allocation.

const EMPTY: u64 = u64::MAX;
const MIN_SLOTS: usize = 1 << 10;

pub struct Table<T: Copy> {
    slots: Vec<(u64, T)>,
    len: usize,
    /// The length at which the table grows.
    limit: usize,
    shift: u32,
    filler: T,
}

/// Where a lookup ended: the value found, or the empty slot to insert into.
pub enum Probe<T> {
    Found(T),
    Vacant(usize),
}

#[inline]
pub fn pack(a: u32, b: u32) -> u64 {
    (u64::from(a) << 32) | u64::from(b)
}

impl<T: Copy + Default> Default for Table<T> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            limit: 0,
            shift: 64,
            filler: T::default(),
        }
    }
}

impl<T: Copy + Default> Table<T> {
    #[inline]
    fn home(&self, key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }

    /// Look `key` up; on a miss, return the slot `insert_at` fills, valid
    /// until the next insertion.
    #[inline(always)]
    pub fn probe(&mut self, key: u64) -> Probe<T> {
        debug_assert!(key != EMPTY);
        if self.len >= self.limit {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut i = self.home(key);
        loop {
            let (k, v) = self.slots[i];
            if k == key {
                return Probe::Found(v);
            }
            if k == EMPTY {
                return Probe::Vacant(i);
            }
            i = (i + 1) & mask;
        }
    }

    #[inline(always)]
    pub fn insert_at(&mut self, slot: usize, key: u64, value: T) {
        debug_assert!(self.slots[slot].0 == EMPTY);
        self.slots[slot] = (key, value);
        self.len += 1;
    }

    #[inline(always)]
    pub fn get(&self, key: u64) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut i = self.home(key);
        loop {
            let (k, v) = self.slots[i];
            if k == key {
                return Some(v);
            }
            if k == EMPTY {
                return None;
            }
            i = (i + 1) & mask;
        }
    }

    pub fn insert(&mut self, key: u64, value: T) {
        match self.probe(key) {
            Probe::Found(_) => {
                let mask = self.slots.len() - 1;
                let mut i = self.home(key);
                while self.slots[i].0 != key {
                    i = (i + 1) & mask;
                }
                self.slots[i].1 = value;
            }
            Probe::Vacant(slot) => self.insert_at(slot, key, value),
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn clear(&mut self) {
        if self.len > 0 {
            let filler = self.filler;
            self.slots.fill((EMPTY, filler));
            self.len = 0;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let size = (2 * self.slots.len()).max(MIN_SLOTS);
        let old = std::mem::replace(&mut self.slots, vec![(EMPTY, self.filler); size]);
        self.shift = 64 - size.trailing_zeros();
        self.limit = size / 4 * 3;
        let mask = size - 1;
        for (k, v) in old {
            if k != EMPTY {
                let mut i = self.home(k);
                while self.slots[i].0 != EMPTY {
                    i = (i + 1) & mask;
                }
                self.slots[i] = (k, v);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn behaves_like_a_map() {
        let mut t = Table::<u32>::default();
        let mut m = std::collections::HashMap::new();
        let mut x: u64 = 1;
        for i in 0..20_000u32 {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let key = x % 5000;
            match t.probe(key) {
                Probe::Found(v) => assert_eq!(Some(&v), m.get(&key)),
                Probe::Vacant(slot) => {
                    assert!(!m.contains_key(&key));
                    t.insert_at(slot, key, i);
                    m.insert(key, i);
                }
            }
            assert_eq!(t.get(key), m.get(&key).copied());
        }
        assert_eq!(t.len(), m.len());
        t.clear();
        assert_eq!(t.len(), 0);
        assert_eq!(t.get(1), None);
    }
}
