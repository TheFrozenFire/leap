//! Syntactic predicates memoized by term and query: two bits per term in each populated group of 32 IDs.
use crate::expr::Expr;
use rustc_hash::FxHashMap;
use std::hash::Hash;

pub struct BoolCache<K> {
    words: FxHashMap<(u32, K), u64>,
}

impl<K> Default for BoolCache<K> {
    fn default() -> Self { Self { words: FxHashMap::default() } }
}

impl<K: Copy + Eq + Hash> BoolCache<K> {
    #[inline]
    pub fn get(&self, e: Expr, query: K) -> Option<bool> {
        let word = *self.words.get(&(e.0 >> 5, query))?;
        let bits = word >> ((e.0 & 31) * 2) & 3;
        (bits != 0).then_some(bits == 2)
    }

    #[inline]
    pub fn insert(&mut self, e: Expr, query: K, value: bool) {
        let shift = (e.0 & 31) * 2;
        let word = self.words.entry((e.0 >> 5, query)).or_default();
        *word = *word & !(3 << shift) | ((value as u64 + 1) << shift);
    }

    pub fn clear(&mut self) { crate::shared::clear_map(&mut self.words); }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn independent_queries_keep_false_true_and_unknown_across_word_boundaries() {
        let mut memo = BoolCache::default();
        let mut expected = FxHashMap::default();
        let mut random = 1u32;
        for round in 0..3 {
            for i in 0..16384u32 {
                random = random.wrapping_mul(1664525).wrapping_add(1013904223);
                let e = Expr(match i % 4 {
                    0 => i,
                    1 => u32::MAX - i,
                    _ => random,
                });
                let query = (i % 7, random % 3);
                let value = (i + round) % 3 == 0;
                assert_eq!(memo.get(e, query), expected.get(&(e, query)).copied());
                memo.insert(e, query, value);
                expected.insert((e, query), value);
                memo.insert(e, query, !value);
                expected.insert((e, query), !value);
            }
            for (&(e, query), &value) in &expected { assert_eq!(memo.get(e, query), Some(value)); }
            memo.clear();
            for &(e, query) in expected.keys() { assert_eq!(memo.get(e, query), None); }
            expected.clear();
        }
    }
}
