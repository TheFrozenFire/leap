//! Declaration-local term caches, keyed by term, transparency and whnf configuration (Lean's `configKey`), with packed
//! matcher argument lists.
use super::Transparency;
use crate::expr::Expr;
use rustc_hash::FxHashMap;

/// A key: the term, the transparency and the whnf configuration's bits (`Cfg::whnf_bits`, 0 for the default one).
pub type TermKey = (Expr, Transparency, u32);

/// The default configuration's entries partitioned by transparency, the others' together.
pub struct TermCache<V> {
    default: [FxHashMap<Expr, V>; 6],
    variant: FxHashMap<TermKey, V>,
}

impl<V> Default for TermCache<V> {
    fn default() -> Self { Self { default: std::array::from_fn(|_| FxHashMap::default()), variant: FxHashMap::default() } }
}

impl<V> TermCache<V> {
    #[inline]
    pub fn get(&self, key: &TermKey) -> Option<&V> {
        if key.2 == 0 { self.default[key.1 as usize].get(&key.0) } else { self.variant.get(key) }
    }

    #[inline]
    pub fn insert(&mut self, key: TermKey, value: V) {
        if key.2 == 0 { self.default[key.1 as usize].insert(key.0, value); } else { self.variant.insert(key, value); }
    }

    pub fn clear(&mut self) {
        for map in &mut self.default { crate::shared::clear_map(map); }
        crate::shared::clear_map(&mut self.variant);
    }
}

#[derive(Default)]
pub struct MatcherCache {
    choices: TermCache<Choice>,
    args: Vec<Expr>,
}

struct Choice {
    start: usize,
    /// Argument count, or the stuck expression ID when there is no alternative.
    len_or_stuck: u32,
    alternative: u32,
}

impl MatcherCache {
    pub fn get(&self, key: &TermKey) -> Option<Result<(usize, &[Expr]), Expr>> {
        let choice = self.choices.get(key)?;
        Some(if choice.alternative == u32::MAX {
            Err(Expr(choice.len_or_stuck))
        } else {
            Ok((choice.alternative as usize, &self.args[choice.start..choice.start + choice.len_or_stuck as usize]))
        })
    }

    pub fn insert(&mut self, key: TermKey, choice: Result<(usize, &[Expr]), Expr>) {
        let start = self.args.len();
        let (alternative, len_or_stuck) = match choice {
            Ok((alternative, args)) => {
                // A matcher's alternatives and their arguments are bounded by its application arity.
                let alternative = u32::try_from(alternative).expect("matcher alternative index");
                let len = u32::try_from(args.len()).expect("matcher argument count");
                self.args.extend_from_slice(args);
                (alternative, len)
            }
            Err(stuck) => (u32::MAX, stuck.0),
        };
        self.choices.insert(key, Choice { alternative, start, len_or_stuck });
    }

    pub fn clear(&mut self) {
        self.choices.clear();
        crate::shared::clear_vec(&mut self.args);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transparency_and_configuration_partitions_keep_distinct_results_and_clear_together() {
        let mut cache = TermCache::default();
        let modes = [Transparency::None, Transparency::Reducible, Transparency::Instances,
            Transparency::Implicit, Transparency::Default, Transparency::All];
        for (i, &mode) in modes.iter().enumerate() {
            for cfg in [0, 5] {
                assert_eq!(cache.get(&(Expr(7), mode, cfg)), None);
                cache.insert((Expr(7), mode, cfg), 2 * i + cfg as usize);
            }
        }
        for (i, &mode) in modes.iter().enumerate() {
            for cfg in [0, 5] { assert_eq!(cache.get(&(Expr(7), mode, cfg)), Some(&(2 * i + cfg as usize))); }
            assert_eq!(cache.get(&(Expr(7), mode, 1)), None);
        }
        cache.clear();
        for mode in modes { for cfg in [0, 5] { assert_eq!(cache.get(&(Expr(7), mode, cfg)), None); } }
    }

    #[test]
    fn packed_choices_preserve_stuck_empty_and_nonempty_results() {
        let mut cache = MatcherCache::default();
        for round in 0..3 {
            for i in 0..2048 {
                let key = (Expr(i), Transparency::Default, 0);
                assert!(cache.get(&key).is_none());
                let args = [Expr(i + 1), Expr(i + 2)];
                let choice = match i % 3 { 0 => Err(Expr(i + 3)), 1 => Ok((2, &[][..])), _ => Ok((3, &args[..])) };
                cache.insert(key, choice);
            }
            for i in 0..2048 {
                let key = (Expr(i), Transparency::Default, 0);
                let args = [Expr(i + 1), Expr(i + 2)];
                let expected = match i % 3 { 0 => Err(Expr(i + 3)), 1 => Ok((2, &[][..])), _ => Ok((3, &args[..])) };
                assert_eq!(cache.get(&key), Some(expected), "round {round}, key {i}");
                assert!(cache.get(&(Expr(i), Transparency::Reducible, 0)).is_none());
                assert!(cache.get(&(Expr(i), Transparency::Default, 1)).is_none());
            }
            cache.clear();
        }
    }
}
