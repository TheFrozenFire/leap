//! A memo over the store's node or level handles, sized by what a checker visits rather than by the store: the handles
//! the store had when the memo started (an image's, a base worker's) are kept in a map of the entries written, the
//! handles made since in a vector.
use rustc_hash::FxHashMap;

/// A total map from the handles below `len` to `T`, `T::default()` where nothing was written. Handles below `start`
/// live in `sparse`, those from `start` in `dense` (`dense.len() == len - start`).
#[derive(Clone)]
pub(crate) struct NodeMemo<T> {
    start: usize,
    dense: Vec<T>,
    sparse: FxHashMap<u32, T>,
}

impl<T> Default for NodeMemo<T> {
    fn default() -> Self {
        Self { start: 0, dense: Vec::new(), sparse: FxHashMap::default() }
    }
}

impl<T: Copy + Default> NodeMemo<T> {
    /// The handles the memo covers: those below it.
    pub(crate) fn len(&self) -> usize {
        self.start + self.dense.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Cover the handles below `len`. An empty memo starts at `len`: every handle that exists now is a sparse one.
    pub(crate) fn cover(&mut self, len: usize) {
        if self.is_empty() {
            self.start = len;
        } else if self.len() < len {
            self.dense.resize(len - self.start, T::default());
        }
    }

    /// The value at `i`, which the memo covers.
    pub(crate) fn get(&self, i: usize) -> T {
        assert!(i < self.len(), "node memo read beyond its handles");
        if i >= self.start {
            self.dense[i - self.start]
        } else {
            self.sparse.get(&(i as u32)).copied().unwrap_or_default()
        }
    }

    /// Write `value` at `i`, which the memo covers, and return what was there.
    pub(crate) fn replace(&mut self, i: usize, value: T) -> T {
        assert!(i < self.len(), "node memo write beyond its handles");
        if i >= self.start {
            std::mem::replace(&mut self.dense[i - self.start], value)
        } else {
            self.sparse.insert(i as u32, value).unwrap_or_default()
        }
    }

    /// Forget the handles from `len` on. Below the memo's start that forgets the sparse handles too: a memo only
    /// saves work, so what it forgets is computed again.
    pub(crate) fn truncate(&mut self, len: usize) {
        if len >= self.len() {
            return;
        }
        if len >= self.start {
            self.dense.truncate(len - self.start);
        } else {
            self.dense = Vec::new();
            self.sparse = FxHashMap::default();
            self.start = len;
        }
    }

    /// The value at every handle the memo covers.
    #[cfg(test)]
    pub(crate) fn values(&self) -> Vec<T> {
        (0..self.len()).map(|i| self.get(i)).collect()
    }

    /// The handles held densely: those made since the memo started.
    #[cfg(test)]
    pub(crate) fn dense_len(&self) -> usize {
        self.dense.len()
    }

    /// Forget every handle: the next `cover` starts the memo afresh.
    pub(crate) fn clear(&mut self) {
        self.start = 0;
        self.dense = Vec::new();
        self.sparse = FxHashMap::default();
    }
}

#[cfg(test)]
mod tests {
    use super::NodeMemo;

    #[test]
    fn a_memo_is_dense_from_where_it_started_and_reads_default_elsewhere() {
        let mut m = NodeMemo::<u8>::default();
        assert!(m.is_empty());
        m.cover(1000);
        assert_eq!(m.len(), 1000);
        assert_eq!(m.dense.len(), 0);
        assert_eq!(m.get(7), 0);
        assert_eq!(m.replace(7, 3), 0);
        assert_eq!(m.get(7), 3);
        m.cover(1010);
        assert_eq!(m.dense.len(), 10);
        assert_eq!(m.replace(1005, 9), 0);
        assert_eq!((m.get(1005), m.get(1004), m.get(7)), (9, 0, 3));
        assert_eq!(m.sparse.len(), 1);
    }

    #[test]
    fn truncating_forgets_the_handles_from_the_length_on_and_below_the_start_all() {
        let mut m = NodeMemo::<bool>::default();
        m.cover(100);
        m.cover(110);
        m.replace(3, true);
        m.replace(50, true);
        m.replace(105, true);
        m.truncate(106);
        assert!(m.get(105));
        m.truncate(105);
        assert_eq!(m.len(), 105);
        m.cover(110);
        assert!(!m.get(105));
        m.truncate(40);
        assert_eq!(m.len(), 40);
        assert!(!m.get(3));
        m.cover(60);
        assert!(!m.get(50));
        m.truncate(0);
        assert!(m.is_empty());
        m.cover(30);
        assert!(!m.get(3));
    }

    #[test]
    fn clearing_starts_the_memo_afresh() {
        let mut m = NodeMemo::<u64>::default();
        m.cover(10);
        m.replace(2, 5);
        m.clear();
        assert!(m.is_empty());
        m.cover(20);
        assert_eq!(m.len(), 20);
        assert_eq!(m.get(2), 0);
    }
}
