//! Immutable prefixes shared by checking workers, with private scratch suffixes.
use rustc_hash::FxHashMap;
use std::{hash::Hash, ops::Index, sync::Arc};
pub struct Arena<T> {
    base: Arc<Vec<T>>,
    tail: Vec<T>,
}
impl<T> Default for Arena<T> {
    fn default() -> Self {
        Self {
            base: Arc::new(Vec::new()),
            tail: Vec::new(),
        }
    }
}
impl<T> Arena<T> {
    pub fn len(&self) -> usize {
        self.base.len() + self.tail.len()
    }
    pub fn push(&mut self, v: T) {
        if self.tail.is_empty()
            && let Some(base) = Arc::get_mut(&mut self.base)
        {
            base.push(v);
            return;
        }
        self.tail.push(v);
    }
    pub fn truncate(&mut self, n: usize) {
        if n >= self.base.len() {
            self.tail.truncate(n - self.base.len());
        } else {
            assert!(self.tail.is_empty());
            Arc::get_mut(&mut self.base)
                .expect("cannot truncate shared input")
                .truncate(n);
        }
    }
    pub fn drain_from(&mut self, n: usize) -> Vec<T> {
        if n >= self.base.len() {
            self.tail.drain(n - self.base.len()..).collect()
        } else {
            assert!(self.tail.is_empty());
            Arc::get_mut(&mut self.base)
                .expect("cannot rewind shared input")
                .drain(n..)
                .collect()
        }
    }
    pub fn fork(&self) -> Self {
        assert!(self.tail.is_empty());
        Self {
            base: self.base.clone(),
            tail: Vec::new(),
        }
    }
}
impl<T> Index<usize> for Arena<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        if i < self.base.len() {
            &self.base[i]
        } else {
            &self.tail[i - self.base.len()]
        }
    }
}
pub struct Interner<K> {
    base: Arc<FxHashMap<K, u32>>,
    tail: FxHashMap<K, u32>,
}
impl<K> Default for Interner<K> {
    fn default() -> Self {
        Self {
            base: Arc::new(FxHashMap::default()),
            tail: FxHashMap::default(),
        }
    }
}
impl<K: Hash + Eq> Interner<K> {
    pub fn get(&self, k: &K) -> Option<&u32> {
        self.tail.get(k).or_else(|| self.base.get(k))
    }
    pub fn insert(&mut self, k: K, v: u32) {
        if let Some(base) = Arc::get_mut(&mut self.base) {
            base.insert(k, v);
        } else {
            self.tail.insert(k, v);
        }
    }
    pub fn remove(&mut self, k: &K) {
        if self.tail.remove(k).is_none() {
            Arc::get_mut(&mut self.base)
                .expect("cannot remove shared term")
                .remove(k);
        }
    }
    pub fn fork(&self) -> Self {
        assert!(self.tail.is_empty());
        Self {
            base: self.base.clone(),
            tail: FxHashMap::default(),
        }
    }
}
