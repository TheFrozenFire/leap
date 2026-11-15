//! Copy-on-write data in immutable environment snapshots.
use std::{ops::{Deref, DerefMut}, rc::Rc};

#[derive(Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(transparent)]
pub struct Shared<T>(Rc<T>);

impl<T> Clone for Shared<T> {
    fn clone(&self) -> Self { Self(self.0.clone()) }
}
impl<T: Default> Default for Shared<T> {
    fn default() -> Self { Self(Rc::new(T::default())) }
}
impl<T> From<T> for Shared<T> {
    fn from(value: T) -> Self { Self(Rc::new(value)) }
}
impl<T> Deref for Shared<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.0 }
}
impl<T: Clone> DerefMut for Shared<T> {
    fn deref_mut(&mut self) -> &mut T { Rc::make_mut(&mut self.0) }
}
impl<'a, T: 'a> IntoIterator for &'a Shared<T> where &'a T: IntoIterator {
    type Item = <&'a T as IntoIterator>::Item;
    type IntoIter = <&'a T as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter { (&**self).into_iter() }
}
impl<'a, T: Clone + 'a> IntoIterator for &'a mut Shared<T> where &'a mut T: IntoIterator {
    type Item = <&'a mut T as IntoIterator>::Item;
    type IntoIter = <&'a mut T as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter { (&mut **self).into_iter() }
}

impl<T, A> FromIterator<A> for Shared<T> where T: FromIterator<A> {
    fn from_iter<I: IntoIterator<Item = A>>(iter: I) -> Self { T::from_iter(iter).into() }
}

/// A flat immutable prefix and a persistent append tail for declaration-time environment snapshots.
#[derive(Clone)]
pub struct AppendVec<T: Clone> {
    base: Shared<Vec<T>>,
    tail: im::Vector<T>,
}

impl<T: Clone> Default for AppendVec<T> {
    fn default() -> Self { Vec::new().into() }
}

impl<T: Clone> From<Vec<T>> for AppendVec<T> {
    fn from(base: Vec<T>) -> Self { Self { base: base.into(), tail: im::Vector::new() } }
}
impl<T: Clone> AppendVec<T> {
    pub fn len(&self) -> usize { self.base.len() + self.tail.len() }
    pub fn is_empty(&self) -> bool { self.base.is_empty() && self.tail.is_empty() }
    pub fn get(&self, i: usize) -> Option<&T> {
        if i < self.base.len() { self.base.get(i) } else { self.tail.get(i - self.base.len()) }
    }
    pub fn push(&mut self, value: T) { self.tail.push_back(value); }
    pub fn iter(&self) -> impl Iterator<Item = &T> { self.base.iter().chain(self.tail.iter()) }
    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut T> { self.base.iter_mut().chain(self.tail.iter_mut()) }
    pub fn pop(&mut self) -> Option<T> {
        if self.tail.is_empty() { self.base.pop() } else { self.tail.pop_back() }
    }
    pub fn truncate(&mut self, len: usize) {
        if len >= self.len() { return; }
        if len < self.base.len() {
            self.base.truncate(len);
            self.tail.clear();
        } else {
            self.tail.truncate(len - self.base.len());
        }
    }
}
impl<T: Clone> std::ops::Index<usize> for AppendVec<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T { self.get(i).expect("environment vector index") }
}
impl<T: Clone> std::ops::IndexMut<usize> for AppendVec<T> {
    fn index_mut(&mut self, i: usize) -> &mut T {
        if i < self.base.len() { &mut self.base[i] } else { &mut self.tail[i - self.base.len()] }
    }
}
impl<T: Clone + serde::Serialize> serde::Serialize for AppendVec<T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.base.iter().chain(self.tail.iter()))
    }
}
impl<'de, T: Clone + serde::Deserialize<'de>> serde::Deserialize<'de> for AppendVec<T> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::<T>::deserialize(deserializer).map(Self::from)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn environment_vector_branches_share_prefix_and_isolate_updates() {
        let mut current = AppendVec::from(vec![1u32, 2, 3]);
        current.push(4);
        let saved = current.clone();
        current.push(5);
        current[3] = 40;
        assert!(Rc::ptr_eq(&current.base.0, &saved.base.0));
        assert_eq!(saved.len(), 4);
        assert_eq!(saved[3], 4);
        assert_eq!(current[3], 40);
        current[0] = 10;
        assert_eq!(saved[0], 1);
        let bytes = bincode::serialize(&current).unwrap();
        assert_eq!(bytes, bincode::serialize(&vec![10u32, 2, 3, 40, 5]).unwrap());
        let restored: AppendVec<u32> = bincode::deserialize(&bytes).unwrap();
        assert_eq!(restored.len(), 5);
        assert_eq!(restored[4], 5);
    }

    #[test]
    fn scoped_vector_changes_preserve_saved_environments_and_the_flat_encoding() {
        let mut current = AppendVec::from((0..4096u32).collect::<Vec<_>>());
        current.push(4096);
        current.push(4097);
        let saved = current.clone();
        assert_eq!(current.pop(), Some(4097));
        current.truncate(4096);
        assert!(Rc::ptr_eq(&current.base.0, &saved.base.0));
        current.push(99);
        current.truncate(3);
        current.push(10);
        for value in current.iter_mut() { *value += 1; }
        assert_eq!(current.iter().copied().collect::<Vec<_>>(), vec![1, 2, 3, 11]);
        assert_eq!(bincode::serialize(&current).unwrap(), bincode::serialize(&vec![1u32, 2, 3, 11]).unwrap());
        assert_eq!(saved.len(), 4098);
        assert_eq!(saved[4097], 4097);
    }
}

/// Scratch tables retain ordinary declaration-sized storage; unusually large declarations release theirs
/// when their entries are discarded. This bounds retained capacity without limiting a live computation.
pub(crate) fn clear_map<K, V>(map: &mut rustc_hash::FxHashMap<K, V>) {
    if map.capacity() > 1 << 16 { *map = Default::default(); }
    else { map.clear(); }
}

pub(crate) fn clear_vec<T>(values: &mut Vec<T>) {
    if values.capacity() > 1 << 16 { *values = Vec::new(); }
    else { values.clear(); }
}

pub(crate) fn clear_set<T>(values: &mut rustc_hash::FxHashSet<T>) {
    if values.capacity() > 1 << 16 { *values = Default::default(); }
    else { values.clear(); }
}
