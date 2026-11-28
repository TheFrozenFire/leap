//! Sequence contracts for the actual immutable-prefix/private-suffix arena.
// Explicit branches keep mutable-borrow contracts local. Verus currently
// rejects let chains and need not reason through Option::map's closure here.
#![allow(clippy::collapsible_if, clippy::manual_map)]
use std::sync::Arc;
#[cfg(not(verus))]
use crate::storage::Base;
#[cfg(verus)]
type Base<T> = Vec<T>;
#[cfg(verus)]
use vstd::prelude::*;

#[cfg(not(verus))]
impl<T> crate::storage::PageCache for Arena<T> {
    type Record = T;
    fn pages(&self) -> Option<&crate::storage::packed::Pages<Self::Record>> {
        self.base.pages()
    }
    fn pages_mut(&mut self) -> Option<&mut crate::storage::packed::Pages<Self::Record>> {
        self.base.pages_mut()
    }
}

#[cfg(not(verus))]
impl<T> Arena<T> {
    pub(crate) fn from_base(base: Base<T>) -> Self {
        Self { base: Arc::new(base), tail: Vec::new(), private: false }
    }
    pub fn allocation_counts(&self) -> (usize, usize) {
        (self.base.capacity(), self.tail.capacity())
    }
    /// The length of the frozen prefix, shared with every fork.
    pub fn base_len(&self) -> usize {
        self.base.len()
    }
    /// The frozen prefix, shared with every fork.
    pub fn base(&self) -> &Arc<Base<T>> {
        &self.base
    }
    /// Make room for `n` more elements in an unshared arena; the contents do
    /// not change. When the frozen prefix is still empty, reserve `tail` so
    /// subsequent pushes write directly into it and the first `freeze()` swaps
    /// the single allocation into `base` without copying or holding both.
    pub fn reserve(&mut self, n: usize) {
        if !self.private && self.tail.is_empty() {
            if self.base.is_empty() {
                self.tail.reserve(n);
            } else if let Some(base) = Arc::get_mut(&mut self.base) {
                base.reserve(n);
            }
        }
    }
}

verified_items! {
    pub struct Arena<T> {
        base: Arc<Base<T>>,
        tail: Vec<T>,
        private: bool,
    }
}

#[cfg(verus)]
verus! {
    impl<T> View for Arena<T> {
        type V = Seq<T>;
        closed spec fn view(&self) -> Seq<T> { self.base@ + self.tail@ }
    }
    impl<T> Arena<T> {
        pub closed spec fn wf(&self) -> bool { self@.len() <= usize::MAX }
        pub closed spec fn frozen(&self) -> bool { self.tail.len() == 0 }
    }
    impl<T> vstd::std_specs::core::IndexSpecImpl<usize> for Arena<T> {
        open spec fn index_req(&self,i:&usize) -> bool { *i < self@.len() }
    }
}

verified_impl! {
    [impl<T> Default for Arena<T>] {
        fn default() -> (result: Self)
        [ ensures result.wf(), result@.len() == 0, ]
        { Self { base: Arc::new(Base::new()), tail: Vec::new(), private: false } }
    }
}

verified_impl! {
    [impl<T> Arena<T>] {
        pub fn len(&self) -> (result: usize)
        [ requires self.wf(), ensures result == self@.len(), ]
        { self.base.len() + self.tail.len() }

        pub fn freeze(&mut self) -> (result:bool)
        [requires self.wf(),ensures final(self).wf(),final(self)@==old(self)@,result ==> final(self).frozen(),]
        {
            if self.tail.is_empty() {return true;}
            if self.private {return false;}
            if let Some(base)=Arc::get_mut(&mut self.base) {
                base.append(&mut self.tail);
                true
            } else {false}
        }

        pub fn push(&mut self, value: T) -> (result: ())
        [ requires self.wf(), self@.len() < usize::MAX,
          ensures final(self).wf(), final(self)@ == old(self)@.push(value), ]
        {
            self.tail.push(value);
        }

        pub fn truncate(&mut self, n: usize) -> (result: bool)
        [ requires self.wf(),
          ensures final(self).wf(),
              result ==> final(self)@ == old(self)@.take(
                  if n < old(self)@.len() { n as int } else { old(self)@.len() as int }),
              !result ==> final(self)@ == old(self)@, ]
        {
            if n >= self.base.len() {
                self.tail.truncate(n - self.base.len());
                true
            } else if self.private || !self.tail.is_empty() {
                false
            } else if let Some(base) = Arc::get_mut(&mut self.base) {
                #[cfg(not(verus))]
                if !base.can_rewind(n) { return false; }
                base.truncate(n);
                true
            } else {
                false
            }
        }

        pub fn drain_from(&mut self, n: usize) -> (result: Option<Vec<T>>)
        [ requires self.wf(), n <= self@.len(),
          ensures final(self).wf(), match result {
              Some(removed) => final(self)@ == old(self)@.take(n as int)
                  && removed@ == old(self)@.skip(n as int),
              None => final(self)@ == old(self)@,
          }, ]
        {
            if n >= self.base.len() {
                Some(self.tail.split_off(n - self.base.len()))
            } else if self.private || !self.tail.is_empty() {
                None
            } else if let Some(base) = Arc::get_mut(&mut self.base) {
                #[cfg(not(verus))]
                if !base.can_rewind(n) { return None; }
                Some(base.split_off(n))
            } else {
                None
            }
        }

        pub fn fork(&self) -> (result: Self)
        [ requires self.wf(), self.frozen(),
          ensures result.wf(), result@ == self@, ]
        {
            assert!(self.tail.is_empty());
            Self { base: self.base.clone(), tail: Vec::new(), private: true }
        }

        pub fn get(&self, i: usize) -> (result: &T)
        [ requires i < self@.len(),
          ensures *result == self@[i as int], ]
        {
            #[cfg(not(verus))]
            { self.base.get_with_tail(i, &self.tail).expect("arena index out of bounds") }
            #[cfg(verus)]
            { if i < self.base.len() { &self.base[i] } else { &self.tail[i - self.base.len()] } }
        }

        pub fn try_get(&self, i: usize) -> (result: Option<&T>)
        [ ensures match result {
            Some(value) => i < self@.len() && *value == self@[i as int],
            None => i >= self@.len(),
          }, ]
        {
            #[cfg(not(verus))]
            { self.base.get_with_tail(i, &self.tail) }
            #[cfg(verus)]
            {
                if i < self.base.len() { Some(&self.base[i]) }
                else if i - self.base.len() < self.tail.len() { Some(&self.tail[i - self.base.len()]) }
                else { None }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn first_freeze_retains_the_suffix_allocation() {
        let mut arena = Arena::default();
        for i in 0..1000u32 {
            arena.push(i);
        }
        let allocation = arena.tail.as_ptr();
        let capacity = arena.tail.capacity();
        assert!(arena.freeze());
        assert_eq!(arena.base.as_ptr(), allocation);
        assert_eq!(arena.base.capacity(), capacity);
        assert!(arena.tail.is_empty());
        assert_eq!(arena.base.as_slice(), (0..1000).collect::<Vec<_>>());
        arena.push(1000);
        assert!(arena.freeze());
        assert_eq!(arena.get(1000), &1000);
    }
}

verified_impl! {
    [impl<T> std::ops::Index<usize> for Arena<T>] {
        type Output = T;
        fn index(&self, i: usize) -> (result: &Self::Output)
        [ ensures *result == self@[i as int], ]
        { self.get(i) }
    }
}
