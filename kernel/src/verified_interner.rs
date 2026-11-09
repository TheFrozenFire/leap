//! Interning maps used as hints by the verified scope backend.
//! These contracts deliberately make no claim about custom-key hash semantics.
// Explicit matches avoid requiring closure contracts in the verification path.
#![allow(clippy::manual_map, clippy::question_mark)]
use rustc_hash::FxHashMap;
#[cfg(not(verus))]
use crate::storage::{Map, StableHash};
#[cfg(verus)]
use rustc_hash::FxHashMap as Map;
#[cfg(verus)]
use std::hash::Hash as StableHash;
use std::{hash::Hash, sync::Arc};
#[cfg(verus)]
use vstd::prelude::*;

#[cfg(not(verus))]
impl<K: Hash + Eq + StableHash, V> Interner<K, V> {
    pub(crate) fn from_base(base: Map<K, V>) -> Self {
        Self { base: Arc::new(base), tail: FxHashMap::default(), private: false }
    }
    pub(crate) fn entries(&self) -> Vec<(&K, &V)> {
        let mut entries = self.base.iter().filter(|(key,_)| !self.tail.contains_key(*key)).collect::<Vec<_>>();
        entries.extend(self.tail.iter());
        entries
    }
    pub fn allocation_counts(&self) -> (usize, usize, usize, usize) {
        (
            self.base.len(),
            self.base.capacity(),
            self.tail.len(),
            self.tail.capacity(),
        )
    }
}
verified_items! {
    pub struct Interner<K,V=u32> {base:Arc<Map<K,V>>,tail:FxHashMap<K,V>,private:bool}
    #[derive(Clone)]
    pub struct HintBucket {pub id:u32,pub rest:Option<Arc<HintBucket>>}
}
#[cfg(verus)]
verus! {
    impl<K,V> Interner<K,V> {
        pub closed spec fn frozen(&self) -> bool {self.tail@.is_empty()}
    }
}
verified_impl! {
    [impl<K,V> Default for Interner<K,V>] {
        fn default() -> (result:Self)
        [ensures result.frozen(),]
        {Self {base:Arc::new(Map::default()),tail:FxHashMap::default(),private:false}}
    }
}
verified_impl! {
    [impl<K:Hash+Eq+StableHash+Clone,V> Interner<K,V>] {
        pub fn get(&self,key:&K) -> (result:Option<&V>)
        []
        {
            if let Some(value)=self.tail.get(key) {Some(value)}
            else {self.base.get(key)}
        }
        pub fn get_local(&self,key:&K) -> (result:Option<&V>)
        []
        {self.tail.get(key)}
        pub fn get_base(&self,key:&K) -> (result:Option<&V>)
        []
        {self.base.get(key)}
        pub fn get_for_insert(&self,key:&K) -> (result:Option<&V>)
        []
        {if self.private {self.tail.get(key)} else {self.get(key)}}
        pub fn clear_local(&mut self) -> (_done:())
        [ensures final(self).frozen(),]
        {if self.tail.capacity()<=16384 {self.tail.clear();} else {self.tail=FxHashMap::default();}}
        pub fn insert(&mut self,key:K,value:V) -> (_done:())
        []
        {
            if self.private || !self.tail.is_empty() {self.tail.insert(key,value);}
            else if let Some(base)=Arc::get_mut(&mut self.base) {base.insert(key,value);}
            else {self.tail.insert(key,value);}
        }
        pub fn remove(&mut self,key:&K) -> (result:bool)
        []
        {
            if self.tail.remove(key).is_some() {true}
            else if self.private {false}
            else if let Some(base)=Arc::get_mut(&mut self.base) {base.remove(key);true}
            else {false}
        }
        pub fn fork(&self) -> (result:Self)
        [requires self.frozen(),ensures result.frozen(),]
        {
            assert!(self.tail.is_empty());
            Self {base:self.base.clone(),tail:FxHashMap::default(),private:true}
        }
    }
}
verified_impl! {
    [impl HintBucket] {
        pub fn copy(&self) -> (result:Self)
        []
        {Self {id:self.id,rest:match &self.rest {Some(rest)=>Some(rest.clone()),None=>None}}}

        pub fn extend(previous:Option<&Self>,id:u32) -> (result:Self)
        []
        {Self {id,rest:match previous {Some(previous)=>Some(Arc::new(previous.copy())),None=>None}}}

        pub fn below(&self,length:usize,limit:usize) -> (result:Option<Self>)
        []
        {
            let mut current=self;let mut remaining=limit;
            verified_while! { (remaining>0) [invariant remaining<=limit,decreases remaining,] {
                if (current.id as usize)<length {return Some(current.copy());}
                remaining-=1;
                match &current.rest {Some(next)=>current=&**next,None=>return None}
            }}
            None
        }
    }
}

verified_impl! {
    [impl<K:Hash+Eq+StableHash+Copy,V:Clone> Interner<K,V>] {
        pub fn freeze(&mut self) -> (result:bool)
        [ensures result ==> final(self).frozen(),]
        {
            if self.tail.is_empty() {return true;}
            if self.private {return false;}
            if let Some(base)=Arc::get_mut(&mut self.base) {
                let mut remaining=self.tail.len();
                let mut entries=self.tail.iter();
                verified_while! {(remaining>0) [decreases remaining,] {
                    if let Some((key,value))=entries.next() {base.insert(*key,value.clone());} else {break;}
                    remaining-=1;
                }}
                self.tail=FxHashMap::default();
                true
            } else {false}
        }
    }
}
