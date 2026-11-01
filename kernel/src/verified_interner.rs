//! Interning maps used as hints by the verified scope backend.
//! These contracts deliberately make no claim about custom-key hash semantics.
use rustc_hash::FxHashMap;
use std::{hash::Hash, sync::Arc};
#[cfg(verus)]
use vstd::prelude::*;
verified_items! {
    pub struct Interner<K> {base:Arc<FxHashMap<K,u32>>,tail:FxHashMap<K,u32>}
}
#[cfg(verus)]
verus! {
    impl<K> Interner<K> {
        pub closed spec fn frozen(&self) -> bool {self.tail@.is_empty()}
    }
}
verified_impl! {
    [impl<K> Default for Interner<K>] {
        fn default() -> (result:Self)
        [ensures result.frozen(),]
        {Self {base:Arc::new(FxHashMap::default()),tail:FxHashMap::default()}}
    }
}
verified_impl! {
    [impl<K:Hash+Eq> Interner<K>] {
        pub fn get(&self,key:&K) -> (result:Option<&u32>)
        []
        {
            if let Some(value)=self.tail.get(key) {Some(value)}
            else {self.base.get(key)}
        }
        pub fn insert(&mut self,key:K,value:u32) -> (_done:())
        []
        {
            if let Some(base)=Arc::get_mut(&mut self.base) {base.insert(key,value);}
            else {self.tail.insert(key,value);}
        }
        pub fn remove(&mut self,key:&K) -> (result:bool)
        []
        {
            if self.tail.remove(key).is_some() {true}
            else if let Some(base)=Arc::get_mut(&mut self.base) {base.remove(key);true}
            else {false}
        }
        pub fn fork(&self) -> (result:Self)
        [requires self.frozen(),ensures result.frozen(),]
        {
            assert!(self.tail.is_empty());
            Self {base:self.base.clone(),tail:FxHashMap::default()}
        }
    }
}
