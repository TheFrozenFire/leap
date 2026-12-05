//! Checked three-index cache using a primitive key with verified encoding.
#![allow(clippy::manual_map)]
// Verus reasons about the standard map; the executable hashes with Fx, which
// keeps the same map behavior.
#[cfg(verus)]
type CacheMap = std::collections::HashMap<u128, u32>;
#[cfg(not(verus))]
type CacheMap = rustc_hash::FxHashMap<u128, u32>;
#[cfg(verus)]
use vstd::prelude::*;
#[cfg(verus)]
verus! {
    pub open spec fn encoded(key:(u32,u32,u32)) -> u128 {
        ((key.0 as u128)<<64) | ((key.1 as u128)<<32) | key.2 as u128
    }
}
verified_fn! {
    pub(crate) fn pack(a:u32,b:u32,c:u32) -> (result:u128)
    [ensures result==encoded((a,b,c)),]
    {((a as u128)<<64) | ((b as u128)<<32) | c as u128}
}
verified_items! {
    pub(crate) struct Cache {data:CacheMap}
}
#[cfg(verus)]
verus! {
    impl View for Cache {
        type V=Map<u128,u32>;
        closed spec fn view(&self) -> Map<u128,u32> {self.data@}
    }
}
verified_impl! {
    [impl Default for Cache] {
        fn default() -> (result:Self)
        [ensures result@==Map::<u128,u32>::empty(),]
        {Self {data:CacheMap::default()}}
    }
}
verified_impl! {
    [impl Cache] {
        pub(crate) fn len(&self) -> (result:usize)
        [ensures result==self@.len(),]
        {self.data.len()}
        pub(crate) fn get(&self,key:&(u32,u32,u32)) -> (result:Option<u32>)
        [ensures match result {
            Some(value)=>self@.contains_key(encoded(*key)) && self@[encoded(*key)]==value,
            None=>!self@.contains_key(encoded(*key)),
        },]
        {
            let packed=pack(key.0,key.1,key.2);
            match self.data.get(&packed) {Some(value)=>Some(*value),None=>None}
        }
        pub(crate) fn insert(&mut self,key:(u32,u32,u32),value:u32) -> (_done:())
        [ensures final(self)@==old(self)@.insert(encoded(key),value),]
        {
            let packed=pack(key.0,key.1,key.2);
            self.data.insert(packed,value);
        }
        pub(crate) fn clear(&mut self) -> (_done:())
        [ensures final(self)@==Map::<u128,u32>::empty(),]
        {self.data.clear();}
        // Keep canonical nodes belonging to the retained arena prefix.
        pub(crate) fn retain_below(&mut self,length:usize) -> (_done:())
        []
        {
            let mut retained=CacheMap::default();
            let mut remaining=self.data.len();
            let mut entries=self.data.iter();
            verified_while! {(remaining>0) [decreases remaining,] {
                if let Some((key,value))=entries.next() {
                    if (*value as usize)<length {retained.insert(*key,*value);}
                } else {break;}
                remaining-=1;
            }}
            self.data=retained;
        }
        pub(crate) fn release(&mut self) -> (_done:())
        [ensures final(self)@==Map::<u128,u32>::empty(),]
        {if self.data.capacity()<=16384 {self.data.clear();} else {self.data=CacheMap::default();}}
    }
}
verified_impl! {
    [impl Cache] {
        pub(crate) fn fork(&self) -> (result:Self)
        [ensures result@==self@,]
        {Self {data:self.data.clone()}}
    }
}
