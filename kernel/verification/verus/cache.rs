//! Actual primitive-key cache and unbounded semantic invariant preservation.
#![feature(allocator_api)]
use vstd::prelude::*;
#[cfg(not(cache_shared_source))]
include!("../../src/verified_macros.rs");
#[cfg(not(cache_shared_source))]
include!("../../src/verified_engine_macros.rs");
#[cfg(not(cache_shared_source))]
#[path="../../src/verified_cache.rs"] mod verified_cache;
#[cfg(not(cache_shared_source))]
use verified_cache::encoded;
#[cfg(cache_shared_source)]
use crate::verified_cache::encoded;
verus! {
    pub proof fn injective(a:(u32,u32,u32),b:(u32,u32,u32))
        requires encoded(a)==encoded(b),
        ensures a==b,
    {
        let (a0,a1,a2)=a;let (b0,b1,b2)=b;
        assert(((((a0 as u128)<<64) | ((a1 as u128)<<32) | a2 as u128)
            ==(((b0 as u128)<<64) | ((b1 as u128)<<32) | b2 as u128))
            ==> (a0==b0 && a1==b1 && a2==b2)) by(bit_vector);
    }
    pub open spec fn consistent(cache:Map<u128,u32>,meaning:spec_fn((u32,u32,u32),u32)->bool) -> bool {
        forall |key:(u32,u32,u32)| cache.contains_key(encoded(key)) ==> #[trigger] meaning(key,cache[encoded(key)])
    }
    pub proof fn correct_hit(cache:Map<u128,u32>,meaning:spec_fn((u32,u32,u32),u32)->bool,key:(u32,u32,u32),result:u32)
        requires consistent(cache,meaning),cache.contains_key(encoded(key)),cache[encoded(key)]==result,
        ensures meaning(key,result),
    {}
    pub proof fn correct_insert(cache:Map<u128,u32>,meaning:spec_fn((u32,u32,u32),u32)->bool,key:(u32,u32,u32),result:u32)
        requires consistent(cache,meaning),meaning(key,result),
        ensures consistent(cache.insert(encoded(key),result),meaning),
    {
        assert forall |other:(u32,u32,u32)| cache.insert(encoded(key),result).contains_key(encoded(other))
            implies #[trigger] meaning(other,cache.insert(encoded(key),result)[encoded(other)]) by {
            if encoded(key)==encoded(other) {injective(key,other);}
            else {assert(cache.contains_key(encoded(other)));}
        }
    }
    pub proof fn correct_clear(meaning:spec_fn((u32,u32,u32),u32)->bool)
        ensures consistent(Map::empty(),meaning),
    {}
    pub proof fn strengthen(cache:Map<u128,u32>,before:spec_fn((u32,u32,u32),u32)->bool,after:spec_fn((u32,u32,u32),u32)->bool)
        requires consistent(cache,before),
            forall |key:(u32,u32,u32),result:u32| #[trigger] before(key,result) ==> after(key,result),
        ensures consistent(cache,after),
    {
        assert forall |key:(u32,u32,u32)| cache.contains_key(encoded(key)) implies
            #[trigger] after(key,cache[encoded(key)]) by {
            assert(before(key,cache[encoded(key)]));
        }
    }
}
fn main(){}
