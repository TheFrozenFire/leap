//! An empty universe list needs neither an allocation nor a reference count.
#![allow(clippy::manual_map)]
use std::sync::Arc;
#[cfg(verus)]
use vstd::prelude::*;
verified_items! {
    #[derive(Debug,Hash,PartialEq,Eq)]
    pub struct UniverseArgs(Option<Arc<Vec<u32>>>);
}
#[cfg(verus)]
verus! {
    impl View for UniverseArgs {
        type V=Seq<u32>;
        closed spec fn view(&self) -> Seq<u32> {
            match self.0 {None=>Seq::empty(),Some(values)=>(*values)@}
        }
    }
}
verified_impl! {
    [impl UniverseArgs] {
        pub fn new(values:Vec<u32>) -> (result:Self)
        [ensures result@==values@,]
        {if values.is_empty() {Self(None)} else {Self(Some(Arc::new(values)))}}

        pub fn as_slice(&self) -> (result:&[u32])
        [ensures result@==self@,]
        {match &self.0 {Some(values)=>values.as_slice(),None=>&[]}}

        pub fn from_slice(values:&[u32]) -> (result:Self)
        [ensures result@==values@,]
        {
            let mut copied=Vec::new();let mut i=0usize;
            verified_while! { (i<values.len()) [
                invariant i<=values.len(),copied@==values@.take(i as int),
                decreases values.len()-i,
            ] {
                copied.push(values[i]);i+=1;
                proof! {assert(copied@ =~= values@.take(i as int));}
            }}
            Self::new(copied)
        }
    }
}
verified_impl! {
    [impl Clone for UniverseArgs] {
        fn clone(&self) -> (result:Self)
        [ensures result@==self@,]
        {Self(match &self.0 {Some(values)=>Some(values.clone()),None=>None})}
    }
}
verified_impl! {
    [impl std::ops::Deref for UniverseArgs] {
        type Target=[u32];
        fn deref(&self) -> (result:&Self::Target)
        [ensures result@==self@,]
        {self.as_slice()}
    }
}
verified_impl! {
    [impl AsRef<[u32]> for UniverseArgs] {
        fn as_ref(&self) -> (result:&[u32])
        [ensures result@==self@,]
        {self.as_slice()}
    }
}
#[cfg(not(verus))]
impl From<Vec<u32>> for UniverseArgs {
    fn from(values: Vec<u32>) -> Self {
        Self::new(values)
    }
}
#[cfg(not(verus))]
impl FromIterator<u32> for UniverseArgs {
    fn from_iter<T: IntoIterator<Item = u32>>(values: T) -> Self {
        Self::new(values.into_iter().collect())
    }
}
