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
    impl UniverseArgs {
        /// A present payload is never empty, so the sequence determines the representation.
        #[verifier::type_invariant]
        closed spec fn canonical(self) -> bool {
            match self.0 {None=>true,Some(values)=>(*values)@.len()>0}
        }
    }
}
verified_impl! {
    [impl UniverseArgs] {
        pub(crate) fn new(values:Vec<u32>) -> (result:Self)
        [ensures result@==values@,]
        {if values.is_empty() {Self(None)} else {Self(Some(Arc::new(values)))}}

        pub fn as_slice(&self) -> (result:&[u32])
        [ensures result@==self@,]
        {match &self.0 {Some(values)=>values.as_slice(),None=>&[]}}

        pub(crate) fn same(&self,other:&Self) -> (result:bool)
        [ensures result==(self@==other@),]
        {
            proof! {use_type_invariant(self);use_type_invariant(other);}
            match &self.0 {
                None=>match &other.0 {None=>true,Some(_)=>false},
                Some(a)=>match &other.0 {
                    None=>false,
                    Some(b)=>{
                        proof! {assert(self@==a@);assert(other@==b@);}
                        if a.len()!=b.len() {return false;}
                        let mut i=0usize;
                        verified_while! {(i<a.len()) [invariant i<=a.len(),a.len()==b.len(),self@==a@,other@==b@,forall |j:int| 0<=j<i ==> #[trigger] a@[j]==b@[j],decreases a.len()-i,] {
                            if a[i]!=b[i] {
                                proof! {assert(self@[i as int]!=other@[i as int]);}
                                return false;
                            }
                            i+=1;
                        }}
                        proof! {assert(a@ =~= b@);}
                        true
                    },
                },
            }
        }

        pub(crate) fn from_slice(values:&[u32]) -> (result:Self)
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
        {
            proof! {use_type_invariant(self);}
            Self(match &self.0 {Some(values)=>Some(values.clone()),None=>None})
        }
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
#[cfg(test)]
mod tests {
    use super::UniverseArgs;

    #[test]
    fn same_compares_universe_sequences() {
        assert!(UniverseArgs::new(Vec::new()).same(&UniverseArgs::from_slice(&[])));
        assert!(UniverseArgs::from_slice(&[3, 5]).same(&UniverseArgs::new(vec![3, 5])));
        assert!(!UniverseArgs::from_slice(&[3]).same(&UniverseArgs::new(Vec::new())));
        assert!(!UniverseArgs::from_slice(&[3, 5]).same(&UniverseArgs::from_slice(&[3, 6])));
    }
}
