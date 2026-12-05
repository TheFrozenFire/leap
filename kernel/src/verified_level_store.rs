//! Universe interning validates every hint against the actual constructor.
#![allow(clippy::collapsible_if)]
use crate::{arena::Arena, level_ast::Univ, verified_interner::Interner};
#[cfg(verus)]
use crate::{
    level_reading::{self, Valuation},
    level_store_model::*,
};
#[cfg(verus)]
use vstd::prelude::*;
verified_fn! {
    pub(crate) fn same(a:&Univ,b:&Univ) -> (result:bool)
    [ensures result==(*a==*b),]
    {match (a,b) {
        (Univ::Zero,Univ::Zero)=>true,(Univ::Param(a),Univ::Param(b))=>a==b,
        (Univ::Succ(a),Univ::Succ(b))=>a==b,
        (Univ::Max(a,b),Univ::Max(c,d))|(Univ::IMax(a,b),Univ::IMax(c,d))=>a==c && b==d,_=>false,
    }}
}
verified_fn! {
    pub(crate) fn fits(node:Univ,length:usize) -> (result:bool)
    [ensures result==earlier(node,length as nat),]
    {match node {Univ::Succ(a)=>(a as usize)<length,Univ::Max(a,b)|Univ::IMax(a,b)=>(a as usize)<length && (b as usize)<length,_=>true}}
}
verified_fn! {
    pub(crate) fn intern(source:&mut Arena<Univ>,hints:&mut Interner<Univ>,node:Univ) -> (result:Option<u32>)
    [requires source.wf(),valid(source@),
        ensures final(source).wf(),valid(final(source)@),prefix(old(source)@,final(source)@),
            match result {
                None=>final(source)@==old(source)@,
                Some(index)=>index<final(source)@.len() && final(source)@[index as int]==node
                    && (forall |values:Valuation| #[trigger] level_reading::read(final(source)@,index as nat,values)==step(old(source)@,node,values)),
            },
            old(source)@.len()<usize::MAX && old(source)@.len()<=u32::MAX && earlier(node,old(source)@.len()) ==> result.is_some(),]
    {
        let length=source.len();
        if !fits(node,length) {return None;}
        if let Some(index)=hints.get(&node) {
            let index=*index;
            if let Some(old)=source.try_get(index as usize) {
                if same(old,&node) {
                    proof! {assert forall |values:Valuation| #[trigger] level_reading::read(source@,index as nat,values)==step(source@,node,values) by {
                        at_record(source@,index as nat,node,values);
                    }}
                    return Some(index);
                }
            }
        }
        if length==usize::MAX || length>u32::MAX as usize {return None;}
        let _source=snapshot!(source@);
        let index=length as u32;
        source.push(node);
        hints.insert(node,index);
        proof! {
            append_valid(_source@,node);
            assert forall |values:Valuation| #[trigger] level_reading::read(source@,index as nat,values)==step(_source@,node,values) by {
                at_record(source@,index as nat,node,values);step_extension(_source@,source@,node,values);
            }
        }
        Some(index)
    }
}

verified_fn! {
    pub(crate) fn rewind(source:&mut Arena<Univ>,hints:&mut Interner<Univ>,length:usize) -> (result:bool)
    [requires source.wf(),valid(source@),length<=source@.len(),
        ensures final(source).wf(),result ==> valid(final(source)@) && final(source)@==old(source)@.take(length as int)
            && (forall |index:nat,values:Valuation| index<length ==> #[trigger] level_reading::read(final(source)@,index,values)==level_reading::read(old(source)@,index,values)),]
    {
        let _source=snapshot!(source@);
        let Some(mut removed)=source.drain_from(length) else {return false;};
        verified_while! { (!removed.is_empty()) [invariant source.wf(),source@==_source@.take(length as int),decreases removed.len(),] {
            let node=removed.pop().unwrap();let _ignored=hints.remove(&node);
        }}
        proof! {
            valid_take(_source@,length as nat);
            assert forall |index:nat,values:Valuation| index<length implies #[trigger] level_reading::read(source@,index,values)==level_reading::read(_source@,index,values) by {
                reading_prefix(source@,_source@,index,values);
            }
        }
        true
    }
}

verified_fn! {
    pub(crate) fn make_max(source:&mut Arena<Univ>,hints:&mut Interner<Univ>,a:u32,b:u32) -> (result:Option<u32>)
    [requires source.wf(),valid(source@),source@.len()>0,source@[0]==Univ::Zero,a<source@.len(),b<source@.len(),
        ensures final(source).wf(),valid(final(source)@),prefix(old(source)@,final(source)@),
            final(source)@.len()>0,final(source)@[0]==Univ::Zero,
            match result {None=>true,Some(index)=>index<final(source)@.len()
                && (forall |values:Valuation| #[trigger] level_reading::read(final(source)@,index as nat,values)
                    ==level_reading::maximum(level_reading::read(old(source)@,a as nat,values),level_reading::read(old(source)@,b as nat,values)))},]
    {
        proof! {assert forall |values:Valuation| #[trigger] level_reading::read(source@,0,values)==0 by {reveal_with_fuel(level_reading::read,2);}}
        if a==0 || a==b {return Some(b);}
        if b==0 {return Some(a);}
        intern(source,hints,Univ::Max(a,b))
    }
}
verified_fn! {
    pub(crate) fn make_imax(source:&mut Arena<Univ>,hints:&mut Interner<Univ>,a:u32,b:u32) -> (result:Option<u32>)
    [requires source.wf(),valid(source@),source@.len()>0,source@[0]==Univ::Zero,a<source@.len(),b<source@.len(),
        ensures final(source).wf(),valid(final(source)@),prefix(old(source)@,final(source)@),
            final(source)@.len()>0,final(source)@[0]==Univ::Zero,
            match result {None=>true,Some(index)=>index<final(source)@.len()
                && (forall |values:Valuation| #[trigger] level_reading::read(final(source)@,index as nat,values)
                    ==step(old(source)@,Univ::IMax(a,b),values))},]
    {
        proof! {assert forall |values:Valuation| #[trigger] level_reading::read(source@,0,values)==0 by {reveal_with_fuel(level_reading::read,2);}}
        if b==0 {return Some(0);}
        if a==0 || a==b {return Some(b);}
        if crate::verified_universe::definitely_positive(source,b) {
            return make_max(source,hints,a,b);
        }
        intern(source,hints,Univ::IMax(a,b))
    }
}
