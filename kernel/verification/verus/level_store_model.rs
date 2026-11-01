//! Immutable-prefix universe storage and constructor readings.
use vstd::prelude::*;
use crate::{level_ast::Univ,level_reading::{read,maximum,Valuation}};
verus! {
    pub open spec fn earlier(node:Univ,index:nat) -> bool {
        match node {Univ::Succ(a)=>a<index,Univ::Max(a,b)|Univ::IMax(a,b)=>a<index && b<index,_=>true}
    }
    pub open spec fn valid(source:Seq<Univ>) -> bool {
        forall |i:int| 0<=i<source.len() ==> earlier(#[trigger] source[i],i as nat)
    }
    pub open spec fn prefix(old:Seq<Univ>,new:Seq<Univ>) -> bool {
        old.len()<=new.len() && forall |i:int| 0<=i<old.len() ==> old[i]==new[i]
    }
    pub proof fn reading_prefix(old:Seq<Univ>,new:Seq<Univ>,index:nat,values:Valuation)
        requires prefix(old,new),index<old.len(),
        ensures read(old,index,values)==read(new,index,values),decreases index,
    {
        reveal_with_fuel(read,2);assert(old[index as int]==new[index as int]);
        if earlier(old[index as int],index) {
            match old[index as int] {
                Univ::Succ(a)=>{reading_prefix(old,new,a as nat,values);},
                Univ::Max(a,b)|Univ::IMax(a,b)=>{reading_prefix(old,new,a as nat,values);reading_prefix(old,new,b as nat,values);},_=>{},
            }
        }
    }
    pub open spec fn step(source:Seq<Univ>,node:Univ,values:Valuation) -> nat {
        match node {
            Univ::Zero=>0,Univ::Param(name)=>values(name),Univ::Succ(a)=>read(source,a as nat,values)+1,
            Univ::Max(a,b)=>maximum(read(source,a as nat,values),read(source,b as nat,values)),
            Univ::IMax(a,b)=>if read(source,b as nat,values)==0 {0}
                else {maximum(read(source,a as nat,values),read(source,b as nat,values))},
        }
    }
    pub proof fn at_record(source:Seq<Univ>,index:nat,node:Univ,values:Valuation)
        requires valid(source),index<source.len(),source[index as int]==node,
        ensures read(source,index,values)==step(source,node,values),
    {
        reveal(valid); reveal(earlier);
        assert(0<=(index as int)<source.len());
        assert(earlier(source[index as int],(index as int) as nat));reveal_with_fuel(read,2);
    }
    pub proof fn append_valid(source:Seq<Univ>,node:Univ)
        requires valid(source),earlier(node,source.len()),
        ensures valid(source.push(node)),prefix(source,source.push(node)),
    {
        assert forall |i:int| 0<=i<source.push(node).len() implies #[trigger] earlier(source.push(node)[i],i as nat) by {
            if i<source.len() {assert(source.push(node)[i]==source[i]);}
        }
    }
    pub proof fn step_extension(old:Seq<Univ>,new:Seq<Univ>,node:Univ,values:Valuation)
        requires prefix(old,new),earlier(node,old.len()),
        ensures step(old,node,values)==step(new,node,values),
    {
        match node {
            Univ::Succ(a)=>{reading_prefix(old,new,a as nat,values);},
            Univ::Max(a,b)|Univ::IMax(a,b)=>{reading_prefix(old,new,a as nat,values);reading_prefix(old,new,b as nat,values);},_=>{},
        }
    }
    pub proof fn valid_take(source:Seq<Univ>,length:nat)
        requires valid(source),length<=source.len(),
        ensures valid(source.take(length as int)),prefix(source.take(length as int),source),
    {
        assert forall |i:int| 0<=i<length implies earlier(#[trigger] source.take(length as int)[i],i as nat) by {
            assert(source.take(length as int)[i]==source[i]);
        }
    }

}
