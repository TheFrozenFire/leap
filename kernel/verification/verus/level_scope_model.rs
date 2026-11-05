//! Universe parameter occurrence and assignment independence.
use vstd::prelude::*;
use crate::{level_ast::Univ,level_reading::{self,Valuation}};
verus! {
    pub open spec fn uses_only(source:Seq<Univ>,index:nat,params:Seq<u32>) -> bool
        decreases index,
    {
        if index>=source.len() {false}
        else {match source[index as int] {
            Univ::Zero=>true,Univ::Param(name)=>params.contains(name),
            Univ::Succ(a)=>a<index && uses_only(source,a as nat,params),
            Univ::Max(a,b)|Univ::IMax(a,b)=>a<index && b<index
                && uses_only(source,a as nat,params) && uses_only(source,b as nat,params),
        }}
    }
    pub proof fn allowed_assignments(source:Seq<Univ>,index:nat,params:Seq<u32>,a:Valuation,b:Valuation)
        requires uses_only(source,index,params),forall |name:u32| #[trigger] params.contains(name) ==> a(name)==b(name),
        ensures level_reading::read(source,index,a)==level_reading::read(source,index,b),
        decreases index,
    {
        reveal_with_fuel(level_reading::read,2);
        match source[index as int] {
            Univ::Param(name)=>{assert(params.contains(name));},Univ::Zero=>{},
            Univ::Succ(x)=>{allowed_assignments(source,x as nat,params,a,b);},
            Univ::Max(x,y)|Univ::IMax(x,y)=>{
                allowed_assignments(source,x as nat,params,a,b);allowed_assignments(source,y as nat,params,a,b);
            },
        }
    }
    pub open spec fn prefix(old:Seq<Univ>,new:Seq<Univ>) -> bool {
        old.len()<=new.len() && forall |i:int| 0<=i<old.len() ==> old[i]==new[i]
    }
    pub proof fn allowed_prefix(old:Seq<Univ>,new:Seq<Univ>,index:nat,params:Seq<u32>)
        requires prefix(old,new),index<old.len(),
        ensures uses_only(old,index,params)==uses_only(new,index,params),decreases index,
    {
        reveal_with_fuel(uses_only,2);assert(old[index as int]==new[index as int]);
        match old[index as int] {
            Univ::Succ(a)=>{if a<index {allowed_prefix(old,new,a as nat,params);}},
            Univ::Max(a,b)|Univ::IMax(a,b)=>{if a<index && b<index {
                allowed_prefix(old,new,a as nat,params);allowed_prefix(old,new,b as nat,params);
            }},_=>{},
        }
    }

}
