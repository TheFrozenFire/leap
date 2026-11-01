//! Natural valuation substitution through an immutable universe prefix.
use vstd::prelude::*;
use crate::{level_ast::Univ,level_reading::{read,Valuation},level_store_model::{prefix,reading_prefix}};
verus! {
    pub open spec fn selected(params:Seq<u32>,args:Seq<u32>,name:u32) -> Option<u32>
        decreases params.len(),
    {
        if params.len()==0 || args.len()==0 {None}
        else if params[0]==name {Some(args[0])}
        else {selected(params.skip(1),args.skip(1),name)}
    }
    pub proof fn selected_member(params:Seq<u32>,args:Seq<u32>,name:u32)
        ensures match selected(params,args,name) {None=>true,Some(index)=>args.contains(index)},
        decreases params.len(),
    {
        if params.len()>0 && args.len()>0 && params[0]!=name {
            selected_member(params.skip(1),args.skip(1),name);
            if let Some(index)=selected(params,args,name) {
                let i=choose |i:int| 0<=i<args.skip(1).len() && args.skip(1)[i]==index;
                assert(args[i+1]==index);
            }
        }
    }
    pub open spec fn substituted(source:Seq<Univ>,params:Seq<u32>,args:Seq<u32>,values:Valuation) -> Valuation {
        |name:u32|match selected(params,args,name) {None=>values(name),Some(index)=>read(source,index as nat,values)}
    }
    pub proof fn values_agree(source:Seq<Univ>,index:nat,a:Valuation,b:Valuation)
        requires forall |name:u32| #[trigger] a(name)==b(name),
        ensures read(source,index,a)==read(source,index,b),decreases index,
    {
        reveal_with_fuel(read,2);
        if index<source.len() {
            match source[index as int] {
                Univ::Succ(x)=>{if x<index {values_agree(source,x as nat,a,b);}},
                Univ::Max(x,y)|Univ::IMax(x,y)=>{if x<index && y<index {
                    values_agree(source,x as nat,a,b);values_agree(source,y as nat,a,b);
                }},_=>{},
            }
        }
    }
    pub proof fn substitution_prefix(old:Seq<Univ>,new:Seq<Univ>,index:nat,params:Seq<u32>,args:Seq<u32>,values:Valuation)
        requires prefix(old,new),index<old.len(),forall |i:int| 0<=i<args.len() ==> #[trigger] args[i]<old.len(),
        ensures read(old,index,substituted(old,params,args,values))==read(new,index,substituted(new,params,args,values)),
    {
        let a=substituted(old,params,args,values);let b=substituted(new,params,args,values);
        assert forall |name:u32| #[trigger] a(name)==b(name) by {
            selected_member(params,args,name);
            if let Some(selected)=selected(params,args,name) {
                let i=choose |i:int| 0<=i<args.len() && args[i]==selected;
                assert(selected<old.len());reading_prefix(old,new,selected as nat,values);
            }
        }
        values_agree(old,index,a,b);reading_prefix(old,new,index,b);
    }
}
