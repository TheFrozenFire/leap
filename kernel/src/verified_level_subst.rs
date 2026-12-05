//! Universe substitution, checked against substitution of natural valuations.
#![allow(clippy::question_mark)]
use crate::{arena::Arena, level_ast::Univ, verified_interner::Interner};
#[cfg(verus)]
use crate::{
    level_reading::{self, Valuation, read},
    level_store_model::*,
    level_subst_model::*,
};
#[cfg(verus)]
use vstd::prelude::*;
verified_fn! {
    pub(crate) fn identity(source:&Arena<Univ>,params:&[u32],args:&[u32]) -> (result:bool)
    [requires source.wf(),
        ensures result==identity_args(source@,params@,args@),
            result ==> forall |values:Valuation,name:u32| #[trigger] substituted(source@,params@,args@,values)(name)==values(name),]
    {
        if params.len()!=args.len() {return false;}
        let mut i=0usize;
        verified_while! {(i<params.len()) [invariant i<=params.len(),params.len()==args.len(),source.wf(),
            forall |j:int| 0<=j<i ==> args@[j]<source@.len() && #[trigger] source@[args@[j] as int]==Univ::Param(params@[j]),decreases params.len()-i,] {
            if args[i] as usize>=source.len() {return false;}
            match source.get(args[i] as usize) {Univ::Param(name)=>{if *name!=params[i] {return false;}},_=>return false}
            i+=1;
        }}
        proof! {assert(identity_args(source@,params@,args@));
            assert forall |values:Valuation,name:u32| #[trigger] substituted(source@,params@,args@,values)(name)==values(name) by {
                identity_reading(source@,params@,args@,values);
            }
        }
        true
    }
}
verified_fn! {
    pub(crate) fn lookup(params:&[u32],args:&[u32],name:u32) -> (result:Option<u32>)
    [requires params.len()==args.len(),ensures result==selected(params@,args@,name),]
    {
        let mut i=0usize;
        proof! {assert(params@.skip(0) =~= params@);assert(args@.skip(0) =~= args@);}
        verified_while! { (i<params.len()) [invariant i<=params.len(),params.len()==args.len(),
            selected(params@,args@,name)==selected(params@.skip(i as int),args@.skip(i as int),name),
            decreases params.len()-i,] {
            if params[i]==name {return Some(args[i]);}
            proof! {
                assert(params@.skip(i as int).skip(1) =~= params@.skip(i as int+1));
                assert(args@.skip(i as int).skip(1) =~= args@.skip(i as int+1));
            }
            i+=1;
        }}
        None
    }
}
verified_fn! {
    pub(crate) fn substitute(source:&mut Arena<Univ>,hints:&mut Interner<Univ>,index:u32,params:&[u32],args:&[u32]) -> (result:Option<u32>)
    [requires source.wf(),valid(source@),source@.len()>0,source@[0]==Univ::Zero,index<source@.len(),params.len()==args.len(),
        forall |i:int| 0<=i<args.len() ==> #[trigger] args@[i]<source@.len(),
        ensures final(source).wf(),valid(final(source)@),prefix(old(source)@,final(source)@),final(source)@.len()>0,final(source)@[0]==Univ::Zero,
            match result {None=>true,Some(result)=>result<final(source)@.len()
                && (forall |values:Valuation| #[trigger] read(final(source)@,result as nat,values)==read(old(source)@,index as nat,substituted(old(source)@,params@,args@,values)))},
        decreases index,]
    {
        let _source=snapshot!(source@);
        let node=*source.get(index as usize);
        match node {
            Univ::Zero=>{
                proof! {assert forall |values:Valuation| #[trigger] read(source@,0,values)==read(_source@,index as nat,substituted(_source@,params@,args@,values)) by {reveal_with_fuel(read,2);}}
                Some(0)
            },
            Univ::Param(name)=>{
                let result=lookup(params,args,name);
                proof! {selected_member(params@,args@,name);}
                match result {
                    Some(result)=>{
                        proof! {
                            let i=choose |i:int| 0<=i<args.len() && args@[i]==result;
                            assert(result<source@.len());
                            assert forall |values:Valuation| #[trigger] read(source@,result as nat,values)==read(_source@,index as nat,substituted(_source@,params@,args@,values)) by {reveal_with_fuel(read,2);}
                        }
                        Some(result)
                    },
                    None=>{
                        proof! {assert forall |values:Valuation| #[trigger] read(source@,index as nat,values)==read(_source@,index as nat,substituted(_source@,params@,args@,values)) by {reveal_with_fuel(read,2);}}
                        Some(index)
                    },
                }
            },
            Univ::Succ(child)=>{
                let Some(a)=substitute(source,hints,child,params,args) else {return None;};
                let _middle=snapshot!(source@);
                let result=crate::verified_level_store::intern(source,hints,Univ::Succ(a));
                proof! {if let Some(result)=result {
                    assert forall |values:Valuation| #[trigger] read(source@,result as nat,values)==read(_source@,index as nat,substituted(_source@,params@,args@,values)) by {
                        assert(read(_middle@,a as nat,values)==read(_source@,child as nat,substituted(_source@,params@,args@,values)));
                        reveal_with_fuel(read,2);
                    }
                }}
                result
            },
            Univ::Max(left,right)|Univ::IMax(left,right)=>{
                let Some(a)=substitute(source,hints,left,params,args) else {return None;};
                let _middle=snapshot!(source@);
                let Some(b)=substitute(source,hints,right,params,args) else {return None;};
                let _arguments=snapshot!(source@);
                let result=if let Univ::Max(..)=node {crate::verified_level_store::make_max(source,hints,a,b)}
                    else {crate::verified_level_store::make_imax(source,hints,a,b)};
                proof! {if let Some(result)=result {
                    assert forall |values:Valuation| #[trigger] read(source@,result as nat,values)==read(_source@,index as nat,substituted(_source@,params@,args@,values)) by {
                        assert(read(_middle@,a as nat,values)==read(_source@,left as nat,substituted(_source@,params@,args@,values)));
                        reading_prefix(_middle@,_arguments@,a as nat,values);
                        substitution_prefix(_source@,_middle@,right as nat,params@,args@,values);
                        assert(read(_arguments@,b as nat,values)==read(_middle@,right as nat,substituted(_middle@,params@,args@,values)));
                        reveal_with_fuel(read,2);
                    }
                }}
                result
            },
        }
    }
}
