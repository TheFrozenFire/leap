//! Actual universe parameter validation with checked DAG references.
#[cfg(verus)]
use crate::level_scope_model::*;
use crate::{arena::Arena, level_ast::Univ};
#[cfg(verus)]
use vstd::prelude::*;
verified_fn! {
    pub(crate) fn allowed(source:&Arena<Univ>,index:u32,params:&[u32]) -> (result:bool)
    [ensures result==uses_only(source@,index as nat,params@),decreases index,]
    {
        let Some(level)=source.try_get(index as usize) else {return false;};
        match level {
            Univ::Zero=>true,Univ::Param(name)=>params.contains(name),
            Univ::Succ(a)=>*a<index && allowed(source,*a,params),
            Univ::Max(a,b)|Univ::IMax(a,b)=>*a<index && *b<index
                && allowed(source,*a,params) && allowed(source,*b,params),
        }
    }
}
