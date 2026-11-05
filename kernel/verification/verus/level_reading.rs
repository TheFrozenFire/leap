//! Natural-number reading of the actual universe constructors.
use vstd::prelude::*;
use crate::level_ast::Univ;
verus! {
    pub type Valuation=spec_fn(u32)->nat;
    pub open spec fn maximum(a:nat,b:nat) -> nat {if a>=b {a} else {b}}
    pub open spec fn read(source:Seq<Univ>,index:nat,values:Valuation) -> nat
        decreases index,
    {
        if index>=source.len() {0}
        else {match source[index as int] {
            Univ::Zero=>0,
            Univ::Param(n)=>values(n),
            Univ::Succ(a)=>if a<index {read(source,a as nat,values)+1} else {0},
            Univ::Max(a,b)=>if a<index && b<index {maximum(read(source,a as nat,values),read(source,b as nat,values))} else {0},
            Univ::IMax(a,b)=>if a<index && b<index {
                if read(source,b as nat,values)==0 {0}
                else {maximum(read(source,a as nat,values),read(source,b as nat,values))}
            } else {0},
        }}
    }
}
