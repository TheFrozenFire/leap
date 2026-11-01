use vstd::prelude::*;
use crate::level_ast::Univ;
use crate::verified_universe::{Mono,Choice};
use crate::comparison;
pub use crate::level_reading::{Valuation,maximum,read};
verus! {
    pub open spec fn monomial(entry:Mono,values:Valuation) -> nat {
        entry.1 as nat + match entry.0 {None=>0,Some(n)=>values(n)}
    }
    pub open spec fn value(poly:Seq<Mono>,values:Valuation) -> nat
        decreases poly.len(),
    {if poly.len()==0 {0} else {maximum(monomial(poly[0],values),value(poly.drop_first(),values))}}
    pub proof fn member_bound(poly:Seq<Mono>,values:Valuation,index:int)
        requires 0 <= index < poly.len(),
        ensures monomial(poly[index],values) <= value(poly,values),
        decreases poly.len(),
    {
        if index>0 {member_bound(poly.drop_first(),values,index-1);assert(poly.drop_first()[index-1]==poly[index]);}
    }
    pub proof fn dominated_value(entry:Mono,rhs:Seq<Mono>,values:Valuation)
        requires comparison::entry_dominated(entry,rhs),
        ensures monomial(entry,values)<=value(rhs,values),
    {
        let j=choose |j:int| 0<=j<rhs.len() && comparison::sufficient(entry.0,entry.1,rhs[j]);
        member_bound(rhs,values,j);
        assert(monomial(entry,values)<=monomial(rhs[j],values));
    }
    pub proof fn domination_sound(lhs:Seq<Mono>,rhs:Seq<Mono>,values:Valuation)
        requires forall |i:int| 0<=i<lhs.len() ==> #[trigger] comparison::entry_dominated(lhs[i],rhs),
        ensures value(lhs,values)<=value(rhs,values),
        decreases lhs.len(),
    {
        if lhs.len()>0 {
            dominated_value(lhs[0],rhs,values);
            assert forall |i:int| 0<=i<lhs.drop_first().len()
                implies #[trigger] comparison::entry_dominated(lhs.drop_first()[i],rhs) by {
                assert(lhs.drop_first()[i]==lhs[i+1]);
            }
            domination_sound(lhs.drop_first(),rhs,values);
        }
    }
    pub proof fn push_value(poly:Seq<Mono>,entry:Mono,values:Valuation)
        ensures value(poly.push(entry),values)==maximum(value(poly,values),monomial(entry,values)),
        decreases poly.len(),
    {
        reveal_with_fuel(value,3);
        if poly.len()>0 {
            assert(poly.push(entry).drop_first() =~= poly.drop_first().push(entry));
            push_value(poly.drop_first(),entry,values);
        }
    }
    pub proof fn update_value(poly:Seq<Mono>,index:int,entry:Mono,values:Valuation)
        requires 0<=index<poly.len(),monomial(poly[index],values)<=monomial(entry,values),
        ensures value(poly.update(index,entry),values)==maximum(value(poly,values),monomial(entry,values)),
        decreases poly.len(),
    {
        reveal_with_fuel(value,3);
        if index>0 {
            assert(poly.update(index,entry).drop_first() =~= poly.drop_first().update(index-1,entry));
            update_value(poly.drop_first(),index-1,entry,values);
            assert(poly.update(index,entry)[0]==poly[0]);
            assert(value(poly.update(index,entry),values)==maximum(monomial(poly[0],values),
                maximum(value(poly.drop_first(),values),monomial(entry,values))));
        } else {
            assert(poly.update(index,entry).drop_first() =~= poly.drop_first());
            assert(value(poly.update(index,entry),values)==maximum(monomial(entry,values),value(poly.drop_first(),values)));
        }
    }
    pub open spec fn decision(choices:Seq<Choice>,name:u32) -> Option<bool>
        decreases choices.len(),
    {
        if choices.len()==0 {None}
        else if choices[0].0==name {Some(choices[0].1)}
        else {decision(choices.drop_first(),name)}
    }
    pub open spec fn assignment(choices:Seq<Choice>,values:Valuation) -> Valuation {
        |name:u32| match decision(choices,name) {None=>values(name),Some(false)=>0,Some(true)=>values(name)+1}
    }
    pub open spec fn has_parameter(source:Seq<Univ>,name:u32) -> bool {
        exists |i:int| 0<=i<source.len() && #[trigger] source[i]==Univ::Param(name)
    }
    pub open spec fn entry_ok(source:Seq<Univ>,choices:Seq<Choice>,entry:Mono) -> bool {
        match entry.0 {
            None=>true,
            Some(name)=>has_parameter(source,name) && match decision(choices,name) {
                None=>true,Some(false)=>false,Some(true)=>entry.1>0,
            },
        }
    }
    pub open spec fn poly_ok(source:Seq<Univ>,choices:Seq<Choice>,poly:Seq<Mono>) -> bool {
        poly.len()>0 && forall |i:int| 0<=i<poly.len() ==> #[trigger] entry_ok(source,choices,poly[i])
    }
    pub open spec fn belongs(poly:Seq<Mono>,entry:Mono) -> bool {
        exists |j:int| 0<=j<poly.len() && poly[j]==entry
    }
    pub proof fn shifted_value(before:Seq<Mono>,after:Seq<Mono>,values:Valuation)
        requires before.len()>0,after.len()==before.len(),
            forall |i:int| 0<=i<before.len() ==> after[i].0==before[i].0
                && after[i].1 as nat==before[i].1 as nat+1,
        ensures value(after,values)==value(before,values)+1,
        decreases before.len(),
    {
        reveal_with_fuel(value,3);
        if before.len()>1 {
            assert forall |i:int| 0<=i<before.drop_first().len() implies
                after.drop_first()[i].0==before.drop_first()[i].0
                && after.drop_first()[i].1 as nat==before.drop_first()[i].1 as nat+1 by {
                assert(after.drop_first()[i]==after[i+1]);
                assert(before.drop_first()[i]==before[i+1]);
            }
            shifted_value(before.drop_first(),after.drop_first(),values);
        }
    }
    pub proof fn all_zero(poly:Seq<Mono>,values:Valuation)
        requires forall |i:int| 0<=i<poly.len() ==> poly[i]==(None,0u32),
        ensures value(poly,values)==0,
        decreases poly.len(),
    {
        if poly.len()>0 {
            assert forall |i:int| 0<=i<poly.drop_first().len() implies poly.drop_first()[i]==(None,0u32) by {
                assert(poly.drop_first()[i]==poly[i+1]);
            }
            all_zero(poly.drop_first(),values);
        }
    }
    pub proof fn merge_ok(source:Seq<Univ>,choices:Seq<Choice>,lhs:Seq<Mono>,rhs:Seq<Mono>,out:Seq<Mono>)
        requires poly_ok(source,choices,lhs),poly_ok(source,choices,rhs),out.len()>0,
            forall |i:int| 0<=i<out.len() ==>
                #[trigger] belongs(lhs,out[i])
                || #[trigger] belongs(rhs,out[i]),
        ensures poly_ok(source,choices,out),
    {
        assert forall |i:int| 0<=i<out.len() implies #[trigger] entry_ok(source,choices,out[i]) by {
            assert(belongs(lhs,out[i]) || belongs(rhs,out[i]));
            if belongs(lhs,out[i]) {
                let j=choose |j:int| 0<=j<lhs.len() && out[i]==lhs[j];
                assert(entry_ok(source,choices,lhs[j]));
            } else {
                let j=choose |j:int| 0<=j<rhs.len() && out[i]==rhs[j];
                assert(entry_ok(source,choices,rhs[j]));
            }
        }
    }
    pub proof fn increment_ok(source:Seq<Univ>,choices:Seq<Choice>,before:Seq<Mono>,after:Seq<Mono>)
        requires poly_ok(source,choices,before),after.len()==before.len(),
            forall |i:int| 0<=i<before.len() ==> after[i].0==before[i].0 && after[i].1 as nat==before[i].1 as nat+1,
        ensures poly_ok(source,choices,after),
    {
        assert forall |i:int| 0<=i<after.len() implies #[trigger] entry_ok(source,choices,after[i]) by {
            assert(entry_ok(source,choices,before[i]));
        }
    }
    pub open spec fn normalized(source:Seq<Univ>,id:u32,choices:Seq<Choice>,poly:Seq<Mono>) -> bool {
        poly_ok(source,choices,poly) && forall |values:Valuation| #[trigger] value(poly,values)==read(source,id as nat,assignment(choices,values))
    }
    pub proof fn decision_push(choices:Seq<Choice>,name:u32,bit:bool,key:u32)
        requires decision(choices,name).is_none(),
        ensures decision(choices.push((name,bit)),key)==if key==name {Some(bit)} else {decision(choices,key)},
        decreases choices.len(),
    {
        reveal_with_fuel(decision,2);
        if choices.len()>0 && choices[0].0!=key {
            assert(choices.push((name,bit)).drop_first() =~= choices.drop_first().push((name,bit)));
            decision_push(choices.drop_first(),name,bit,key);
        }
    }
    pub open spec fn unassigned(source:Seq<Univ>,choices:Seq<Choice>) -> nat
        decreases source.len(),
    {
        if source.len()==0 {0}
        else {unassigned(source.drop_first(),choices)+match source[0] {
            Univ::Param(name)=>if decision(choices,name).is_none() {1nat} else {0nat},
            _=>0nat,
        }}
    }
    pub proof fn assigning_progress(source:Seq<Univ>,choices:Seq<Choice>,name:u32,bit:bool)
        requires decision(choices,name).is_none(),
        ensures unassigned(source,choices.push((name,bit)))<=unassigned(source,choices),
            has_parameter(source,name) ==> unassigned(source,choices.push((name,bit)))<unassigned(source,choices),
        decreases source.len(),
    {
        if source.len()>0 {
            assigning_progress(source.drop_first(),choices,name,bit);
            match source[0] {
                Univ::Param(key)=>{decision_push(choices,name,bit,key);},
                _=>{},
            }
            if has_parameter(source,name) && source[0]!=Univ::Param(name) {
                let i=choose |i:int| 0<=i<source.len() && source[i]==Univ::Param(name);
                assert(i>0);
                assert(source.drop_first()[i-1]==Univ::Param(name));
                assert(has_parameter(source.drop_first(),name));
            }
        }
    }
    pub proof fn assignment_case(choices:Seq<Choice>,name:u32,values:Valuation)
        requires decision(choices,name).is_none(),
        ensures if values(name)==0 {
            assignment(choices.push((name,false)),values)==assignment(choices,values)
        } else {
            assignment(choices.push((name,true)),|key:u32| if key==name {(values(key)-1) as nat} else {values(key)})
                ==assignment(choices,values)
        },
    {
        if values(name)==0 {
            assert forall |key:u32| #[trigger] assignment(choices.push((name,false)),values)(key)
                ==assignment(choices,values)(key) by {
                decision_push(choices,name,false,key);
            }
            assert(assignment(choices.push((name,false)),values) =~= assignment(choices,values));
        } else {
            let adjusted=|key:u32| if key==name {(values(key)-1) as nat} else {values(key)};
            assert forall |key:u32| #[trigger] assignment(choices.push((name,true)),adjusted)(key)
                ==assignment(choices,values)(key) by {
                decision_push(choices,name,true,key);
            }
            assert(assignment(choices.push((name,true)),adjusted) =~= assignment(choices,values));
        }
    }
    pub open spec fn ordered(source:Seq<Univ>,a:u32,b:u32,choices:Seq<Choice>) -> bool {
        forall |values:Valuation| #[trigger] read(source,a as nat,assignment(choices,values))
            <=read(source,b as nat,assignment(choices,values))
    }
    pub proof fn combine_cases(source:Seq<Univ>,a:u32,b:u32,choices:Seq<Choice>,name:u32)
        requires decision(choices,name).is_none(),ordered(source,a,b,choices.push((name,false))),
            ordered(source,a,b,choices.push((name,true))),
        ensures ordered(source,a,b,choices),
    {
        assert forall |values:Valuation| #[trigger] read(source,a as nat,assignment(choices,values))
            <=read(source,b as nat,assignment(choices,values)) by {
            assignment_case(choices,name,values);
            if values(name)==0 {
                assert(read(source,a as nat,assignment(choices.push((name,false)),values))
                    <=read(source,b as nat,assignment(choices.push((name,false)),values)));
            } else {
                let adjusted=|key:u32| if key==name {(values(key)-1) as nat} else {values(key)};
                assert(read(source,a as nat,assignment(choices.push((name,true)),adjusted))
                    <=read(source,b as nat,assignment(choices.push((name,true)),adjusted)));
            }
        }
    }
}
