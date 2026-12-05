//! Shared universe normalization and case splitting; executable bodies are
//! checked against natural-number semantics by Verus.
use crate::arena::Arena;
#[cfg(verus)]
use crate::comparison;
use crate::level_ast::Univ;
#[cfg(verus)]
use crate::normalization_model::*;
#[cfg(not(verus))]
use crate::verified_level as comparison;
#[cfg(verus)]
use vstd::prelude::*;
pub(crate) type Mono = (Option<u32>, u32);
pub(crate) type Choice = (u32, bool);
verified_items! {
    #[derive(Clone,Copy)]
    pub(crate) enum Classification {Positive,Zero,Variable(u32)}
}

verified_fn! {
    pub(crate) fn find_key(poly:&[Mono],key:Option<u32>) -> (result:Option<usize>)
    [ ensures match result {None=>true,Some(index)=>index<poly.len() && poly@[index as int].0==key}, ]
    {
        let mut index=0usize;
        verified_while! { (index<poly.len()) [ invariant index<=poly.len(),
            decreases poly.len()-index, ] {
            if poly[index].0==key {return Some(index);}
            index+=1;
        } }
        None
    }
}

verified_fn! {
    pub(crate) fn insert(poly:&mut Vec<Mono>,entry:Mono) -> (result:Option<()>)
    [ ensures match result {
            None=>final(poly)@==old(poly)@,
            Some(())=> final(poly).len()>0 && final(poly).len()<=old(poly).len()+1
                && (forall |i:int| 0<=i<final(poly).len() ==> final(poly)@[i]==entry
                    || #[trigger] belongs(old(poly)@,final(poly)@[i]))
                && (forall |values:Valuation| #[trigger] value(final(poly)@,values)
                    == maximum(value(old(poly)@,values),monomial(entry,values))),
        }, ]
    {
        let _before=snapshot!(poly@);
        if let Some(index)=find_key(poly,entry.0) {
            let current=poly[index];
            if current.1<entry.1 {
                poly[index]=entry;
                proof! { assert forall |i:int| 0<=i<poly.len() implies poly@[i]==entry || #[trigger] belongs(_before@,poly@[i]) by {
                    if i!=index {assert(poly@[i]==_before@[i]);}
                } }
                proof! { assert forall |values:Valuation| #[trigger] value(poly@,values)
                    == maximum(value(_before@,values),monomial(entry,values)) by {
                    update_value(_before@,index as int,entry,values);
                } }
            } else {
                proof! { assert forall |i:int| 0<=i<poly.len() implies poly@[i]==entry || #[trigger] belongs(_before@,poly@[i]) by {
                    assert(poly@[i]==_before@[i]);
                } }
                proof! { assert forall |values:Valuation| #[trigger] value(poly@,values)
                    == maximum(value(_before@,values),monomial(entry,values)) by {
                    member_bound(_before@,values,index as int);
                    assert(monomial(entry,values)<=monomial(current,values));
                } }
            }
            Some(())
        } else {
            if poly.len()==usize::MAX {return None;}
            poly.push(entry);
            proof! { assert forall |i:int| 0<=i<poly.len() implies poly@[i]==entry || #[trigger] belongs(_before@,poly@[i]) by {
                if i<_before@.len() {assert(poly@[i]==_before@[i]);}
            } }
            proof! { assert forall |values:Valuation| #[trigger] value(poly@,values)
                == maximum(value(_before@,values),monomial(entry,values)) by {
                push_value(_before@,entry,values);
            } }
            Some(())
        }
    }
}

verified_fn! {
    pub(crate) fn lookup(choices:&[Choice],name:u32,start:usize) -> (result:Option<bool>)
    [ requires start<=choices.len(),
        ensures result==decision(choices@.skip(start as int),name),
        decreases choices.len()-start, ]
    {
        if start==choices.len() {None}
        else {
            let (key,bit)=choices[start];
            if key==name {Some(bit)}
            else {
                proof! {assert(choices@.skip(start as int).drop_first() =~= choices@.skip(start as int+1));}
                lookup(choices,name,start+1)
            }
        }
    }
}

verified_fn! {
    pub(crate) fn merge(lhs:&mut Vec<Mono>,rhs:&[Mono]) -> (result:Option<()>)
    [ requires old(lhs).len()>0,
        ensures result.is_some() ==> final(lhs).len()>0
            && (forall |i:int| 0<=i<final(lhs).len() ==>
                #[trigger] belongs(old(lhs)@,final(lhs)@[i])
                || #[trigger] belongs(rhs@,final(lhs)@[i]))
            && (forall |values:Valuation| #[trigger] value(final(lhs)@,values)
                ==maximum(value(old(lhs)@,values),value(rhs@,values))), ]
    {
        let _before=snapshot!(lhs@);
        proof! { assert forall |i:int| 0<=i<lhs.len() implies #[trigger] belongs(_before@,lhs@[i]) by {assert(lhs@[i]==_before@[i]);} }
        let mut index=0usize;
        verified_while! { (index<rhs.len()) [ invariant index<=rhs.len(),_before@==old(lhs)@,lhs.len()>0,
                forall |i:int| 0<=i<lhs.len() ==>
                    #[trigger] belongs(_before@,lhs@[i])
                    || #[trigger] belongs(rhs@.take(index as int),lhs@[i]),
                forall |values:Valuation| #[trigger] value(lhs@,values)
                    ==maximum(value(_before@,values),value(rhs@.take(index as int),values)),
            decreases rhs.len()-index, ] {
            let _previous=snapshot!(lhs@);
            proof! { assert forall |i:int| 0<=i<_previous@.len() implies #[trigger] belongs(_before@,_previous@[i]) || #[trigger] belongs(rhs@.take(index as int),_previous@[i]) by {
                assert(_previous@[i]==lhs@[i]);
            } }
            insert(lhs,rhs[index])?;
            proof! {
                assert forall |i:int| 0<=i<lhs.len() implies
                    #[trigger] belongs(_before@,lhs@[i])
                    || #[trigger] belongs(rhs@.take(index as int+1),lhs@[i]) by {
                    if lhs@[i]!=rhs@[index as int] {
                        assert(belongs(_previous@,lhs@[i]));
                        let k=choose |k:int| 0<=k<_previous@.len() && lhs@[i]==_previous@[k];
                        assert(belongs(_before@,_previous@[k]) || belongs(rhs@.take(index as int),_previous@[k]));
                        if !belongs(_before@,_previous@[k]) {
                            let j=choose |j:int| 0<=j<index && rhs@.take(index as int)[j]==_previous@[k];
                            assert(rhs@.take(index as int+1)[j]==_previous@[k]);
                        }
                    } else {
                        assert(rhs@.take(index as int+1)[index as int]==lhs@[i]);
                    }
                }
                assert(rhs@.take(index as int+1) =~= rhs@.take(index as int).push(rhs@[index as int]));
                assert forall |values:Valuation| #[trigger] value(lhs@,values)
                    ==maximum(value(_before@,values),value(rhs@.take(index as int+1),values)) by {
                    push_value(rhs@.take(index as int),rhs@[index as int],values);
                }
            }
            index+=1;
        } }
        proof! { assert(rhs@.take(index as int) =~= rhs@); }
        proof! { assert forall |i:int| 0<=i<lhs.len() implies
            #[trigger] belongs(_before@,lhs@[i])
            || #[trigger] belongs(rhs@,lhs@[i]) by {} }
        Some(())
    }
}

verified_fn! {
    pub(crate) fn increment(poly:&mut [Mono]) -> (result:Option<()>)
    [ requires old(poly).len()>0,
        ensures result.is_some() ==> final(poly).len()==old(poly).len()
            && (forall |i:int| 0<=i<old(poly).len() ==> final(poly)@[i].0==old(poly)@[i].0
                && final(poly)@[i].1 as nat==old(poly)@[i].1 as nat+1)
            && (forall |values:Valuation| #[trigger] value(final(poly)@,values)==value(old(poly)@,values)+1), ]
    {
        let _before=snapshot!(poly@);
        let mut index=0usize;
        verified_while! { (index<poly.len()) [ invariant _before@==old(poly)@,poly.len()==_before@.len(),_before@.len()>0,index<=poly.len(),
                forall |i:int| 0<=i<poly.len() ==> poly@[i].0==_before@[i].0
                    && poly@[i].1 as nat==_before@[i].1 as nat+(if i<index {1nat} else {0nat}),
            decreases poly.len()-index, ] {
            let (key,offset)=poly[index];
            let next=offset.checked_add(1)?;
            poly[index]=(key,next);
            index+=1;
        } }
        proof! {
            assert forall |values:Valuation| #[trigger] value(poly@,values)==value(_before@,values)+1 by {
                shifted_value(_before@,poly@,values);
            }
        }
        Some(())
    }
}

verified_fn! {
    pub(crate) fn classify(poly:&[Mono]) -> (result:Classification)
    [ ensures match result {
            Classification::Positive=>forall |values:Valuation| #[trigger] value(poly@,values)>0,
            Classification::Zero=>forall |values:Valuation| #[trigger] value(poly@,values)==0,
            Classification::Variable(name)=>exists |i:int| 0<=i<poly.len() && poly@[i]==(Some(name),0u32),
        }, ]
    {
        let mut variable=None;
        let mut index=0usize;
        verified_while! { (index<poly.len()) [ invariant index<=poly.len(),
                match variable {
                    Some(name)=>exists |i:int| 0<=i<index && poly@[i]==(Some(name),0u32),
                    None=>forall |i:int| 0<=i<index ==> poly@[i]==(None,0u32),
                },
            decreases poly.len()-index, ] {
            let (key,offset)=poly[index];
            if offset>0 {
                proof! {
                    assert forall |values:Valuation| #[trigger] value(poly@,values)>0 by {
                        member_bound(poly@,values,index as int);
                    }
                }
                return Classification::Positive;
            }
            if key.is_some() {variable=key;}
            index+=1;
        } }
        match variable {
            Some(name)=>Classification::Variable(name),
            None=>{
                proof! {
                    assert forall |values:Valuation| #[trigger] value(poly@,values)==0 by {
                        all_zero(poly@,values);
                    }
                }
                Classification::Zero
            },
        }
    }
}

verified_fn! {
    #[cfg_attr(verus, verifier::rlimit(20))]
pub(crate) fn normalize(source:&Arena<Univ>,id:u32,choices:&[Choice]) -> (result:Option<Result<Vec<Mono>,u32>>)
    [ ensures match result {
            None=>true,
            Some(Err(name))=>decision(choices@,name).is_none() && has_parameter(source@,name),
            Some(Ok(poly))=>normalized(source@,id,choices@,poly@),
        },
        decreases id, ]
    {
        let node=*source.try_get(id as usize)?;
        proof! { reveal_with_fuel(value,2); }
        match node {
            Univ::Zero=>{
                let poly=vec![(None,0)];proof! { assert(normalized(source@,id,choices@,poly@)); }Some(Ok(poly))
            },
            Univ::Param(name)=>{
                proof! {assert(source@[id as int]==Univ::Param(name));assert(has_parameter(source@,name));}
                proof! { assert(choices@.skip(0) =~= choices@); }
                let selected=lookup(choices,name,0);
                let mut poly=Vec::new();
                match selected {
                    None=>poly.push((Some(name),0)),
                    Some(false)=>poly.push((None,0)),
                    Some(true)=>poly.push((Some(name),1)),
                }
                proof! { assert(poly_ok(source@,choices@,poly@)); }
                proof! { assert forall |values:Valuation| #[trigger] value(poly@,values)==read(source@,id as nat,assignment(choices@,values)) by {
                    assert(assignment(choices@,values)(name)==match selected {None=>values(name),Some(false)=>0nat,Some(true)=>values(name)+1});
                } }
                proof! { assert(normalized(source@,id,choices@,poly@)); }Some(Ok(poly))
            },
            Univ::Succ(child)=>{
                if child>=id {return None;}
                let mut poly=match normalize(source,child,choices)? {
                    Ok(poly)=>poly,Err(name)=>return Some(Err(name)),
                };
                let _before=snapshot!(poly@);
                increment(&mut poly)?;
                proof! {increment_ok(source@,choices@,_before@,poly@);}
                proof! { assert(normalized(source@,id,choices@,poly@)); }Some(Ok(poly))
            },
            Univ::Max(a,b)=>{
                if a>=id || b>=id {return None;}
                let mut lhs=match normalize(source,a,choices)? {
                    Ok(poly)=>poly,Err(name)=>return Some(Err(name)),
                };
                let rhs=match normalize(source,b,choices)? {
                    Ok(poly)=>poly,Err(name)=>return Some(Err(name)),
                };
                let _before=snapshot!(lhs@);
                merge(&mut lhs,&rhs)?;
                proof! {merge_ok(source@,choices@,_before@,rhs@,lhs@);}
                proof! { assert(normalized(source@,id,choices@,lhs@)); }Some(Ok(lhs))
            },
            Univ::IMax(a,b)=>{
                if a>=id || b>=id {return None;}
                let rhs=match normalize(source,b,choices)? {
                    Ok(poly)=>poly,Err(name)=>return Some(Err(name)),
                };
                match classify(&rhs) {
                    Classification::Zero=>{
                        let poly=vec![(None,0)];
                        proof! { assert forall |values:Valuation| #[trigger] value(poly@,values)==read(source@,id as nat,assignment(choices@,values)) by {
                            assert(value(rhs@,values)==0);
                            assert(read(source@,b as nat,assignment(choices@,values))==0);
                        } }
                        proof! { assert(normalized(source@,id,choices@,poly@)); }Some(Ok(poly))
                    },
                    Classification::Variable(name)=>{
                        proof! {
                            let j=choose |j:int| 0<=j<rhs.len() && rhs@[j]==(Some(name),0u32);
                            assert(entry_ok(source@,choices@,rhs@[j]));
                        }
                        Some(Err(name))
                    },
                    Classification::Positive=>{
                        let mut lhs=match normalize(source,a,choices)? {
                            Ok(poly)=>poly,Err(name)=>return Some(Err(name)),
                        };
                        let _before=snapshot!(lhs@);
                        merge(&mut lhs,&rhs)?;
                        proof! {merge_ok(source@,choices@,_before@,rhs@,lhs@);}
                        proof! { assert(normalized(source@,id,choices@,lhs@)); }Some(Ok(lhs))
                    },
                }
            },
        }
    }
}

verified_fn! {
    pub(crate) fn extend(choices:&[Choice],name:u32,bit:bool) -> (result:Option<Vec<Choice>>)
    [ ensures match result {None=>true,Some(out)=>out@==choices@.push((name,bit))}, ]
    {
        if choices.len()==usize::MAX {return None;}
        let mut out=Vec::new();
        let mut index=0usize;
        verified_while! { (index<choices.len()) [ invariant index<=choices.len(),out@==choices@.take(index as int),
            decreases choices.len()-index, ] {
            out.push(choices[index]);
            proof! {assert(choices@.take(index as int+1) =~= choices@.take(index as int).push(choices@[index as int]));}
            index+=1;
        } }
        proof! { assert(out@==choices@); }
        out.push((name,bit));
        Some(out)
    }
}

verified_fn! {
    pub(crate) fn compare(source:&Arena<Univ>,a:u32,b:u32,choices:&[Choice]) -> (result:bool)
    [ ensures result ==> ordered(source@,a,b,choices@),
        decreases unassigned(source@,choices@), ]
    {
        if a==b {return true;}
        let lhs=match normalize(source,a,choices) {None=>return false,Some(p)=>p};
        let rhs=match normalize(source,b,choices) {None=>return false,Some(p)=>p};
        let name=match (lhs,rhs) {
            (Ok(left),Ok(right))=>{
                let result=comparison::polynomial_le(&left,&right,0);
                proof! {
                    if result {
                        assert forall |values:Valuation| #[trigger] read(source@,a as nat,assignment(choices@,values))
                            <=read(source@,b as nat,assignment(choices@,values)) by {
                            domination_sound(left@,right@,values);
                        }
                    }
                }
                return result;
            },
            (Err(name),_)|(_,Err(name))=>name,
        };
        let zero=match extend(choices,name,false) {Some(c)=>c,None=>return false};
        proof! {assigning_progress(source@,choices@,name,false);}
        if !compare(source,a,b,&zero) {return false;}
        let positive=match extend(choices,name,true) {Some(c)=>c,None=>return false};
        proof! {assigning_progress(source@,choices@,name,true);}
        let result=compare(source,a,b,&positive);
        proof! {if result {combine_cases(source@,a,b,choices@,name);}}
        result
    }
}

verified_fn! {
    pub(crate) fn definitely_positive(source:&Arena<Univ>,id:u32) -> (result:bool)
    [ ensures result ==> forall |values:Valuation| #[trigger] read(source@,id as nat,values)>0,
        decreases id, ]
    {
        let node=match source.try_get(id as usize) {Some(node)=>*node,None=>return false};
        match node {
            Univ::Succ(child)=>{
                if child>=id {return false;}
                proof! { assert forall |values:Valuation| #[trigger] read(source@,id as nat,values)>0 by {
                    assert(read(source@,id as nat,values)==read(source@,child as nat,values)+1);
                } }
                true
            },
            Univ::Max(a,b)=>{
                if a>=id || b>=id {return false;}
                let left=definitely_positive(source,a);
                let right=if left {false} else {definitely_positive(source,b)};
                if left || right {
                    proof! { assert forall |values:Valuation| #[trigger] read(source@,id as nat,values)>0 by {
                        if left {assert(read(source@,a as nat,values)>0);}
                        else {assert(read(source@,b as nat,values)>0);}
                    } }
                }
                left || right
            },
            Univ::IMax(a,b)=>{
                if a>=id || b>=id {return false;}
                let result=definitely_positive(source,b);
                if result {
                    proof! { assert forall |values:Valuation| #[trigger] read(source@,id as nat,values)>0 by {
                        assert(read(source@,b as nat,values)>0);
                    } }
                }
                result
            },
            _=>false,
        }
    }
}

verified_fn! {
    pub(crate) fn less_or_equal(source:&Arena<Univ>,a:u32,b:u32) -> (result:bool)
    [ ensures result ==> forall |values:Valuation| #[trigger] read(source@,a as nat,values)<=read(source@,b as nat,values), ]
    {
        let choices=Vec::new();
        let result=compare(source,a,b,&choices);
        proof! {
            if result {
                assert forall |values:Valuation| #[trigger] read(source@,a as nat,values)<=read(source@,b as nat,values) by {
                    assert forall |name:u32| #[trigger] assignment(choices@,values)(name)==values(name) by {}
                    assert(assignment(choices@,values) =~= values);
                    assert(read(source@,a as nat,assignment(choices@,values))<=read(source@,b as nat,assignment(choices@,values)));
                }
            }
        }
        result
    }
}

verified_fn! {
    pub(crate) fn equivalent(source:&Arena<Univ>,a:u32,b:u32) -> (result:bool)
    [ ensures result ==> forall |values:Valuation| #[trigger] read(source@,a as nat,values)==read(source@,b as nat,values), ]
    {
        less_or_equal(source,a,b) && less_or_equal(source,b,a)
    }
}
