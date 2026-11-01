//! Witness independence for deterministic well-founded recursive elimination.
//! All sets and branching domains may be infinite. No ordinal bound is assumed.
use vstd::prelude::*;
verus! {
    pub open spec fn well_founded<W>(witnesses:ISet<W>,before:spec_fn(W,W)->bool) -> bool {
        forall |subset:ISet<W>| subset.subset_of(witnesses) && (exists |w:W| subset.contains(w)) ==>
            exists |minimal:W| #[trigger] subset.contains(minimal)
                && forall |child:W| #[trigger] subset.contains(child) ==> !before(child,minimal)
    }
    pub open spec fn results<W,I,P,V>(w:W,index:spec_fn(W)->I,positions:spec_fn(I)->ISet<P>,
        child:spec_fn(W,P)->W,fold:spec_fn(W)->V) -> IMap<P,V>
    {
        IMap::new(|p:P|positions(index(w)).contains(p),|p:P|fold(child(w,p)))
    }
    pub open spec fn deterministic<W,I,P>(witnesses:ISet<W>,index:spec_fn(W)->I,positions:spec_fn(I)->ISet<P>,
        child_index:spec_fn(I,P)->I,child:spec_fn(W,P)->W,before:spec_fn(W,W)->bool) -> bool
    {
        forall |w:W,p:P| witnesses.contains(w) && #[trigger] positions(index(w)).contains(p) ==>
            witnesses.contains(child(w,p)) && before(child(w,p),w)
                && index(child(w,p))==child_index(index(w),p)
    }
    pub proof fn witness_independence<W,I,P,V>(witnesses:ISet<W>,index:spec_fn(W)->I,positions:spec_fn(I)->ISet<P>,
        child_index:spec_fn(I,P)->I,child:spec_fn(W,P)->W,before:spec_fn(W,W)->bool,
        step:spec_fn(I,IMap<P,V>)->V,fold:spec_fn(W)->V)
        requires well_founded(witnesses,before),deterministic(witnesses,index,positions,child_index,child,before),
            forall |w:W| #[trigger] witnesses.contains(w) ==> fold(w)==step(index(w),results(w,index,positions,child,fold)),
        ensures forall |a:W,b:W| witnesses.contains(a) && witnesses.contains(b) && index(a)==index(b)
            ==> #[trigger] fold(a)==#[trigger] fold(b),
    {
        let bad=ISet::new(|w:W|witnesses.contains(w) && exists |other:W|
            witnesses.contains(other) && index(w)==index(other) && fold(w)!=fold(other));
        if exists |w:W| bad.contains(w) {
            assert(bad.subset_of(witnesses));
            let w=choose |w:W| bad.contains(w) && forall |c:W| bad.contains(c) ==> !before(c,w);
            let other=choose |other:W| witnesses.contains(other) && index(w)==index(other) && fold(w)!=fold(other);
            assert(witnesses.contains(w));
            let a=results(w,index,positions,child,fold);let b=results(other,index,positions,child,fold);
            reveal(deterministic);
            assert forall |p:P| #[trigger] positions(index(w)).contains(p) implies a[p]==b[p] by {
                assert(witnesses.contains(w));assert(positions(index(w)).contains(p));
                assert(witnesses.contains(child(w,p)) && before(child(w,p),w));
                assert(witnesses.contains(child(other,p)));
                assert(index(child(w,p))==index(child(other,p)));
                assert(!bad.contains(child(w,p)));
                if fold(child(w,p))!=fold(child(other,p)) {assert(bad.contains(child(w,p)));}
            }
            assert(a =~= b);
            assert(fold(w)==fold(other));
            assert(false);
        }
        assert forall |a:W,b:W| witnesses.contains(a) && witnesses.contains(b) && index(a)==index(b)
            implies #[trigger] fold(a)==#[trigger] fold(b) by {
            if fold(a)!=fold(b) {assert(bad.contains(a));}
        }
    }
    pub proof fn natural_minimum(subset:ISet<nat>,member:nat)
        requires subset.contains(member),
        ensures exists |minimum:nat| subset.contains(minimum)
            && forall |x:nat| #[trigger] subset.contains(x) ==> !(x<minimum),
        decreases member,
    {
        if exists |x:nat| subset.contains(x) && x<member {
            let x=choose |x:nat| subset.contains(x) && x<member;natural_minimum(subset,x);
        } else {
            assert forall |x:nat| #[trigger] subset.contains(x) implies !(x<member) by {}
        }
    }
    pub open spec fn naturals() -> ISet<nat> {ISet::new(|_:nat|true)}
    pub proof fn natural_well_founded()
        ensures well_founded(naturals(),|a:nat,b:nat|a<b),
    {
        assert forall |subset:ISet<nat>| #[trigger] subset.subset_of(naturals()) && (exists |w:nat|subset.contains(w))
            implies exists |minimal:nat| #[trigger] subset.contains(minimal)
                && forall |child:nat| #[trigger] subset.contains(child) ==> !(child<minimal) by {
            let member=choose |w:nat|subset.contains(w);natural_minimum(subset,member);
        }
    }
    pub proof fn duplicated_witness_example()
        ensures well_founded(naturals(),|a:nat,b:nat|a<b),
    {
        let witnesses=naturals();
        let index:spec_fn(nat)->nat=|w:nat|w/2;
        let positions:spec_fn(nat)->ISet<nat>=|i:nat|if i==0 {ISet::empty()} else {ISet::empty().insert(0)};
        let child_index:spec_fn(nat,nat)->nat=|i:nat,_:nat|(i-1) as nat;
        let child:spec_fn(nat,nat)->nat=|w:nat,_:nat|(w-2) as nat;
        let before:spec_fn(nat,nat)->bool=|a:nat,b:nat|a<b;
        let fold:spec_fn(nat)->nat=|w:nat|w/2;
        let step:spec_fn(nat,IMap<nat,nat>)->nat=|i:nat,r:IMap<nat,nat>|if i==0 {0} else {r[0]+1};
        natural_well_founded();
        assert forall |w:nat,p:nat| witnesses.contains(w) && positions(index(w)).contains(p) implies
            #[trigger] witnesses.contains(child(w,p)) && before(child(w,p),w)
                && index(child(w,p))==child_index(index(w),p) by {
            assert(w>=2);assert((w-2) as nat/2+1==w/2);
        }
        assert forall |w:nat| #[trigger] witnesses.contains(w) implies fold(w)==step(index(w),results(w,index,positions,child,fold)) by {
            if w/2!=0 {assert(w>=2);assert((w-2) as nat/2+1==w/2);}
        }
        witness_independence(witnesses,index,positions,child_index,child,before,step,fold);
    }
}
fn main(){}
