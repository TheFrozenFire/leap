//! Truth-value, equality-elimination and approved logical-constant semantic lemmas.
//! This is a mathematical set algebra, not a Rust inference refinement.
use vstd::prelude::*;
verus! {
    pub open spec fn truth<V>(marker:V,p:bool) -> ISet<V> {
        if p {ISet::empty().insert(marker)} else {ISet::empty()}
    }
    pub open spec fn proposition<V>(marker:V,p:ISet<V>) -> bool {
        p==ISet::empty() || p==ISet::empty().insert(marker)
    }
    pub open spec fn inhabited<V>(a:ISet<V>) -> bool {exists |x:V| #[trigger] a.contains(x)}
    pub open spec fn implication<V>(marker:V,p:ISet<V>,q:ISet<V>) -> ISet<V> {
        truth(marker,forall |x:V| #[trigger] p.contains(x) ==> inhabited(q))
    }
    pub open spec fn iff<V>(marker:V,p:ISet<V>,q:ISet<V>) -> ISet<V> {
        truth(marker,inhabited(implication(marker,p,q)) && inhabited(implication(marker,q,p)))
    }
    pub open spec fn equality<V,T>(marker:V,a:T,b:T) -> ISet<V> {truth(marker,a==b)}
    pub proof fn truth_inhabited<V>(marker:V,p:bool)
        ensures inhabited(truth(marker,p))==p,truth(marker,p).contains(marker)==p,
            proposition(marker,truth(marker,p)),
    {if p {assert(truth(marker,p).contains(marker));}}
    pub proof fn proof_unique<V>(marker:V,p:ISet<V>,x:V)
        requires proposition(marker,p),p.contains(x),
        ensures x==marker,p==truth(marker,true),
    {}
    pub proof fn false_has_no_member<V>(marker:V,x:V)
        ensures !truth(marker,false).contains(x),
    {}
    pub proof fn proposition_by_inhabitedness<V>(marker:V,p:ISet<V>,q:ISet<V>)
        requires proposition(marker,p),proposition(marker,q),inhabited(p)==inhabited(q),
        ensures p==q,
    {}
    pub proof fn propext<V>(marker:V,p:ISet<V>,q:ISet<V>,h:V)
        requires proposition(marker,p),proposition(marker,q),iff(marker,p,q).contains(h),
        ensures equality(marker,p,q).contains(marker),
    {
        assert(inhabited(p)==inhabited(q));
        proposition_by_inhabitedness(marker,p,q);
    }
    pub proof fn equality_reflexivity<V>(marker:V,a:V)
        ensures equality(marker,a,a).contains(marker),
    {}
    pub proof fn equality_sound<V>(marker:V,a:V,b:V,h:V)
        requires equality(marker,a,b).contains(h),
        ensures a==b,h==marker,
    {}
    pub proof fn equality_elimination<V>(marker:V,a:V,b:V,h:V,motive:spec_fn(V,V)->ISet<V>,base:V)
        requires equality(marker,a,b).contains(h),motive(a,marker).contains(base),
        ensures motive(b,h).contains(base),
    {equality_sound(marker,a,b,h);}
    pub open spec fn choose_member<V>(a:ISet<V>) -> V {
        choose |x:V| a.contains(x)
    }
    pub proof fn classical_choice<V>(marker:V,a:ISet<V>,h:V)
        requires truth(marker,inhabited(a)).contains(h),
        ensures a.contains(choose_member(a)),
    {}
    pub proof fn nonempty_intro<V>(marker:V,a:ISet<V>,x:V)
        requires a.contains(x),
        ensures truth(marker,inhabited(a)).contains(marker),
    {}
    // A proposition-valued inductive erases all constructor witnesses to the
    // same proof. A data-valued eliminator therefore needs rule constancy.
    pub open spec fn erased_recursor<W,V>(witnesses:ISet<W>,rule:spec_fn(W)->V) -> V {
        rule(choose |w:W| witnesses.contains(w))
    }
    pub proof fn erased_recursor_computation<W,V>(witnesses:ISet<W>,rule:spec_fn(W)->V,w:W)
        requires witnesses.contains(w),
            forall |a:W,b:W| witnesses.contains(a) && witnesses.contains(b) ==> #[trigger] rule(a)==#[trigger] rule(b),
        ensures erased_recursor(witnesses,rule)==rule(w),
    {
        let representative=choose |v:W| witnesses.contains(v);
        assert(witnesses.contains(representative));
        assert(rule(representative)==rule(w));
    }
    pub proof fn erased_recursor_member<W,V>(witnesses:ISet<W>,rule:spec_fn(W)->V,motive:ISet<V>)
        requires exists |w:W| #[trigger] witnesses.contains(w),
            forall |w:W| #[trigger] witnesses.contains(w) ==> motive.contains(rule(w)),
        ensures motive.contains(erased_recursor(witnesses,rule)),
    {}
    pub proof fn erased_proof_rule_constancy<W,V>(marker:V,witnesses:ISet<W>,rule:spec_fn(W)->V,motive:ISet<V>)
        requires proposition(marker,motive),
            forall |w:W| #[trigger] witnesses.contains(w) ==> motive.contains(rule(w)),
        ensures forall |a:W,b:W| witnesses.contains(a) && witnesses.contains(b) ==> #[trigger] rule(a)==#[trigger] rule(b),
    {}
    pub proof fn inhabited_logical_example()
        ensures iff(0nat,truth(0nat,true),truth(0nat,true)).contains(0nat),
            !iff(0nat,truth(0nat,true),truth(0nat,false)).contains(0nat),
            equality(0nat,1nat,1nat).contains(0nat),!equality(0nat,1nat,2nat).contains(0nat),
            ISet::empty().insert(3nat).contains(choose_member(ISet::empty().insert(3nat))),
    {
        let a=ISet::empty().insert(3nat);
        assert(a.contains(3nat));
        assert(inhabited(a));
        classical_choice(0nat,a,0nat);
    }
}
fn main(){}
