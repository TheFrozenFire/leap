//! Bounded least-fixed-point and strictly positive constructor lemmas.
//! Supplying a universe-small, constructor-closed carrier and refining the
//! actual inductive generator to this operator are separate obligations.
use vstd::prelude::*;
verus! {
    pub type Operator<V> = spec_fn(ISet<V>)->ISet<V>;
    pub open spec fn monotone<V>(bound:ISet<V>,f:Operator<V>) -> bool {
        forall |a:ISet<V>,b:ISet<V>| a.subset_of(b) && b.subset_of(bound)
            ==> #[trigger] f(a).subset_of(f(b))
    }
    pub open spec fn bounded<V>(bound:ISet<V>,f:Operator<V>) -> bool {
        forall |a:ISet<V>| a.subset_of(bound) ==> #[trigger] f(a).subset_of(bound)
    }
    pub open spec fn prefixed<V>(bound:ISet<V>,f:Operator<V>,a:ISet<V>) -> bool {
        a.subset_of(bound) && f(a).subset_of(a)
    }
    pub open spec fn least<V>(bound:ISet<V>,f:Operator<V>) -> ISet<V> {
        ISet::new(|x:V| bound.contains(x) && forall |a:ISet<V>| #[trigger] prefixed(bound,f,a) ==> a.contains(x))
    }
    pub proof fn least_below<V>(bound:ISet<V>,f:Operator<V>,a:ISet<V>)
        requires prefixed(bound,f,a),
        ensures least(bound,f).subset_of(a),least(bound,f).subset_of(bound),
    {}
    pub proof fn least_is_prefixed<V>(bound:ISet<V>,f:Operator<V>)
        requires monotone(bound,f),bounded(bound,f),
        ensures prefixed(bound,f,least(bound,f)),
    {
        let l=least(bound,f);
        assert(l.subset_of(bound));
        assert(f(l).subset_of(bound));
        assert forall |x:V| #[trigger] f(l).contains(x) implies l.contains(x) by {
            assert forall |a:ISet<V>| #[trigger] prefixed(bound,f,a) implies a.contains(x) by {
                least_below(bound,f,a);
                assert(f(l).subset_of(f(a)));
                assert(f(a).subset_of(a));
            }
        }
        assert(f(l).subset_of(l));
    }
    pub proof fn least_fixed<V>(bound:ISet<V>,f:Operator<V>)
        requires monotone(bound,f),bounded(bound,f),
        ensures f(least(bound,f))==least(bound,f),least(bound,f).subset_of(bound),
    {
        least_is_prefixed(bound,f);
        let l=least(bound,f);
        assert(f(l).subset_of(l));
        assert(f(l).subset_of(bound));
        assert(f(f(l)).subset_of(f(l)));
        least_below(bound,f,f(l));
        assert(f(l) =~= l);
    }
    pub open spec fn satisfying<V>(bound:ISet<V>,p:spec_fn(V)->bool) -> ISet<V> {
        ISet::new(|v:V|bound.contains(v) && p(v))
    }
    pub proof fn induction<V>(bound:ISet<V>,f:Operator<V>,p:spec_fn(V)->bool)
        requires monotone(bound,f),bounded(bound,f),
            forall |x:V| #[trigger] f(satisfying(bound,p)).contains(x) ==> p(x),
        ensures forall |x:V| #[trigger] least(bound,f).contains(x) ==> p(x),
    {
        let good=satisfying(bound,p);
        assert(good.subset_of(bound));
        assert(f(good).subset_of(bound));
        assert forall |x:V| #[trigger] f(good).contains(x) implies good.contains(x) by {
            assert(p(x));
        }
        assert(f(good).subset_of(good));
        least_below(bound,f,good);
    }
    // Each constructor witness packages its tag, nonrecursive fields, index
    // constraints and an arbitrarily large family of recursive children.
    // Witness validity and its recursive positions are fixed independently of
    // the candidate set, which is the essential strict-positivity condition.
    pub open spec fn children_in<V,W,P>(w:W,candidate:ISet<V>,positions:spec_fn(W)->ISet<P>,child:spec_fn(W,P)->V) -> bool {
        forall |p:P| #[trigger] positions(w).contains(p) ==> candidate.contains(child(w,p))
    }
    pub open spec fn constructor_operator<V,W,P>(bound:ISet<V>,witnesses:ISet<W>,
        positions:spec_fn(W)->ISet<P>,child:spec_fn(W,P)->V,encode:spec_fn(W)->V) -> Operator<V>
    {
        |candidate:ISet<V>| ISet::new(|value:V| bound.contains(value) && exists |w:W|
            witnesses.contains(w) && #[trigger] encode(w)==value && children_in(w,candidate,positions,child))
    }
    pub proof fn constructor_positive<V,W,P>(bound:ISet<V>,witnesses:ISet<W>,
        positions:spec_fn(W)->ISet<P>,child:spec_fn(W,P)->V,encode:spec_fn(W)->V)
        ensures monotone(bound,constructor_operator(bound,witnesses,positions,child,encode)),
            bounded(bound,constructor_operator(bound,witnesses,positions,child,encode)),
    {
        let f=constructor_operator(bound,witnesses,positions,child,encode);
        assert forall |a:ISet<V>,b:ISet<V>| a.subset_of(b) && b.subset_of(bound)
            implies #[trigger] f(a).subset_of(f(b)) by {
            assert forall |value:V| #[trigger] f(a).contains(value) implies f(b).contains(value) by {
                let w=choose |w:W| witnesses.contains(w) && encode(w)==value && children_in(w,a,positions,child);
                assert(children_in(w,b,positions,child));
                assert(f(b).contains(encode(w)));
            }
        }
    }
    pub proof fn constructor_closed<V,W,P>(bound:ISet<V>,witnesses:ISet<W>,
        positions:spec_fn(W)->ISet<P>,child:spec_fn(W,P)->V,encode:spec_fn(W)->V,w:W)
        requires witnesses.contains(w),bound.contains(encode(w)),
            children_in(w,least(bound,constructor_operator(bound,witnesses,positions,child,encode)),positions,child),
        ensures least(bound,constructor_operator(bound,witnesses,positions,child,encode)).contains(encode(w)),
    {
        constructor_positive(bound,witnesses,positions,child,encode);
        let f=constructor_operator(bound,witnesses,positions,child,encode);
        least_fixed(bound,f);
        assert(f(least(bound,f)).contains(encode(w)));
    }
    pub proof fn constructor_inversion<V,W,P>(bound:ISet<V>,witnesses:ISet<W>,
        positions:spec_fn(W)->ISet<P>,child:spec_fn(W,P)->V,encode:spec_fn(W)->V,value:V)
        requires least(bound,constructor_operator(bound,witnesses,positions,child,encode)).contains(value),
        ensures exists |w:W| witnesses.contains(w) && #[trigger] encode(w)==value
            && children_in(w,least(bound,constructor_operator(bound,witnesses,positions,child,encode)),positions,child),
    {
        constructor_positive(bound,witnesses,positions,child,encode);
        least_fixed(bound,constructor_operator(bound,witnesses,positions,child,encode));
    }
    pub proof fn constructor_induction<V,W,P>(bound:ISet<V>,witnesses:ISet<W>,
        positions:spec_fn(W)->ISet<P>,child:spec_fn(W,P)->V,encode:spec_fn(W)->V,p:spec_fn(V)->bool)
        requires forall |w:W| witnesses.contains(w) && bound.contains(encode(w))
            && children_in(w,ISet::new(|value:V|bound.contains(value) && p(value)),positions,child)
            ==> #[trigger] p(encode(w)),
        ensures forall |value:V| #[trigger] least(bound,constructor_operator(bound,witnesses,positions,child,encode)).contains(value) ==> p(value),
    {
        constructor_positive(bound,witnesses,positions,child,encode);
        let f=constructor_operator(bound,witnesses,positions,child,encode);
        let good=ISet::new(|value:V|bound.contains(value) && p(value));
        assert forall |value:V| #[trigger] f(good).contains(value) implies p(value) by {
            let w=choose |w:W| witnesses.contains(w) && encode(w)==value && children_in(w,good,positions,child);
            assert(p(encode(w)));
        }
        induction(bound,f,p);
    }
    pub proof fn unique_constructor<V,W,P>(bound:ISet<V>,witnesses:ISet<W>,
        positions:spec_fn(W)->ISet<P>,child:spec_fn(W,P)->V,encode:spec_fn(W)->V,only:W)
        requires forall |w:W| #[trigger] witnesses.contains(w) ==> w==only,
        ensures forall |value:V| #[trigger] least(bound,constructor_operator(bound,witnesses,positions,child,encode)).contains(value)
            ==> value==encode(only),
    {
        assert forall |value:V| #[trigger] least(bound,constructor_operator(bound,witnesses,positions,child,encode)).contains(value)
            implies value==encode(only) by {
            constructor_inversion(bound,witnesses,positions,child,encode,value);
            let w=choose |w:W| witnesses.contains(w) && encode(w)==value
                && children_in(w,least(bound,constructor_operator(bound,witnesses,positions,child,encode)),positions,child);
            assert(w==only);
        }
    }
    pub proof fn inhabited_example()
        ensures least(ISet::empty().insert(0nat),|_:ISet<nat>| ISet::empty().insert(0nat))==ISet::empty().insert(0nat),
    {
        let bound=ISet::empty().insert(0nat);
        let f:Operator<nat>=|_:ISet<nat>|bound;
        assert(monotone(bound,f));assert(bounded(bound,f));
        least_fixed(bound,f);
    }
}
fn main(){}
