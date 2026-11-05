//! Set-theoretic quotient algebra. Refinement of Rust package generation and
//! reduction to these operations is a separate obligation.
use vstd::prelude::*;
verus! {
    pub open spec fn invariant<V>(a:ISet<V>,r:spec_fn(V,V)->bool,p:spec_fn(V)->bool) -> bool {
        forall |x:V,y:V| #[trigger] a.contains(x) && #[trigger] a.contains(y) && r(x,y) ==> p(x)==p(y)
    }
    pub open spec fn closure<V>(a:ISet<V>,r:spec_fn(V,V)->bool,x:V,y:V) -> bool {
        a.contains(x) && a.contains(y) && forall |p:spec_fn(V)->bool| #[trigger] invariant(a,r,p) ==> p(x)==p(y)
    }
    pub open spec fn class<V>(a:ISet<V>,r:spec_fn(V,V)->bool,x:V) -> ISet<V> {
        ISet::new(|y:V|a.contains(y) && closure(a,r,x,y))
    }
    pub open spec fn respects<V,T>(a:ISet<V>,r:spec_fn(V,V)->bool,f:spec_fn(V)->T) -> bool {
        forall |x:V,y:V| #[trigger] a.contains(x) && #[trigger] a.contains(y) && r(x,y) ==> f(x)==f(y)
    }
    pub proof fn reflexive<V>(a:ISet<V>,r:spec_fn(V,V)->bool,x:V)
        requires a.contains(x),ensures closure(a,r,x,x),
    {}
    pub proof fn symmetric<V>(a:ISet<V>,r:spec_fn(V,V)->bool,x:V,y:V)
        requires closure(a,r,x,y),ensures closure(a,r,y,x),
    {}
    pub proof fn transitive<V>(a:ISet<V>,r:spec_fn(V,V)->bool,x:V,y:V,z:V)
        requires closure(a,r,x,y),closure(a,r,y,z),ensures closure(a,r,x,z),
    {}
    pub proof fn contains_relation<V>(a:ISet<V>,r:spec_fn(V,V)->bool,x:V,y:V)
        requires a.contains(x),a.contains(y),r(x,y),ensures closure(a,r,x,y),
    {}
    pub proof fn respects_closure<V,T>(a:ISet<V>,r:spec_fn(V,V)->bool,f:spec_fn(V)->T,x:V,y:V)
        requires respects(a,r,f),closure(a,r,x,y),ensures f(x)==f(y),
    {
        let p=|z:V|f(z)==f(x);
        assert(invariant(a,r,p));
        assert(p(x)==p(y));
    }
    pub proof fn classes_equal<V>(a:ISet<V>,r:spec_fn(V,V)->bool,x:V,y:V)
        requires a.contains(x),a.contains(y),
        ensures (class(a,r,x)==class(a,r,y))==closure(a,r,x,y),
    {
        reflexive(a,r,x);
        if class(a,r,x)==class(a,r,y) {
            assert(class(a,r,x).contains(x));
            symmetric(a,r,y,x);
        }
        if closure(a,r,x,y) {
            symmetric(a,r,x,y);
            assert forall |z:V| #[trigger] class(a,r,x).contains(z)==class(a,r,y).contains(z) by {
                if class(a,r,x).contains(z) {transitive(a,r,y,x,z);}
                if class(a,r,y).contains(z) {transitive(a,r,x,y,z);}
            }
            assert(class(a,r,x) =~= class(a,r,y));
        }
    }
    pub open spec fn equivalence<V>(a:ISet<V>,e:spec_fn(V,V)->bool) -> bool {
        (forall |x:V| #[trigger] a.contains(x) ==> e(x,x))
        && (forall |x:V,y:V| #[trigger] a.contains(x) && #[trigger] a.contains(y) && e(x,y) ==> e(y,x))
        && (forall |x:V,y:V,z:V| #[trigger] a.contains(x) && #[trigger] a.contains(y) && #[trigger] a.contains(z)
            && e(x,y) && e(y,z) ==> e(x,z))
    }
    pub proof fn least_equivalence<V>(a:ISet<V>,r:spec_fn(V,V)->bool,e:spec_fn(V,V)->bool,x:V,y:V)
        requires equivalence(a,e),closure(a,r,x,y),
            forall |p:V,q:V| #[trigger] a.contains(p) && #[trigger] a.contains(q) && r(p,q) ==> e(p,q),
        ensures e(x,y),
    {
        let p=|z:V|e(x,z);
        assert forall |u:V,v:V| #[trigger] a.contains(u) && #[trigger] a.contains(v) && r(u,v) implies p(u)==p(v) by {
            assert(e(u,v));assert(e(v,u));
            if p(u) {assert(e(x,v));}
            if p(v) {assert(e(x,u));}
        }
        assert(invariant(a,r,p));
        assert(p(x)==p(y));
    }
    pub open spec fn quotient<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V) -> ISet<V> {
        ISet::new(|q:V|exists |x:V| a.contains(x) && #[trigger] tag(class(a,r,x))==q)
    }
    pub open spec fn representation<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,
        decode:spec_fn(V)->ISet<V>,pick:spec_fn(ISet<V>)->V) -> bool
    {
        forall |x:V| #[trigger] a.contains(x) ==> decode(tag(class(a,r,x)))==class(a,r,x)
            && class(a,r,x).contains(pick(class(a,r,x)))
    }
    pub open spec fn lift<V,T>(decode:spec_fn(V)->ISet<V>,pick:spec_fn(ISet<V>)->V,f:spec_fn(V)->T,q:V) -> T {
        f(pick(decode(q)))
    }
    pub proof fn constructor_member<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,x:V)
        requires a.contains(x),ensures quotient(a,r,tag).contains(tag(class(a,r,x))),
    {}
    pub proof fn sound<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,x:V,y:V)
        requires a.contains(x),a.contains(y),r(x,y),
        ensures tag(class(a,r,x))==tag(class(a,r,y)),
    {contains_relation(a,r,x,y);classes_equal(a,r,x,y);}
    pub proof fn lift_member<V,T>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,
        decode:spec_fn(V)->ISet<V>,pick:spec_fn(ISet<V>)->V,f:spec_fn(V)->T,b:ISet<T>,q:V)
        requires representation(a,r,tag,decode,pick),quotient(a,r,tag).contains(q),
            forall |x:V| #[trigger] a.contains(x) ==> b.contains(f(x)),
        ensures b.contains(lift(decode,pick,f,q)),
    {
        let x=choose |x:V|a.contains(x) && tag(class(a,r,x))==q;
        assert(class(a,r,x).contains(pick(decode(q))));
        assert(a.contains(pick(decode(q))));
    }
    pub proof fn lift_computes<V,T>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,
        decode:spec_fn(V)->ISet<V>,pick:spec_fn(ISet<V>)->V,f:spec_fn(V)->T,x:V)
        requires representation(a,r,tag,decode,pick),respects(a,r,f),a.contains(x),
        ensures lift(decode,pick,f,tag(class(a,r,x)))==f(x),
    {
        let y=pick(class(a,r,x));
        assert(class(a,r,x).contains(y));
        respects_closure(a,r,f,x,y);
    }

    pub open spec fn tag_injective<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V) -> bool {
        forall |x:V,y:V| #[trigger] a.contains(x) && #[trigger] a.contains(y)
            && tag(class(a,r,x))==tag(class(a,r,y)) ==> class(a,r,x)==class(a,r,y)
    }
    pub open spec fn source_representative<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,q:V,fallback:V) -> V {
        if exists |x:V| a.contains(x) && tag(class(a,r,x))==q {
            choose |x:V| a.contains(x) && tag(class(a,r,x))==q
        } else {fallback}
    }
    pub open spec fn decoded<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,q:V,fallback:V) -> ISet<V> {
        if quotient(a,r,tag).contains(q) {class(a,r,source_representative(a,r,tag,q,fallback))} else {ISet::empty()}
    }
    pub open spec fn picked<V>(c:ISet<V>,fallback:V) -> V {
        if exists |x:V| c.contains(x) {choose |x:V|c.contains(x)} else {fallback}
    }
    pub open spec fn decoder<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,fallback:V) -> spec_fn(V)->ISet<V> {
        |q:V|decoded(a,r,tag,q,fallback)
    }
    pub open spec fn picker<V>(fallback:V) -> spec_fn(ISet<V>)->V { |c:ISet<V>|picked(c,fallback) }
    pub proof fn source_representative_member<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,q:V,fallback:V)
        requires quotient(a,r,tag).contains(q),
        ensures a.contains(source_representative(a,r,tag,q,fallback)),
            tag(class(a,r,source_representative(a,r,tag,q,fallback)))==q,
    {}
    pub proof fn representation_constructed<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,fallback:V)
        requires tag_injective(a,r,tag),
        ensures representation(a,r,tag,decoder(a,r,tag,fallback),picker(fallback)),
    {
        assert forall |x:V| #[trigger] a.contains(x) implies
            decoder(a,r,tag,fallback)(tag(class(a,r,x)))==class(a,r,x)
            && class(a,r,x).contains(picker(fallback)(class(a,r,x))) by {
            constructor_member(a,r,tag,x);
            let q=tag(class(a,r,x));
            source_representative_member(a,r,tag,q,fallback);
            let y=source_representative(a,r,tag,q,fallback);
            assert(class(a,r,x)==class(a,r,y));
            reflexive(a,r,x);
            assert(class(a,r,x).contains(x));
        }
    }
    pub proof fn quotient_excludes_proof<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,marker:V)
        requires forall |x:V| #[trigger] a.contains(x) ==> tag(class(a,r,x))!=marker,
        ensures !quotient(a,r,tag).contains(marker),
    {
        if quotient(a,r,tag).contains(marker) {
            let x=choose |x:V|a.contains(x) && tag(class(a,r,x))==marker;
            assert(tag(class(a,r,x))!=marker);
        }
    }
    pub proof fn induction<V>(a:ISet<V>,r:spec_fn(V,V)->bool,tag:spec_fn(ISet<V>)->V,marker:V,fibres:spec_fn(V)->ISet<V>)
        requires forall |q:V| #[trigger] quotient(a,r,tag).contains(q) ==> fibres(q)==ISet::empty() || fibres(q)==ISet::empty().insert(marker),
            forall |x:V| #[trigger] a.contains(x) ==> exists |v:V| #[trigger] fibres(tag(class(a,r,x))).contains(v),
        ensures forall |q:V| #[trigger] quotient(a,r,tag).contains(q) ==> fibres(q).contains(marker),
    {
        assert forall |q:V| #[trigger] quotient(a,r,tag).contains(q) implies fibres(q).contains(marker) by {
            let x=choose |x:V|a.contains(x) && tag(class(a,r,x))==q;
            assert(exists |v:V|#[trigger] fibres(q).contains(v));
        }
    }
    pub open spec fn prop_quotient<V>(a:ISet<V>,marker:V) -> ISet<V> {
        if exists |x:V|a.contains(x) {ISet::empty().insert(marker)} else {ISet::empty()}
    }
    pub proof fn prop_identity<V>(a:ISet<V>,marker:V)
        requires a==ISet::empty() || a==ISet::empty().insert(marker),
        ensures prop_quotient(a,marker)==a,
    {}
    pub proof fn prop_constructor_member<V>(a:ISet<V>,marker:V,x:V)
        requires a==ISet::empty() || a==ISet::empty().insert(marker),a.contains(x),
        ensures x==marker,prop_quotient(a,marker).contains(marker),
    {prop_identity(a,marker);}
    pub proof fn prop_lift<V,T>(a:ISet<V>,marker:V,f:spec_fn(V)->T,b:ISet<T>,q:V)
        requires a==ISet::empty() || a==ISet::empty().insert(marker),prop_quotient(a,marker).contains(q),
            forall |x:V| #[trigger] a.contains(x) ==> b.contains(f(x)),
        ensures b.contains(f(q)),q==marker,
    {prop_identity(a,marker);}
    pub proof fn prop_lift_computes<V,T>(a:ISet<V>,marker:V,f:spec_fn(V)->T,x:V)
        requires a==ISet::empty() || a==ISet::empty().insert(marker),a.contains(x),
        ensures f(marker)==f(x),
    {}
    pub proof fn prop_induction<V>(a:ISet<V>,marker:V,fibres:spec_fn(V)->ISet<V>,q:V)
        requires a==ISet::empty() || a==ISet::empty().insert(marker),prop_quotient(a,marker).contains(q),
            fibres(q)==ISet::empty() || fibres(q)==ISet::empty().insert(marker),
            forall |x:V| #[trigger] a.contains(x) ==> exists |v:V|#[trigger] fibres(marker).contains(v),
        ensures fibres(q).contains(marker),
    {prop_identity(a,marker);assert(q==marker);assert(a.contains(marker));}
    pub open spec fn sample_domain() -> ISet<nat> {ISet::empty().insert(0nat).insert(1nat)}
    pub open spec fn sample_relation() -> spec_fn(nat,nat)->bool { |x:nat,y:nat|x!=y }
    pub open spec fn sample_tag() -> spec_fn(ISet<nat>)->nat { |c:ISet<nat>|if c.contains(0) {2} else {3} }
    pub proof fn sample_class(x:nat)
        requires sample_domain().contains(x),
        ensures class(sample_domain(),sample_relation(),x)==sample_domain(),
    {
        let a=sample_domain();let r=sample_relation();
        assert forall |y:nat| #[trigger] a.contains(y) implies class(a,r,x).contains(y) by {
            if x==y {reflexive(a,r,x);} else {contains_relation(a,r,x,y);}
        }
        assert(class(a,r,x) =~= a);
    }
    pub proof fn nontrivial_example()
        ensures sample_tag()(class(sample_domain(),sample_relation(),0nat))==sample_tag()(class(sample_domain(),sample_relation(),1nat)),
    {
        let a=sample_domain();let r=sample_relation();let encode=sample_tag();
        assert forall |x:nat,y:nat| #[trigger] a.contains(x) && #[trigger] a.contains(y)
            && encode(class(a,r,x))==encode(class(a,r,y)) implies class(a,r,x)==class(a,r,y) by {
            sample_class(x);sample_class(y);
        }
        assert(tag_injective(a,r,encode));
        representation_constructed(a,r,encode,4nat);
        constructor_member(a,r,encode,0nat);
        constructor_member(a,r,encode,1nat);
        sound(a,r,encode,0nat,1nat);
        let f=|x:nat|5nat;
        assert(respects(a,r,f));
        lift_computes(a,r,encode,decoder(a,r,encode,4nat),picker(4nat),f,0nat);
        lift_computes(a,r,encode,decoder(a,r,encode,4nat),picker(4nat),f,1nat);
    }
}
fn main(){}
