//! Set-algebra lemmas for the stated product and erased-lambda reading.
//! Graph laws are explicit representation premises for a fixed small domain;
//! this does not postulate an injection of all graphs on a universe into itself.
use vstd::prelude::*;
verus! {
    pub open spec fn singleton<V>(marker:V) -> ISet<V> {ISet::empty().insert(marker)}
    pub open spec fn truth_value<V>(ty:ISet<V>,marker:V) -> bool {
        ty==ISet::empty() || ty==singleton(marker)
    }
    pub open spec fn separated<V>(ty:ISet<V>,marker:V) -> bool {
        ty==singleton(marker) || !ty.contains(marker)
    }
    pub open spec fn all_truth<V>(domain:ISet<V>,fibres:IMap<V,ISet<V>>,marker:V) -> bool {
        forall |x:V| #[trigger] domain.contains(x) ==> truth_value(fibres[x],marker)
    }
    pub open spec fn all_inhabited<V>(domain:ISet<V>,fibres:IMap<V,ISet<V>>) -> bool {
        forall |x:V| #[trigger] domain.contains(x) ==> exists |v:V| fibres[x].contains(v)
    }
    pub open spec fn graph_member<V>(map:IMap<V,V>,domain:ISet<V>,fibres:IMap<V,ISet<V>>) -> bool {
        map.dom()==domain && forall |x:V| #[trigger] domain.contains(x) ==> fibres[x].contains(map[x])
    }
    pub open spec fn product<V>(domain:ISet<V>,fibres:IMap<V,ISet<V>>,marker:V,
        encode:spec_fn(IMap<V,V>)->V) -> ISet<V>
    {
        if all_truth(domain,fibres,marker) {
            if all_inhabited(domain,fibres) {singleton(marker)} else {ISet::empty()}
        } else {
            ISet::new(|value:V| exists |map:IMap<V,V>| #[trigger] encode(map)==value && graph_member(map,domain,fibres))
        }
    }
    pub open spec fn lambda<V>(domain:ISet<V>,body:IMap<V,V>,marker:V,
        encode:spec_fn(IMap<V,V>)->V) -> V
    {
        if forall |x:V| #[trigger] domain.contains(x) ==> body[x]==marker {marker}
        else {encode(body.restrict(domain))}
    }
    pub open spec fn graphs_good<V>(domain:ISet<V>,marker:V,encode:spec_fn(IMap<V,V>)->V,
        apply:spec_fn(V,V)->V) -> bool
    {
        (forall |x:V| #[trigger] apply(marker,x)==marker)
        && forall |map:IMap<V,V>| #[trigger] map.dom()==domain ==>
            encode(map)!=marker && forall |x:V| #[trigger] domain.contains(x) ==> apply(encode(map),x)==map[x]
    }
    pub proof fn lambda_member<V>(domain:ISet<V>,body:IMap<V,V>,fibres:IMap<V,ISet<V>>,marker:V,
        encode:spec_fn(IMap<V,V>)->V)
        requires domain.subset_of(body.dom()),domain.subset_of(fibres.dom()),
            forall |x:V| #[trigger] domain.contains(x) ==> separated(fibres[x],marker) && fibres[x].contains(body[x]),
        ensures product(domain,fibres,marker,encode).contains(lambda(domain,body,marker,encode)),
    {
        if all_truth(domain,fibres,marker) {
            assert forall |x:V| #[trigger] domain.contains(x) implies body[x]==marker by {
                assert(fibres[x].contains(body[x]));
            }
            assert forall |x:V| #[trigger] domain.contains(x) implies exists |v:V| fibres[x].contains(v) by {
                assert(fibres[x].contains(body[x]));
            }
        } else {
            let x=choose |x:V| domain.contains(x) && !truth_value(fibres[x],marker);
            assert(!fibres[x].contains(marker));
            assert(body[x]!=marker);
            let map=body.restrict(domain);
            assert(map.dom()==domain);
            assert forall |x:V| #[trigger] domain.contains(x) implies fibres[x].contains(map[x]) by {
                assert(map[x]==body[x]);
            }
            assert(graph_member(map,domain,fibres));
            assert(product(domain,fibres,marker,encode).contains(encode(map)));
        }
    }
    pub proof fn application_member<V>(domain:ISet<V>,fibres:IMap<V,ISet<V>>,marker:V,
        encode:spec_fn(IMap<V,V>)->V,apply:spec_fn(V,V)->V,f:V,a:V)
        requires domain.subset_of(fibres.dom()),graphs_good(domain,marker,encode,apply),
            product(domain,fibres,marker,encode).contains(f),domain.contains(a),
        ensures fibres[a].contains(apply(f,a)),
    {
        if all_truth(domain,fibres,marker) {
            assert(f==marker);
            assert(exists |v:V| fibres[a].contains(v));
        } else {
            let map=choose |map:IMap<V,V>| encode(map)==f && graph_member(map,domain,fibres);
            assert(map.dom()==domain);
            assert(apply(encode(map),a)==map[a]);
        }
    }
    pub proof fn product_separated<V>(domain:ISet<V>,fibres:IMap<V,ISet<V>>,marker:V,
        encode:spec_fn(IMap<V,V>)->V,apply:spec_fn(V,V)->V)
        requires graphs_good(domain,marker,encode,apply),
        ensures separated(product(domain,fibres,marker,encode),marker),
    {
        if !all_truth(domain,fibres,marker) && product(domain,fibres,marker,encode).contains(marker) {
            let map=choose |map:IMap<V,V>| encode(map)==marker && graph_member(map,domain,fibres);
            assert(encode(map)!=marker);
        }
    }
    pub proof fn eta<V>(domain:ISet<V>,fibres:IMap<V,ISet<V>>,marker:V,
        encode:spec_fn(IMap<V,V>)->V,apply:spec_fn(V,V)->V,f:V)
        requires domain.subset_of(fibres.dom()),graphs_good(domain,marker,encode,apply),
            forall |x:V| #[trigger] domain.contains(x) ==> separated(fibres[x],marker),
            product(domain,fibres,marker,encode).contains(f),
        ensures lambda(domain,IMap::new(|x:V|domain.contains(x),|x:V|apply(f,x)),marker,encode)==f,
    {
        let body=IMap::new(|x:V|domain.contains(x),|x:V|apply(f,x));
        if all_truth(domain,fibres,marker) {
            assert(f==marker);
            assert forall |x:V| #[trigger] domain.contains(x) implies body[x]==marker by {}
        } else {
            let map=choose |map:IMap<V,V>| encode(map)==f && graph_member(map,domain,fibres);
            assert forall |x:V| #[trigger] domain.contains(x) implies body[x]==map[x] by {
                assert(apply(encode(map),x)==map[x]);
            }
            assert(body =~= map);
            let x=choose |x:V| domain.contains(x) && !truth_value(fibres[x],marker);
            assert(!fibres[x].contains(marker));
            assert(map[x]!=marker);
            assert(body.restrict(domain) =~= map);
        }
    }

    pub proof fn beta<V>(domain:ISet<V>,body:IMap<V,V>,marker:V,encode:spec_fn(IMap<V,V>)->V,
        apply:spec_fn(V,V)->V,a:V)
        requires domain.subset_of(body.dom()),domain.contains(a),graphs_good(domain,marker,encode,apply),
        ensures apply(lambda(domain,body,marker,encode),a)==body[a],
    {
        if !(forall |x:V| #[trigger] domain.contains(x) ==> body[x]==marker) {
            let map=body.restrict(domain);
            assert(map.dom()==domain);
            assert(apply(encode(map),a)==map[a]);
        }
    }
    pub proof fn inhabited_fibres<V>(domain:ISet<V>,fibres:IMap<V,ISet<V>>,marker:V,
        encode:spec_fn(IMap<V,V>)->V,f:V)
        requires domain.subset_of(fibres.dom()),product(domain,fibres,marker,encode).contains(f),
        ensures all_inhabited(domain,fibres),
    {
        if !all_truth(domain,fibres,marker) {
            let map=choose |map:IMap<V,V>| encode(map)==f && graph_member(map,domain,fibres);
            assert forall |x:V| #[trigger] domain.contains(x) implies exists |v:V| fibres[x].contains(v) by {
                assert(fibres[x].contains(map[x]));
            }
        }
    }
    pub proof fn empty_domain<V>(fibres:IMap<V,ISet<V>>,body:IMap<V,V>,marker:V,
        encode:spec_fn(IMap<V,V>)->V)
        ensures product(ISet::empty(),fibres,marker,encode)==singleton(marker),
            lambda(ISet::empty(),body,marker,encode)==marker,
    {}
    pub proof fn product_congruence<V>(domain:ISet<V>,a:IMap<V,ISet<V>>,b:IMap<V,ISet<V>>,marker:V,
        encode:spec_fn(IMap<V,V>)->V)
        requires domain.subset_of(a.dom()),domain.subset_of(b.dom()),
            forall |x:V| #[trigger] domain.contains(x) ==> a[x]==b[x],
        ensures product(domain,a,marker,encode)==product(domain,b,marker,encode),
    {
        assert(all_truth(domain,a,marker)==all_truth(domain,b,marker));
        assert(all_inhabited(domain,a)==all_inhabited(domain,b));
        assert forall |map:IMap<V,V>| #[trigger] graph_member(map,domain,a)==graph_member(map,domain,b) by {}
        assert forall |v:V| #[trigger] product(domain,a,marker,encode).contains(v)
            ==product(domain,b,marker,encode).contains(v) by {
            if !all_truth(domain,a,marker) {
                if product(domain,a,marker,encode).contains(v) {
                    let map=choose |map:IMap<V,V>| encode(map)==v && graph_member(map,domain,a);
                    assert(graph_member(map,domain,b));
                } else if product(domain,b,marker,encode).contains(v) {
                    let map=choose |map:IMap<V,V>| encode(map)==v && graph_member(map,domain,b);
                    assert(graph_member(map,domain,a));
                }
            }
        }
        assert(product(domain,a,marker,encode) =~= product(domain,b,marker,encode));
    }
    pub open spec fn example_encode(map:IMap<nat,nat>) -> nat {
        if map.contains_key(0) {map[0]+1} else {1}
    }
    pub open spec fn example_apply(f:nat,a:nat) -> nat {if f==0 {0} else {(f-1) as nat}}
    pub open spec fn example_encoding() -> spec_fn(IMap<nat,nat>)->nat { |map:IMap<nat,nat>|example_encode(map) }
    pub open spec fn example_application() -> spec_fn(nat,nat)->nat { |f:nat,a:nat|example_apply(f,a) }
    pub proof fn inhabited_graph_example()
        ensures graphs_good(singleton(0nat),0nat,example_encoding(),example_application()),
            product(singleton(0nat),IMap::empty().insert(0nat,singleton(1nat)),0nat,example_encoding()).contains(2nat),
    {
        let domain=singleton(0nat);
        let fibres=IMap::empty().insert(0nat,singleton(1nat));
        let body=IMap::empty().insert(0nat,1nat);
        assert forall |map:IMap<nat,nat>| #[trigger] map.dom()==domain implies
            example_encode(map)!=0 && forall |x:nat| #[trigger] domain.contains(x) ==> example_apply(example_encode(map),x)==map[x] by {
            assert(map.contains_key(0nat));
        }
        assert(graphs_good(domain,0nat,example_encoding(),example_application()));
        lambda_member(domain,body,fibres,0nat,example_encoding());
        assert(body.restrict(domain) =~= body);
        assert(lambda(domain,body,0nat,example_encoding())==2nat);
        application_member(domain,fibres,0nat,example_encoding(),example_application(),2nat,0nat);
        beta(domain,body,0nat,example_encoding(),example_application(),0nat);
        eta(domain,fibres,0nat,example_encoding(),example_application(),2nat);
    }
}
fn main(){}
