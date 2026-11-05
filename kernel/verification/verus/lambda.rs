use vstd::prelude::*;
verus! {
    #[verifier::reject_recursive_types(V)]
    pub enum Meaning<V> {
        Proof,
        Graph(IMap<V,V>),
    }
    pub open spec fn admissible<V>(a: ISet<V>, marker: V) -> bool {
        a == ISet::empty().insert(marker) || !a.contains(marker)
    }
    pub open spec fn lambda<V>(domain: ISet<V>, values: IMap<V,V>, marker: V) -> Meaning<V> {
        if (forall |x: V| domain.contains(x) ==> values[x] == marker) {
            Meaning::Proof
        } else {
            Meaning::Graph(values.restrict(domain))
        }
    }
    pub proof fn common_type_separates_proof<V>(a: ISet<V>, marker: V, x: V, y: V)
        requires admissible(a, marker), a.contains(x), a.contains(y), x == marker,
        ensures y == marker,
    {}
    pub proof fn checked_lambda_congruence<V>(domain: ISet<V>, a: IMap<V,V>, b: IMap<V,V>, types: IMap<V,ISet<V>>, marker: V)
        requires
            domain.subset_of(a.dom()), domain.subset_of(b.dom()), domain.subset_of(types.dom()),
            forall |x: V| #[trigger] domain.contains(x) ==> admissible(types[x], marker),
            forall |x: V| #[trigger] domain.contains(x) ==> types[x].contains(a[x]) && types[x].contains(b[x]),
            forall |x: V| #[trigger] domain.contains(x) && a[x] != marker && b[x] != marker ==> a[x] == b[x],
        ensures lambda(domain, a, marker) == lambda(domain, b, marker),
    {
        assert forall |x: V| #[trigger] domain.contains(x) implies a[x] == b[x] by {
            if a[x] == marker {
                common_type_separates_proof(types[x], marker, a[x], b[x]);
            } else if b[x] == marker {
                common_type_separates_proof(types[x], marker, b[x], a[x]);
            }
        }
        assert(a.restrict(domain) =~= b.restrict(domain));
    }
}
fn main() {}
