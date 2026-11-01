//! A proof marker equal to a data identity graph obstructs extensional transport.
//! This checks the algebraic core of the qualified marker example in REPORT.md.
//! It is not a proof that arbitrary graph representations collide with any marker.
use vstd::prelude::*;
verus! {
    pub open spec fn two<V>(value:V,a:V,b:V) -> bool {value==a || value==b}
    pub open spec fn laws<V>(a:V,b:V,marker:V,encode:spec_fn(V,V)->V,apply:spec_fn(V,V)->V) -> bool {
        marker==encode(a,b)
        && (forall |x:V| #[trigger] apply(marker,x)==marker)
        && (forall |x:V,y:V| two(x,a,b) && two(y,a,b) && #[trigger] encode(x,y)!=marker
            ==> apply(encode(x,y),a)==x && apply(encode(x,y),b)==y)
    }
    pub proof fn no_transport<V>(a:V,b:V,marker:V,encode:spec_fn(V,V)->V,apply:spec_fn(V,V)->V,
        predicate:spec_fn(V)->bool,x:V,y:V)
        requires laws(a,b,marker,encode,apply),predicate(a),!predicate(b),two(x,a,b),two(y,a,b),
        ensures !(predicate(apply(encode(x,y),a)) && !predicate(apply(encode(x,y),b))),
    {
        let f=encode(x,y);
        if f==marker {
            assert(apply(f,a)==marker && apply(f,b)==marker);
        } else {
            assert(apply(f,a)==x && apply(f,b)==y);
            if predicate(apply(f,a)) && !predicate(apply(f,b)) {
                assert(x==a && y==b);
                assert(f==marker);
            }
        }
    }
    pub open spec fn encode_example(x:nat,y:nat) -> nat {2+2*x+y}
    pub open spec fn apply_example(f:nat,x:nat) -> nat {
        if f==3 {3} else if x==0 {((f-2) as nat)/2} else {((f-2) as nat)%2}
    }
    pub open spec fn encoding() -> spec_fn(nat,nat)->nat {|x:nat,y:nat|encode_example(x,y)}
    pub open spec fn application() -> spec_fn(nat,nat)->nat {|f:nat,x:nat|apply_example(f,x)}
    pub proof fn inhabited_laws()
        ensures laws(0nat,1nat,3nat,encoding(),application()),
    {
        assert forall |x:nat,y:nat| two(x,0nat,1nat) && two(y,0nat,1nat) && #[trigger] encode_example(x,y)!=3
            implies apply_example(encode_example(x,y),0)==x && apply_example(encode_example(x,y),1)==y by {
            if x==0 {if y==0 {} else {assert(y==1);}}
            else {assert(x==1);if y==0 {} else {assert(y==1);}}
        }
    }
    pub proof fn concrete_obstruction(x:nat,y:nat)
        requires two(x,0nat,1nat),two(y,0nat,1nat),
        ensures !(apply_example(encode_example(x,y),0)==0 && apply_example(encode_example(x,y),1)!=0),
    {
        inhabited_laws();
        no_transport(0nat,1nat,3nat,encoding(),application(),|v:nat|v==0,x,y);
    }
}
fn main(){}
