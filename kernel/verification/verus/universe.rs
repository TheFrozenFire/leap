use vstd::prelude::*;
verus! {
    pub open spec fn sufficient(key: Option<u32>, offset: u32, rhs: (Option<u32>, u32)) -> bool {
        offset <= rhs.1 && (key.is_none() || key == rhs.0)
    }
    pub open spec fn entry_dominated(entry: (Option<u32>, u32), rhs: Seq<(Option<u32>, u32)>) -> bool {
        exists |j: int| 0 <= j < rhs.len() && #[trigger] sufficient(entry.0, entry.1, rhs[j])
    }
    pub open spec fn compatible_values(a: Option<u32>, b: Option<u32>, x: nat, y: nat) -> bool {
        (a.is_none() ==> x == 0) && (b.is_none() ==> y == 0) && (a == b ==> x == y)
    }
    pub open spec fn variable(key: Option<u32>, values: Map<u32, nat>) -> nat {
        match key {
            None => 0,
            Some(n) => if values.contains_key(n) { values[n] } else { 0 },
        }
    }
    pub open spec fn monomial(entry: (Option<u32>, u32), values: Map<u32, nat>) -> nat {
        variable(entry.0, values) + entry.1 as nat
    }
    pub open spec fn maximum(xs: Seq<(Option<u32>, u32)>, values: Map<u32, nat>) -> nat
        decreases xs.len(),
    {
        if xs.len() == 0 { 0 }
        else {
            let x = monomial(xs[0], values);
            let rest = maximum(xs.drop_first(), values);
            if x >= rest { x } else { rest }
        }
    }
    pub proof fn member_below_maximum(xs: Seq<(Option<u32>, u32)>, values: Map<u32, nat>, i: int)
        requires 0 <= i < xs.len(),
        ensures monomial(xs[i], values) <= maximum(xs, values),
        decreases xs.len(),
    {
        if i > 0 {
            member_below_maximum(xs.drop_first(), values, i - 1);
            assert(xs.drop_first()[i - 1] == xs[i]);
        }
    }
    pub proof fn dominated_below_maximum(entry: (Option<u32>, u32), rhs: Seq<(Option<u32>, u32)>, values: Map<u32, nat>)
        requires entry_dominated(entry, rhs),
        ensures monomial(entry, values) <= maximum(rhs, values),
    {
        let j = choose |j: int| 0 <= j < rhs.len() && sufficient(entry.0, entry.1, rhs[j]);
        member_below_maximum(rhs, values, j);
        assert(monomial(entry, values) <= monomial(rhs[j], values));
    }
    pub proof fn polynomial_comparison_sound(lhs: Seq<(Option<u32>, u32)>, rhs: Seq<(Option<u32>, u32)>, values: Map<u32, nat>)
        requires forall |i: int| 0 <= i < lhs.len() ==> #[trigger] entry_dominated(lhs[i], rhs),
        ensures maximum(lhs, values) <= maximum(rhs, values),
        decreases lhs.len(),
    {
        if lhs.len() > 0 {
            dominated_below_maximum(lhs[0], rhs, values);
            assert forall |i: int| 0 <= i < lhs.drop_first().len()
                implies #[trigger] entry_dominated(lhs.drop_first()[i], rhs) by {
                assert(lhs.drop_first()[i] == lhs[i+1]);
            }
            polynomial_comparison_sound(lhs.drop_first(), rhs, values);
        }
    }
    pub proof fn maximum_strict_bound(xs: Seq<(Option<u32>, u32)>, values: Map<u32, nat>, bound: nat)
        requires bound > 0,
            forall |i: int| 0 <= i < xs.len() ==> #[trigger] monomial(xs[i], values) < bound,
        ensures maximum(xs, values) < bound,
        decreases xs.len(),
    {
        if xs.len() > 0 {
            assert forall |i: int| 0 <= i < xs.drop_first().len()
                implies #[trigger] monomial(xs.drop_first()[i], values) < bound by {
                assert(xs.drop_first()[i] == xs[i + 1]);
            }
            maximum_strict_bound(xs.drop_first(), values, bound);
        }
    }
    // A missing dominator has a concrete mathematical counter-valuation.
    // No enumeration or finite bound on parameter values is assumed.
    pub proof fn missing_dominator(entry: (Option<u32>, u32), rhs: Seq<(Option<u32>, u32)>) -> (values: Map<u32, nat>)
        requires rhs.len() > 0, !entry_dominated(entry, rhs),
        ensures monomial(entry, values) > maximum(rhs, values),
    {
        let values = match entry.0 {
            None => Map::<u32, nat>::empty(),
            Some(n) => Map::<u32, nat>::empty().insert(n, 4294967296nat),
        };
        assert(!sufficient(entry.0, entry.1, rhs[0]));
        assert(monomial(entry, values) > 0);
        assert forall |j: int| 0 <= j < rhs.len()
            implies #[trigger] monomial(rhs[j], values) < monomial(entry, values) by {
            assert(!sufficient(entry.0, entry.1, rhs[j]));
            match entry.0 {
                None => {},
                Some(n) => {
                    if rhs[j].0 == Some(n) {
                        assert(rhs[j].1 < entry.1);
                    } else {
                        assert(variable(rhs[j].0, values) == 0);
                    }
                },
            }
        }
        maximum_strict_bound(rhs, values, monomial(entry, values));
        values
    }
    pub proof fn polynomial_comparison_complete(lhs: Seq<(Option<u32>, u32)>, rhs: Seq<(Option<u32>, u32)>) -> (values: Map<u32, nat>)
        requires rhs.len() > 0,
            !(forall |i: int| 0 <= i < lhs.len() ==> #[trigger] entry_dominated(lhs[i], rhs)),
        ensures maximum(lhs, values) > maximum(rhs, values),
    {
        let i = choose |i: int| 0 <= i < lhs.len() && !entry_dominated(lhs[i], rhs);
        let values = missing_dominator(lhs[i], rhs);
        member_below_maximum(lhs, values, i);
        values
    }
}
#[cfg(not(level_macros_provided))]
include!("../../src/verified_macros.rs");
include!("../../src/verified_level.rs");
fn main() {}
