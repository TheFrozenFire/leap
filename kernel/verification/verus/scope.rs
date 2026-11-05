use vstd::prelude::*;
verus! {
    pub open spec fn scope_max(a:nat,b:nat) -> nat { if a >= b { a } else { b } }
    pub open spec fn scope_pred(a:nat) -> nat { if a == 0 { 0 } else { (a-1) as nat } }
    pub open spec fn plan_correct(index: u32, depth: u32, count: u32, plan: (bool, u32)) -> bool {
        if index < depth {
            !plan.0 && plan.1 == index
        } else if (index as int) < depth as int + count as int {
            plan.0 && plan.1 as int == count as int - 1 - (index as int - depth as int)
        } else {
            !plan.0 && plan.1 as int == index as int - count as int
        }
    }
    pub proof fn lookup_concatenation<V>(a: Seq<V>, b: Seq<V>, i: int)
        requires 0 <= i < a.len() + b.len(),
        ensures if i < a.len() { (a+b)[i] == a[i] }
            else { (a+b)[i] == b[i-a.len()] },
    {}
    // Environments list the innermost variable first. Arguments to subst_many
    // list the oldest argument first, so their contribution is reversed.
    pub proof fn simultaneous_lookup<V>(index: u32, depth: u32, count: u32, plan: (bool,u32),
        inner: Seq<V>, values: Seq<V>, outer: Seq<V>)
        requires
            inner.len() == depth, values.len() == count,
            index < inner.len() + values.len() + outer.len(),
            plan_correct(index, depth, count, plan),
        ensures
            plan.0 ==> plan.1 < values.len()
                && (inner + values.reverse() + outer)[index as int] == values[plan.1 as int],
            !plan.0 ==> plan.1 < inner.len() + outer.len()
                && (inner + values.reverse() + outer)[index as int] == (inner + outer)[plan.1 as int],
    {
        let source = inner + values.reverse() + outer;
        if index < depth {
            lookup_concatenation(inner, values.reverse()+outer, index as int);
            lookup_concatenation(inner, outer, plan.1 as int);
            assert(source =~= inner + (values.reverse()+outer));
        } else if (index as int) < depth as int + count as int {
            lookup_concatenation(inner + values.reverse(), outer, index as int);
            lookup_concatenation(inner, values.reverse(), index as int);
            let j = index as int - depth as int;
            assert(values.reverse()[j] == values[values.len()-1-j]);
        } else {
            lookup_concatenation(inner + values.reverse(), outer, index as int);
            lookup_concatenation(inner, outer, plan.1 as int);
        }
    }
    pub proof fn lifting_lookup<V>(index: u32, cutoff: u32, amount: u32, new_index: u32,
        inner: Seq<V>, inserted: Seq<V>, outer: Seq<V>)
        requires
            inner.len() == cutoff, inserted.len() == amount,
            index < inner.len() + outer.len(),
            new_index as int == if index < cutoff { index as int }
                else { index as int + amount as int },
        ensures
            new_index < inner.len() + inserted.len() + outer.len(),
            (inner + inserted + outer)[new_index as int] == (inner+outer)[index as int],
    {
        if index < cutoff {
            assert((inner+inserted+outer) =~= inner+(inserted+outer));
            lookup_concatenation(inner, inserted+outer, new_index as int);
            lookup_concatenation(inner, outer, index as int);
        } else {
            lookup_concatenation(inner+inserted, outer, new_index as int);
            lookup_concatenation(inner, outer, index as int);
        }
    }
}
#[cfg(not(scope_macros_provided))]
include!("../../src/verified_macros.rs");
include!("../../src/verified_scope.rs");
fn main() {}
