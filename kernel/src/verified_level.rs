// Shared executable primitive with an unbounded semantic contract.
verified_fn! {
    pub(crate) fn monomial_le(a_key: Option<u32>, a: u32, b_key: Option<u32>, b: u32) -> (result: bool)
    [
        ensures
            result == (a <= b && (a_key.is_none() || a_key == b_key)),
            result ==> forall |x: nat, y: nat|
                #[trigger] compatible_values(a_key, b_key, x, y)
                ==> x + a as nat <= y + b as nat,
    ]
    {
        a <= b && (a_key.is_none() || a_key == b_key)
    }
}

verified_fn! {
    pub(crate) fn has_dominator(key: Option<u32>, offset: u32, rhs: &Vec<(Option<u32>, u32)>, start: usize) -> (result: bool)
    [
        requires start <= rhs.len(),
        ensures result == (exists |j: int| start <= j < rhs.len()
            && #[trigger] sufficient(key, offset, rhs@[j])),
        decreases rhs.len() - start,
    ]
    {
        if start == rhs.len() {
            false
        } else {
            let (other, value) = rhs[start];
            if monomial_le(key, offset, other, value) {
                proof! {
                    assert(sufficient(key, offset, rhs@[start as int]));
                }
                true
            } else {
                has_dominator(key, offset, rhs, start + 1)
            }
        }
    }
}

verified_fn! {
    pub(crate) fn polynomial_le(lhs: &Vec<(Option<u32>, u32)>, rhs: &Vec<(Option<u32>, u32)>, start: usize) -> (result: bool)
    [
        requires start <= lhs.len(),
        ensures result == (forall |i: int| start <= i < lhs.len()
            ==> #[trigger] entry_dominated(lhs@[i], rhs@)),
            result && start == 0 ==> forall |values: Map<u32, nat>|
            #[trigger] maximum(lhs@, values) <= maximum(rhs@, values),
            start == 0 && rhs.len() > 0 ==> result == (forall |values: Map<u32, nat>|
                #[trigger] maximum(lhs@, values) <= maximum(rhs@, values)),
        decreases lhs.len() - start,
    ]
    {
        let result = if start == lhs.len() {
            true
        } else {
            let (key, value) = lhs[start];
            let head = has_dominator(key, value, rhs, 0);
            proof! {
                assert(head == entry_dominated(lhs@[start as int], rhs@));
            }
            if !head {
                proof! {
                    assert(!entry_dominated(lhs@[start as int], rhs@));
                }
                false
            } else {
                let tail = polynomial_le(lhs, rhs, start + 1);
                proof! {
                    if !tail {
                        let i = choose |i: int| start + 1 <= i < lhs.len()
                            && !entry_dominated(lhs@[i], rhs@);
                        assert(start <= i < lhs.len());
                    }
                }
                tail
            }
        };
        proof! {
            if result && start == 0 {
                assert forall |values: Map<u32, nat>|
                    #[trigger] maximum(lhs@, values) <= maximum(rhs@, values) by {
                    polynomial_comparison_sound(lhs@, rhs@, values);
                }
            }
            if !result && start == 0 && rhs.len() > 0 {
                let values = polynomial_comparison_complete(lhs@, rhs@);
                assert(maximum(lhs@, values) > maximum(rhs@, values));
            }
        }
        result
    }
}
