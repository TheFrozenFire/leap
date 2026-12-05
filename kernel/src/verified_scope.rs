// Index operations shared by the executable and the unbounded scope proofs.
// A replacement index addresses the oldest-to-newest argument vector; a kept
// index addresses the context after removing that vector's binders.
verified_fn! {
    pub(crate) fn variable_bound(index: u32) -> (result: u64)
    [ ensures result as nat == index as nat + 1, ]
    { index as u64 + 1 }
}

verified_fn! {
    pub(crate) fn scope_join(a: u64, b: u64) -> (result: u64)
    [ ensures result as nat == scope_max(a as nat, b as nat), ]
    { if a >= b { a } else { b } }
}

verified_fn! {
    pub(crate) fn binder_bound(domain: u64, body: u64) -> (result: u64)
    [ ensures result as nat == scope_max(domain as nat, scope_pred(body as nat)), ]
    {
        let outer_body = if body == 0 { 0 } else { body - 1 };
        scope_join(domain, outer_body)
    }
}

verified_fn! {
    pub(crate) fn let_bound(domain: u64, value: u64, body: u64) -> (result: u64)
    [ ensures result as nat == scope_max(domain as nat,
        scope_max(value as nat, scope_pred(body as nat))), ]
    { scope_join(domain, binder_bound(value, body)) }
}

verified_fn! {
    pub(crate) fn substitution_index(index: u32, depth: u32, count: u32) -> (result: (bool, u32))
    [
        ensures plan_correct(index, depth, count, result),
    ]
    {
        if index < depth {
            (false, index)
        } else {
            let relative = index - depth;
            if relative < count {
                (true, count - 1 - relative)
            } else {
                (false, index - count)
            }
        }
    }
}

verified_fn! {
    pub(crate) fn shifted_index(index: u32, cutoff: u32, amount: u32) -> (result: Option<u32>)
    [
        ensures match result {
            Some(new_index) => new_index as int == if index < cutoff {
                index as int
            } else { index as int + amount as int },
            None => index >= cutoff && index as int + amount as int > u32::MAX as int,
        },
        result.is_some() <==> index < cutoff
            || index as int + amount as int <= u32::MAX as int,
    ]
    {
        if index < cutoff {
            Some(index)
        } else {
            index.checked_add(amount)
        }
    }
}
