//! All-schedule job coverage under the standard atomic modification-order law.
//! The actual Rust worker loop's refinement is given as a separate hand argument.
use vstd::prelude::*;
include!("../../src/verified_macros.rs");
#[path="../../src/error_ast.rs"] mod error_ast;
#[path="../../src/verified_driver.rs"] mod verified_driver;
verus! {
    pub open spec fn indices(w:nat) -> Set<nat>
        decreases w,
    {if w==0 {Set::empty()} else {indices((w-1) as nat).insert((w-1) as nat)}}
    pub proof fn indices_properties(w:nat)
        ensures indices(w).len()==w,forall |i:nat| #[trigger] indices(w).contains(i) <==> i<w,
        decreases w,
    {if w>0 {indices_properties((w-1) as nat);}}
    pub proof fn subset_length(a:Set<nat>,b:Set<nat>)
        requires a.subset_of(b),ensures a.len()<=b.len(),decreases a.len(),
    {
        if a.len()>0 {
            assert(exists |x:nat| a.contains(x)) by {
                if !(exists |x:nat| a.contains(x)) {assert(a =~= Set::empty());}
            }
            let x=choose |x:nat| a.contains(x);
            assert(a.contains(x));assert(b.contains(x));
            assert(a.remove(x).subset_of(b.remove(x)));
            subset_length(a.remove(x),b.remove(x));
        }
    }
    pub proof fn equal_subset(a:Set<nat>,b:Set<nat>)
        requires a.subset_of(b),a.len()==b.len(),ensures a==b,
    {
        if a!=b {
            assert(exists |x:nat| b.contains(x) && !a.contains(x)) by {
                if !(exists |x:nat| b.contains(x) && !a.contains(x)) {assert(a =~= b);}
            }
            let x=choose |x:nat| b.contains(x) && !a.contains(x);
            assert(a.subset_of(b.remove(x)));
            subset_length(a,b.remove(x));
        }
    }
    pub struct State {
        pub next:nat,pub active:Map<nat,nat>,pub done:Set<nat>,pub stopped:Set<nat>,
    }
    pub open spec fn valid(s:State,n:nat,w:nat) -> bool {
        s.next<=n+s.stopped.len()
        && (forall |worker:nat| #[trigger] s.active.contains_key(worker) ==> worker<w
            && s.active[worker]<n && s.active[worker]<s.next && !s.stopped.contains(worker)
            && !s.done.contains(s.active[worker]))
        && (forall |a:nat,b:nat| s.active.contains_key(a) && s.active.contains_key(b)
            && #[trigger] s.active[a]==#[trigger] s.active[b] ==> a==b)
        && (forall |job:nat| #[trigger] s.done.contains(job) ==> job<n && job<s.next)
        && (forall |job:nat| job<n && job<s.next ==> #[trigger] s.done.contains(job)
            || exists |worker:nat| s.active.contains_key(worker) && s.active[worker]==job)
        && (forall |worker:nat| #[trigger] s.stopped.contains(worker) ==> worker<w)
        && (s.stopped.len()>0 ==> s.next>n)
    }
    pub open spec fn initial() -> State {
        State {next:0,active:Map::empty(),done:Set::empty(),stopped:Set::empty()}
    }
    pub proof fn initial_valid(n:nat,w:nat)
        ensures valid(initial(),n,w),
    {}
    pub open spec fn claim(s:State,n:nat,worker:nat) -> State {
        if s.next<n {State {next:s.next+1,active:s.active.insert(worker,s.next),..s}}
        else {State {next:s.next+1,stopped:s.stopped.insert(worker),..s}}
    }
    pub proof fn claim_valid(s:State,n:nat,w:nat,worker:nat)
        requires valid(s,n,w),worker<w,!s.active.contains_key(worker),!s.stopped.contains(worker),
        ensures valid(claim(s,n,worker),n,w),
    {
        let after=claim(s,n,worker);
        if s.next<n {
            assert forall |job:nat| job<n && job<after.next implies #[trigger] after.done.contains(job)
                || exists |v:nat| after.active.contains_key(v) && after.active[v]==job by {
                if job==s.next {assert(after.active.contains_key(worker) && after.active[worker]==job);}
                else if !s.done.contains(job) {
                    let owner=choose |v:nat| s.active.contains_key(v) && s.active[v]==job;
                    assert(owner!=worker);
                    assert(after.active[owner]==job);
                }
            }
            assert forall |a:nat,b:nat| after.active.contains_key(a) && after.active.contains_key(b)
                && #[trigger] after.active[a]==#[trigger] after.active[b] implies a==b by {
                if a!=worker && b!=worker {assert(s.active[a]==s.active[b]);}
                else if a!=b {
                    let other=if a==worker {b} else {a};
                    assert(s.active[other]<s.next);
                }
            }
        } else {
            assert(after.stopped.len()==s.stopped.len()+1);
        }
    }
    pub open spec fn complete(s:State,worker:nat) -> State {
        State {active:s.active.remove(worker),done:s.done.insert(s.active[worker]),..s}
    }
    pub proof fn complete_valid(s:State,n:nat,w:nat,worker:nat)
        requires valid(s,n,w),s.active.contains_key(worker),
        ensures valid(complete(s,worker),n,w),
    {
        let after=complete(s,worker);
        assert forall |job:nat| job<n && job<after.next implies #[trigger] after.done.contains(job)
            || exists |v:nat| after.active.contains_key(v) && after.active[v]==job by {
            if job!=s.active[worker] && !s.done.contains(job) {
                let owner=choose |v:nat| s.active.contains_key(v) && s.active[v]==job;
                assert(owner!=worker);
                assert(after.active[owner]==job);
            }
        }
    }
    pub proof fn stopped_bound(s:State,n:nat,w:nat)
        requires valid(s,n,w),
        ensures s.stopped.len()<=w,s.next<=n+w,
    {
        let workers=indices(w);
        indices_properties(w);
        assert(s.stopped.subset_of(workers));
        subset_length(s.stopped,workers);
    }
    pub proof fn accepts_all_jobs(s:State,n:nat,w:nat,good:spec_fn(nat)->bool)
        requires valid(s,n,w),w>0,s.stopped.len()==w,
            forall |job:nat| #[trigger] s.done.contains(job) ==> good(job),
        ensures forall |job:nat| job<n ==> #[trigger] good(job),
    {
        let workers=indices(w);
        indices_properties(w);
        assert(s.stopped.subset_of(workers));
        assert(s.stopped==workers) by {equal_subset(s.stopped,workers);}
        assert(s.next>n);
        assert forall |job:nat| job<n implies #[trigger] good(job) by {
            if !s.done.contains(job) {
                let owner=choose |v:nat| s.active.contains_key(v) && s.active[v]==job;
                assert(owner<w);
                assert(s.stopped.contains(owner));
                assert(false);
            }
        }
    }
    pub proof fn complete_good(s:State,n:nat,w:nat,worker:nat,good:spec_fn(nat)->bool)
        requires valid(s,n,w),s.active.contains_key(worker),good(s.active[worker]),
            forall |job:nat| #[trigger] s.done.contains(job) ==> good(job),
        ensures forall |job:nat| #[trigger] complete(s,worker).done.contains(job) ==> good(job),
    {}
}
fn main(){}
