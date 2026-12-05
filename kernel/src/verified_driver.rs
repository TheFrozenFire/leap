//! Shared worker-count and first-error aggregation at the verdict boundary.
#[cfg(verus)]
use vstd::prelude::*;
verified_fn! {
    pub(crate) fn workers(configured:usize,jobs:usize) -> (result:usize)
    [ensures result==if configured<jobs {configured} else {jobs},
        configured>0 && jobs>0 ==> result>0 && result<=jobs,]
    {if configured<jobs {configured} else {jobs}}
}
verified_items! {
    /// The first error of a batch in job order, from the errors the workers
    /// report, each keyed by the first job of the run it occurred in.
    pub(crate) struct Results<E> {result:Result<(),(usize,E)>}
}
#[cfg(verus)]
verus! {
    impl<E> View for Results<E> {
        type V=Result<(),(usize,E)>;
        closed spec fn view(&self) -> Result<(),(usize,E)> {self.result}
    }
    pub open spec fn earlier<E>(next:Result<(),(usize,E)>,current:Result<(),(usize,E)>) -> bool {
        match (current,next) {
            (Ok(()),_)=>true,
            (Err(_),Ok(()))=>false,
            (Err((k,_)),Err((j,_)))=>j<k,
        }
    }
}
verified_impl! {
    [impl<E> Default for Results<E>] {
        fn default() -> (result:Self)
        [ensures result@==Ok::<(),(usize,E)>(()),]
        {Self {result:Ok(())}}
    }
}
verified_impl! {
    [impl<E> Results<E>] {
        pub(crate) fn add(&mut self,next:Result<(),(usize,E)>) -> (_done:())
        [ensures final(self)@==if earlier(next,old(self)@) {next} else {old(self)@},]
        {
            let replace=match (&self.result,&next) {
                (Ok(()),_)=>true,
                (Err(_),Ok(()))=>false,
                (Err((k,_)),Err((j,_)))=>*j<*k,
            };
            if replace {self.result=next;}
        }
        pub(crate) fn finish(this:Self) -> (result:Result<(),E>)
        [ensures result==match this@ {Ok(())=>Ok(()),Err((_,e))=>Err(e)},]
        {match this.result {Ok(())=>Ok(()),Err((_,e))=>Err(e)}}
    }
}
verified_fn! {
    pub(crate) fn status<E>(error:Option<&crate::error_ast::Error<E>>) -> (result:i32)
    [ensures result==0 <==> error.is_none(),result==0 || result==1 || result==2,]
    {match error {None=>0,Some(error)=>error.exit_code()}}
}
