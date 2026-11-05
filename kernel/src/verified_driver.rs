//! Shared worker-count and sticky error aggregation at the verdict boundary.
#[cfg(verus)]
use vstd::prelude::*;
verified_fn! {
    pub fn workers(configured:usize,jobs:usize) -> (result:usize)
    [ensures result==if configured<jobs {configured} else {jobs},
        configured>0 && jobs>0 ==> result>0 && result<=jobs,]
    {if configured<jobs {configured} else {jobs}}
}
verified_items! {
    pub struct Results<E> {result:Result<(),E>}
}
#[cfg(verus)]
verus! {
    impl<E> View for Results<E> {
        type V=Result<(),E>;
        closed spec fn view(&self) -> Result<(),E> {self.result}
    }
}
verified_impl! {
    [impl<E> Default for Results<E>] {
        fn default() -> (result:Self)
        [ensures result@==Ok(()),]
        {Self {result:Ok(())}}
    }
}
verified_impl! {
    [impl<E> Results<E>] {
        pub fn add(&mut self,next:Result<(),E>) -> (_done:())
        [ensures final(self)@.is_ok()==(old(self)@.is_ok() && next.is_ok()),
            final(self)@==if old(self)@.is_ok() {next} else {old(self)@},]
        {if self.result.is_ok() {self.result=next;}}
        pub fn finish(this:Self) -> (result:Result<(),E>)
        [ensures result==this@,]
        {this.result}
    }
}
verified_fn! {
    pub fn status(error:Option<&crate::error_ast::Error>) -> (result:i32)
    [ensures result==0 <==> error.is_none(),result==0 || result==1 || result==2,]
    {match error {None=>0,Some(error)=>error.exit_code()}}
}
