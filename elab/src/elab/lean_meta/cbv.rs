//! `cbv`'s simprocs of Lean code, which the native cbv calls as Lean's `cbvSimprocDispatch` does.
use super::{Elab, handles, syntax};
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::R;
use crate::name::Name;
use lean_rt::obj::Obj;
use lean_rt::typed::{Erased, Fun};
use lean_rt::view::Nat;
use lean_rt::views::{Expr as LeanExpr, FrameSpec, Name as LeanName};

impl<C: Core> Elab<C> {
    /// The cbv simproc `name` (Lean code) on `e`, in a `SimpM` of `cbvCore` with `max_steps`
    /// (`Leap.runCbvSimproc`): the new term and its proof (`None` for `.rfl`), whether the result is done and whether
    /// it is context dependent.
    pub(in crate::elab) fn lean_cbv_simproc(&mut self, name: Name, e: Expr, max_steps: u64) -> R<(Option<(Expr, Expr)>, bool, bool)> {
        let reference = self.get_ref().clone();
        self.run_lean_frame(&reference, &[e], |rt, spec| {
            let id = super::fun(rt, "Leap.runCbvSimproc");
            let f: Fun<(Obj<FrameSpec>, Obj<LeanName>, Obj<LeanExpr>, Obj<Nat>, Erased), Obj> = rt.typed_fn(id);
            let n = syntax::lean_name_owned(&mut rt.host, name);
            let e = handles::term(&mut rt.host, e);
            let steps = Obj::<Nat>::of_big(max_steps.into());
            rt.call_fn(f, (spec.to_owned(), n, e, steps, Erased))
        }, |rt, value| {
            let (step, rest) = (value.field(0), value.field(1));
            let done = rest.field(0).unbox() != 0;
            let cd = rest.field(1).unbox() != 0;
            let step = if step.is_scalar() {
                None
            } else {
                let p = step.field(0);
                let e = handles::to_expr(&mut rt.host, p.field(0))?;
                let h = handles::to_expr(&mut rt.host, p.field(1))?;
                Some((e, h))
            };
            Ok((step, done, cd))
        })
    }
}
