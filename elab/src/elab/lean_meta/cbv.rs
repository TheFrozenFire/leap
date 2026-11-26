//! `cbv`'s simprocs of Lean code, which the native cbv calls as Lean's `cbvSimprocDispatch` does.
use super::{Elab, frame, handles, syntax};
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::R;
use crate::name::Name;
use lean_rt::obj::*;

impl<C: Core> Elab<C> {
    /// The cbv simproc `name` (Lean code) on `e`, in a `SimpM` of `cbvCore` with `max_steps`
    /// (`Leap.runCbvSimproc`): the new term and its proof (`None` for `.rfl`), whether the result is done and whether
    /// it is context dependent.
    pub(in crate::elab) fn lean_cbv_simproc(&mut self, name: Name, e: Expr, max_steps: u64) -> R<(Option<(Expr, Expr)>, bool, bool)> {
        let reference = self.get_ref().clone();
        self.run_lean_frame(&reference, &[e], |rt, spec| {
            let f = super::fun(rt, "Leap.runCbvSimproc");
            let n = syntax::lean_name(&mut rt.host, name);
            let e = frame::Owned(handles::expr(&mut rt.host, e).into_raw());
            let steps = frame::Owned(lean_rt::prims::num::mk_nat_u64(max_steps));
            rt.call_borrowing(f, &[spec as u64, n as u64, e.0 as u64, steps.0 as u64, bx(0) as u64])
        }, |rt, value| unsafe {
            let (step, rest) = (ctor_get(value, 0), ctor_get(value, 1));
            let done = unbx(ctor_get(rest, 0)) != 0;
            let cd = unbx(ctor_get(rest, 1)) != 0;
            let step = if is_scalar(step) {
                None
            } else {
                let p = ctor_get(step, 0);
                let e = handles::to_expr(&mut rt.host, Ref::from_raw(ctor_get(p, 0)))?;
                let h = handles::to_expr(&mut rt.host, Ref::from_raw(ctor_get(p, 1)))?;
                Some((e, h))
            };
            Ok((step, done, cd))
        })
    }
}
