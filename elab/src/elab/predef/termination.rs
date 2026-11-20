//! Lean's `TerminationMeasure`: a `termination_by` clause elaborated to a function of the recursive function's
//! parameters.
use super::super::{Elab, Postpone};
use super::TerminationBy;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{R, err};
use crate::name::Name;

/// An elaborated `termination_by` clause (Lean's `TerminationMeasure`): `fn` takes the function's parameters, as
/// many as its value binds.
#[derive(Clone, Debug)]
pub struct TerminationMeasure {
    pub structural: bool,
    pub fn_: Expr,
}

impl<C: Core> Elab<C> {
    /// Lean's `TerminationMeasure.elab`: `ty` is the function's type, `arity` the number of parameters its value
    /// binds, `extra_params` how many of them come after the colon.
    pub(super) fn elab_termination_measure(&mut self, fn_name: Name, ty: Expr, arity: usize, extra_params: usize, hint: &TerminationBy) -> R<TerminationMeasure> {
        if hint.vars.len() > extra_params {
            return err(format!(
                "{} bound in `termination_by`, but the body of {} only binds {}",
                hint.vars.len(),
                self.m.st_ref().names.display(fn_name),
                extra_params
            ));
        }
        let saved = self.m.lctx();
        // Without `errToSorry`.
        let outer = std::mem::replace(&mut self.err_to_sorry, false);
        let r = (|| {
            let (ys, t) = self.forall_bounded_clean(ty, arity - extra_params);
            // `elabFunBinders` against the expected type: each variable binds the next parameter.
            let mut xs = Vec::new();
            let mut t = t;
            for v in &hint.vars {
                let w = if matches!(self.m.st_ref().get(t), E::Pi(..)) { t } else { self.m.whnf(t) };
                let E::Pi(_, bi, d, b) = self.m.st_ref().get(w) else { return err("termination_by: too many variables") };
                let name = v.ident_name().unwrap_or_else(|| self.macro_scoped("x"));
                let d = self.cleanup_annotations(d);
                let x = self.m.push_local(name, d, None, bi, false);
                t = self.m.st().instantiate1(b, x);
                xs.push(x);
            }
            let body = self.elab_ensuring(&hint.body, None)?;
            self.synthesize(Postpone::No)?;
            let body = self.m.instantiate_mvars(body);
            let mut all = ys.clone();
            all.extend(xs.iter().copied());
            if hint.structural && !all.contains(&body) {
                return err("The termination measure of a structurally recursive function must be one of the parameters");
            }
            let (zs, _) = self.forall_bounded(t, extra_params - hint.vars.len());
            all.extend(zs);
            let f = self.m.mk_lambda(&all, body)?;
            Ok(self.m.instantiate_mvars(f))
        })();
        self.err_to_sorry = outer;
        self.m.set_lctx(saved);
        let f = r?;
        if self.m.st_ref().ex.has_any_mvar(f) {
            return err("termination_by: the measure has unassigned metavariables");
        }
        if !self.m.is_type_correct(f) {
            return err("termination_by: the measure is not type correct");
        }
        Ok(TerminationMeasure { structural: hint.structural, fn_: f })
    }

    /// Lean's `TerminationMeasure.structuralArg`: the position of the parameter a structural measure picks.
    pub(super) fn structural_arg(&mut self, m: &TerminationMeasure) -> R<usize> {
        let saved = self.m.lctx();
        let (ys, e) = self.lambda_telescope(m.fn_);
        self.m.set_lctx(saved);
        ys.iter().position(|&y| y == e).ok_or_else(|| crate::meta::Ex::Error("structural measure: body not one of the parameters".into()))
    }

    /// Lean's `elabTerminationByHints`: each function's measure, if it has a `termination_by`.
    pub(super) fn elab_termination_by_hints(&mut self, preds: &[super::PreDef]) -> R<Vec<Option<TerminationMeasure>>> {
        let mut out = Vec::new();
        for p in preds {
            let saved = self.m.lctx();
            let (xs, _) = self.lambda_telescope(p.value);
            self.m.set_lctx(saved);
            out.push(match &p.termination.by {
                Some(h) => Some(self.elab_termination_measure(p.name, p.ty, xs.len(), p.termination.extra_params, h)?),
                None => None,
            });
        }
        Ok(out)
    }
}
