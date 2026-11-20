//! Source diagnostics for universe metavariables, retained in the term elaboration state.
use crate::{
    core::Core,
    expr::Expr,
    meta::{Ctx, ErrMsg, LeanThrow, LevelErrorSite, Msg, R},
    syntax::Syntax,
};
use super::{Elab, log::Severity};

#[derive(Clone)]
pub(super) struct LevelError {
    ctx: Ctx,
    expr: Expr,
    reference: Syntax,
    site: LevelErrorSite,
}

pub(super) type LevelErrors = im::Vector<LevelError>;

impl<C: Core> Elab<C> {
    pub(super) fn register_level_error(&mut self, expr: Expr, reference: &Syntax, site: LevelErrorSite) {
        // An expression metavariable may later be assigned a type containing a universe metavariable.
        if self.m.st_ref().ex.has_any_mvar(expr) {
            self.level_errors.push_back(LevelError { ctx: self.m.lctx(), expr, reference: reference.clone(), site });
        }
    }

    /// Term.logUnassignedLevelMVarsUsingErrorInfos. A prior error suppresses duplicate diagnostics
    /// but still counts as a match when the caller chooses its recovery action.
    pub(super) fn log_unassigned_levels(&mut self, pending: &[u32]) -> R<bool> {
        if pending.is_empty() { return Ok(false); }
        let suppress = self.has_errors()?;
        let mut matched = false;
        for entry in self.level_errors.clone().iter().rev() {
            let expr = self.m.instantiate_mvars(entry.expr);
            let mut ids = Vec::new();
            self.collect_level_mvars(expr, &mut ids, &mut Default::default());
            if ids.iter().any(|id| pending.contains(id)) {
                matched = true;
                if !suppress {
                    let outer = self.m.lctx();
                    self.m.set_lctx(entry.ctx);
                    let text = format!("{}\n  {}", entry.site.label(&self.m.st_ref().names), self.show(expr));
                    self.m.set_lctx(outer);
                    let msg = Msg::Throw { lean: LeanThrow::UnassignedLevels(entry.site), args: vec![expr] };
                    self.log_at(&entry.reference, Severity::Error, ErrMsg::structured(text, msg, entry.ctx))?;
                }
            }
        }
        Ok(matched)
    }
}
