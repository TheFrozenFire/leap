//! Lean.Elab.Tactic.Simpa
use super::{Elab, Postpone, info_tree::{Elaborator, Info, Tree}, simp::SimpCtx, simp_stats::SimpStats, tactic::Goals};
use crate::{core::Core, meta::{ErrMsg, Ex, LeanThrow, Msg, R, Transparency}, syntax::Syntax};

impl<C: Core> Elab<C> {
    pub(super) fn tac_simpa(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let g = self.main_goal(goals)?;
        let tail = goals.split_off(1);
        let rest = stx.arg(3);
        let reducible = stx.kind() == self.k.tactic_simpa;
        let using = if reducible {
            let clause = rest.arg(4);
            (clause.nargs() != 0).then(|| (clause.arg(0), clause.arg(1)))
        } else {
            Some((rest.arg(4), rest.arg(5)))
        };
        let args = rest.arg(3).arg(0);
        let mut ctx = self.simp_ctx(rest.arg(2).nargs() != 0, &rest.arg(0), &args, g, false)?;
        ctx.disch = Self::discharger(&rest.arg(1));
        ctx.cfg.auto_unfold |= stx.arg(2).nargs() != 0;
        ctx.cfg.fail_if_unchanged = false;
        let _stats = self.simpa_goal(stx, &mut ctx, g, using.as_ref(), reducible, goals)?;
        goals.extend(tail);
        Ok(())
    }

    fn simpa_goal(&mut self, stx: &Syntax, ctx: &mut SimpCtx, g: u32, using: Option<&(Syntax, Syntax)>, reducible: bool, goals: &mut Goals) -> R<SimpStats> {
        // The nested tactic spans the keyword through `using`, and displays just the target simplification.
        let info = using.filter(|_| self.info.enabled).map(|(using_tk, _)| {
            let span = Syntax::node(self.k.null, vec![stx.arg(0), using_tk.clone()]);
            let before = crate::tactic_dump::selected(&span).then(|| crate::tactic_dump::goals(self, &[g]));
            (span, g, before)
        });
        let (target, stats) = self.simp_goal(ctx, g, true, &[], SimpStats::default())?;
        let Some((_, g)) = target else {
            goals.clear();
            return Ok(SimpStats::default());
        };
        goals[0] = g;
        if let Some((span, initial, dump_before)) = info {
            let info = Info::Tactic {
                elaborator: Elaborator::TacticKind(stx.kind()), stx: span,
                goals_before: vec![initial], goals_after: vec![g],
            };
            if let Some(before) = dump_before {
                let after = crate::tactic_dump::goals(self, &[g]);
                crate::tactic_dump::record(self, &info, before, after, None);
            }
            let children = std::mem::take(&mut self.info.trees);
            self.info.trees.push(Tree::Node(info, children));
        }
        let target = self.enter_goal(g);
        let Some((_, arg)) = using else {
            let this = self.m.n("this");
            let stats = if let Some(h) = self.m.ctx_find_name(self.m.lctx(), this) {
                let (result, stats) = self.simp_goal(ctx, g, false, &[h], stats)?;
                let Some((_, next)) = result else {
                    goals.clear();
                    return Ok(stats);
                };
                goals[0] = next;
                stats
            } else { stats };
            self.tac_assumption_pub(goals)?;
            return Ok(stats);
        };

        let mark = self.m.num_mvars() as u32;
        let term = self.with_synthesize_partial(|el| el.elab_term(arg, None, true, true))?;
        let term = self.m.instantiate_mvars(term);
        if self.m.get_mvars(term).contains(&g) {
            let goal = self.m.st().mvar(g);
            let text = format!("Occurs check failed: Expression\n  {}\ncontains the goal {}", self.show(term), self.show(goal));
            return Err(Ex::Error(ErrMsg::structured(text, Msg::Throw { lean: LeanThrow::SimpaOccurs, args: vec![term, goal] }, self.m.lctx())));
        }
        let copy = self.new_goal_of(g, target);
        let h = self.m.n("h");
        let ty = self.m.infer(term)?;
        let noted = self.assert_hyp(self.mvar_id(copy), h, ty, term)?;
        let (xs, noted) = self.intro_n(noted, 1, &[], false, true)?;
        let (result, stats) = self.simp_goal(ctx, noted, false, &xs, stats)?;
        if let Some((simplified, next)) = result {
            let hyp = simplified.first().copied().unwrap_or(xs[0]);
            let name = self.inaccessible(h);
            let next = self.rename_goal_local(next, hyp, name)?;
            let target = self.enter_goal(next);
            let proof = self.elab(&Syntax::ident(name), Some(target))?;
            self.synthesize(Postpone::No)?;
            let actual = self.m.infer(proof)?;
            let assign = std::mem::replace(&mut self.m.cfg_mut().assign_synthetic_opaque, true);
            let compatible = if reducible {
                self.m.with_transparency(Transparency::Reducible, |m| m.is_def_eq(target, actual))
            } else { self.m.is_def_eq(target, actual) };
            self.m.cfg_mut().assign_synthetic_opaque = assign;
            if !compatible? {
                let text = format!("Type mismatch: After simplification, term\n  {}\nhas type\n  {}\nbut is expected to have type\n  {}", self.show(term), self.show(actual), self.show(target));
                let msg = Msg::Throw { lean: LeanThrow::SimpaMismatch, args: vec![term, target, actual, proof] };
                return Err(Ex::Error(ErrMsg::structured(text, msg, self.m.lctx())));
            }
            let mut pending = self.m.get_mvars(term);
            pending.retain(|&id| id >= mark);
            self.log_unassigned_and_abort(&pending)?;
            if !self.m.checked_assign(next, proof)? {
                let goal = self.render_goals(&[next], "Leap.tacticGoalsMessage").map_err(crate::meta::Ex::error)?;
                let text = format!("Tactic `simpa` failed: attempting to close the goal using\n  {}\nthis is often due to an occurs-check failure\n\n{goal}", self.show(proof));
                let msg = Msg::Throw { lean: LeanThrow::SimpaClose, args: vec![proof, self.m.st().mvar(next)] };
                return Err(Ex::Error(ErrMsg::structured(text, msg, self.m.lctx())));
            }
        }
        self.m.assign(g, copy);
        goals.clear();
        Ok(stats)
    }
}
