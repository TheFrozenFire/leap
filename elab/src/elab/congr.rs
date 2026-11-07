//! `congr` (Lean's `Meta/Tactic/Congr.lean`): congruence applied to a depth, the new goals closed
//! by reflexivity or an assumption where they can be.
use super::Elab;
use super::tactic::Goals;
use crate::core::Core;
use crate::meta::{MKind, R, Transparency as T, err};
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// `congr n?` (`MVarId.congrN`, unbounded depth without `n`).
    pub(super) fn tac_congr(&mut self, stx: &Syntax, goals: &mut Goals) -> R<()> {
        let depth = if stx.arg(1).nargs() > 0 {
            stx.arg(1).arg(0).arg(0).atom_val().and_then(|n| n.parse().ok()).ok_or_else(|| crate::meta::Ex::Error("congr: depth expected".into()))?
        } else {
            1_000_000
        };
        let g = self.main_goal_pub(goals)?;
        let mut out = Vec::new();
        self.congr_go(depth, g, &mut out)?;
        goals.splice(0..1, out);
        Ok(())
    }

    /// `congrN.go`: `congrPre` at reducible transparency, then a congruence step on what is left.
    fn congr_go(&mut self, n: u32, g: u32, out: &mut Goals) -> R<()> {
        let old = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let pre = self.congr_pre(g);
        self.m.set_transparency(old);
        let Some(g) = pre? else { return Ok(()) };
        if n == 0 {
            return self.congr_post(g, out);
        }
        let s = self.save_elab();
        match self.congr_core(g) {
            Ok(gs) => {
                for g in gs {
                    self.congr_go(n - 1, g, out)?;
                }
                Ok(())
            }
            Err(_) => {
                self.restore_elab(&s);
                self.congr_post(g, out)
            }
        }
    }

    /// `congrN.post`: `congrPre` again at the ambient transparency unless that is reducible.
    fn congr_post(&mut self, g: u32, out: &mut Goals) -> R<()> {
        if self.m.transparency() != T::Reducible {
            if let Some(g) = self.congr_pre(g)? {
                out.push(g);
            }
        } else {
            out.push(g);
        }
        Ok(())
    }

    /// `congrPre`: `HEq` between terms of one type made an equation (`heqOfEq`), then the goal
    /// closed by `Eq.refl`, `HEq.refl` or an assumption, else returned.
    fn congr_pre(&mut self, g: u32) -> R<Option<u32>> {
        let g = self.heq_of_eq(g)?;
        let t = self.goal_type(g);
        let t = self.m.whnf_r(t);
        let (f, args) = self.m.st_ref().app_args(t);
        let head = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c));
        let s = self.m.save();
        match (head.as_deref(), args.len()) {
            (Some("Eq"), 3) if self.m.is_def_eq(args[1], args[2])? => {
                let r = self.mk_eq_refl(args[1])?;
                self.m.assign(g, r);
                return Ok(None);
            }
            (Some("HEq"), 4) if self.m.is_def_eq(args[0], args[2])? && self.m.is_def_eq(args[1], args[3])? => {
                let u = self.m.get_level(args[0])?;
                let r = self.mk_const_app("HEq.refl", &[u], &[args[0], args[1]]);
                self.m.assign(g, r);
                return Ok(None);
            }
            _ => self.m.restore(s),
        }
        let mut gs = vec![g];
        if self.backtracking(&mut gs, |me, gs| me.tac_assumption_pub(gs)).is_ok() {
            return Ok(None);
        }
        Ok(Some(g))
    }

    /// Lean's `MVarId.heqOfEq`: a goal `a ≍ b` with `a` and `b` of one type becomes `a = b`.
    fn heq_of_eq(&mut self, g: u32) -> R<u32> {
        let t = self.goal_type(g);
        let t = self.m.whnf_r(t);
        let (f, args) = self.m.st_ref().app_args(t);
        if self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c)).as_deref() != Some("HEq") || args.len() != 4 {
            return Ok(g);
        }
        let s = self.m.save();
        if !self.m.is_def_eq(args[0], args[2])? {
            self.m.restore(s);
            return Ok(g);
        }
        let eq = self.mk_eq(args[1], args[3])?;
        let ng = self.m.new_mvar(eq, MKind::SyntheticOpaque);
        let u = self.m.get_level(args[0])?;
        let v = self.mk_const_app("heq_of_eq", &[u], &[args[0], args[1], args[3], ng]);
        self.m.assign(g, v);
        Ok(self.mvar_id(ng))
    }

    /// `congrCore`: the congruence theorem of the left side's function, else `implies_congr`.
    fn congr_core(&mut self, g: u32) -> R<Goals> {
        let s = self.save_elab();
        if let Ok(Some(gs)) = self.congr_simp_goals(g) {
            return Ok(gs);
        }
        self.restore_elab(&s);
        let ic = self.m.n("implies_congr");
        let c = self.const_fresh(ic);
        match self.apply_core(g, c) {
            Ok(gs) if gs.len() >= 2 => Ok(gs[..2].to_vec()),
            _ => {
                self.restore_elab(&s);
                err("congr: failed to apply congruence")
            }
        }
    }
}
