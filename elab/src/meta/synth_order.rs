//! Lean's `computeSynthOrder`: the order in which instance resolution synthesizes an instance's instance arguments.

use super::{Meta, MKind, R, Transparency};
use crate::core::Core;
use crate::expr::{E, Expr, BI};
use crate::name::Name;

/// An instance's synthesis order, and where `computeSynthOrder` found no argument ready.
pub struct SynthOrder {
    /// The positions of the instance arguments, in the order they are synthesized.
    pub order: Vec<u32>,
    /// At the first point where every remaining instance argument's non-out-parameters had metavariables, those
    /// arguments' types (Lean's `synthInstance.checkSynthOrder` error); empty when there was none. The order then
    /// continues with the first remaining argument.
    pub stuck: Vec<Expr>,
}

impl Meta {
    /// `computeSynthOrder` of the constant `decl`, at reducible transparency, with its binders as fresh metavariables
    /// and free variables that are dropped afterwards.
    pub fn compute_synth_order(&mut self, decl: Name) -> R<SynthOrder> {
        let ty = self.find(decl).map(|c| c.ty).ok_or_else(|| super::Ex::Error("unknown instance".into()))?;
        let proj = self.info.projections.get(&decl).map(|p| p.nparams as usize);
        let saved = self.save();
        let lctx = self.lctx;
        let transparency = std::mem::replace(&mut self.transparency, Transparency::Reducible);
        self.enter_depth();
        let r = self.synth_order_core(ty, proj);
        self.exit_depth();
        self.transparency = transparency;
        self.lctx = lctx;
        self.restore(saved);
        r
    }

    fn synth_order_core(&mut self, ty: Expr, proj: Option<usize>) -> R<SynthOrder> {
        // `forallMetaTelescopeReducing`.
        let (mut mvars, mut bis, mut t) = (Vec::new(), Vec::new(), ty);
        loop {
            if !matches!(self.st.get(t), E::Pi(..)) {
                t = self.whnf(t);
            }
            let E::Pi(_, bi, d, b) = self.st.get(t) else { break };
            let x = self.new_mvar(d, MKind::Natural);
            mvars.push(x);
            bis.push(bi);
            t = self.st.instantiate1(b, x);
        }
        let t = self.whnf(t);
        let (vars, _) = self.forall_telescope_reducing(ty);
        let ids: Vec<u32> = mvars.iter().map(|&x| match self.st.get(x) {
            E::MVar(m) => m,
            _ => unreachable!("a fresh metavariable"),
        }).collect();
        // The non-out-parameters of the result are known during resolution.
        let outs = self.semi_out_params(t)?;
        let targs = self.st.app_args(t).1;
        for (i, &a) in targs.iter().enumerate() {
            if !outs.contains(&i) {
                self.assign_mvars_in(a, &ids, &vars)?;
            }
        }
        let mut order = Vec::new();
        let mut stuck = Vec::new();
        let mut to_synth: Vec<usize> = (0..mvars.len()).filter(|&i| bis[i] == BI::Inst).collect();
        while !to_synth.is_empty() {
            let mut next = None;
            for &i in &to_synth {
                let at = self.infer(mvars[i])?;
                let at = self.instantiate_mvars(at);
                // A structure projection's instance argument is the structure itself.
                if proj == Some(i) {
                    self.assign_mvars_in(at, &ids, &vars)?;
                    next = Some(i);
                    break;
                }
                let lctx = self.lctx;
                let (_, b) = self.forall_telescope_reducing(at);
                let b = self.whnf(b);
                let outs = self.semi_out_params(b)?;
                let bargs = self.st.app_args(b).1;
                let ready = bargs.iter().enumerate().all(|(j, &a)| outs.contains(&j) || !self.st.ex.has_mvar(a));
                self.lctx = lctx;
                if ready {
                    next = Some(i);
                    break;
                }
            }
            let next = match next {
                Some(i) => i,
                None => {
                    if stuck.is_empty() {
                        for &i in &to_synth {
                            let at = self.infer(mvars[i])?;
                            stuck.push(self.instantiate_mvars(at));
                        }
                    }
                    to_synth[0]
                }
            };
            order.push(next as u32);
            to_synth.retain(|&i| i != next);
            let nt = self.infer(mvars[next])?;
            self.assign_mvars_in(nt, &ids, &vars)?;
            self.assign_mvars_in(mvars[next], &ids, &vars)?;
        }
        Ok(SynthOrder { order, stuck })
    }

    /// `getSemiOutParamPositionsOf`: the out- and semi-out-parameter positions of the class application `t`.
    fn semi_out_params(&mut self, t: Expr) -> R<Vec<usize>> {
        let f = self.st.app_fn(t);
        let E::Const(c, _) = self.st.get(f) else { return Ok(Vec::new()) };
        let mut pos: Vec<usize> = self.info.classes.get(&c).map(|ci| ci.out_params.iter().map(|&i| i as usize).collect()).unwrap_or_default();
        let fty = self.infer(f)?;
        let lctx = self.lctx;
        let (args, _) = self.forall_telescope_reducing(fty);
        let semi = self.k.semi_out_param;
        for (i, &a) in args.iter().enumerate() {
            let at = self.infer(a)?;
            if self.st.head_const(at) == Some(semi) {
                pos.push(i);
            }
        }
        self.lctx = lctx;
        Ok(pos)
    }

    /// `assignMVarsIn`: each of the telescope's metavariables in `e` (and in their types) assigned its free variable.
    fn assign_mvars_in(&mut self, e: Expr, ids: &[u32], vars: &[Expr]) -> R<()> {
        for m in self.collect_mvars(e) {
            if let Some(i) = ids.iter().position(|&x| x == m) {
                self.assign(m, vars[i]);
            }
            let t = self.mdecl(m).ty;
            self.assign_mvars_in(t, ids, vars)?;
        }
        Ok(())
    }
}
