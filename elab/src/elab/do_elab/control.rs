//! Lean's `Do.Control` and `elabDoTry`: a body that is not tail-resumptive (a `try` block and its handlers) runs in a
//! stack of monad transformers over the block's monad, one per effect it forwards to the enclosing block (early
//! return, the reassigned `mut` variables' state, `break`, `continue`), and the rest of the block unpacks its result.
use super::super::Elab;
use super::control_info::ControlInfo;
use super::{ContInfo, DoCont, DoCtx, DoK, MutVar, ReturnCont};
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::meta::{MKind, R, err};
use crate::syntax::Syntax;
use std::rc::Rc;

/// A layer of Lean's `ControlStack`, over the ones below it.
#[derive(Clone)]
enum Layer {
    /// `EarlyReturnT ρ`.
    EarlyReturn(Expr),
    /// `StateT σ` of these variables' values.
    State(Rc<Vec<MutVar>>),
    Break,
    Continue,
}

/// Lean's `EffectForwarder`: the stack, and where the handlers of the forwarded effects sit in it (the number of
/// layers below them).
struct Forwarder<C: Core> {
    orig: DoCont<C>,
    layers: Rc<Vec<Layer>>,
    return_base: Option<usize>,
    break_base: Option<usize>,
    continue_base: Option<usize>,
    lifted_ty: Expr,
}

impl<C: Core> Clone for Forwarder<C> {
    fn clone(&self) -> Self {
        Self { orig: self.orig.clone(), layers: self.layers.clone(), ..*self }
    }
}

/// A function application ending in a `do←` body, optionally under `fun` binders.
pub(super) struct ForwardArg {
    head: Syntax,
    args: Vec<Syntax>,
    lambda: Option<Syntax>,
    pub(super) body: Syntax,
}

impl<C: Core> Elab<C> {
    /// The state tuple's type of `muts` (Lean's `getσ`).
    fn state_type(&mut self, ctx: &DoCtx<C>, muts: &[MutVar]) -> R<Expr> {
        let mut ts = Vec::new();
        for v in muts {
            ts.push(self.mut_state_type(v)?);
        }
        self.mk_prod_n(&ts, ctx.mi.u)
    }

    /// `ControlStack.m` of the bottom `n` layers.
    fn stack_m(&mut self, ctx: &DoCtx<C>, layers: &[Layer]) -> R<Expr> {
        let Some((top, rest)) = layers.split_last() else { return Ok(ctx.mi.m) };
        let base = self.stack_m(ctx, rest)?;
        let (u, v) = (ctx.mi.u, ctx.mi.v);
        Ok(match top {
            Layer::EarlyReturn(rho) => self.mk_const_app("EarlyReturnT", &[u, v], &[*rho, base]),
            Layer::State(muts) => {
                let s = self.state_type(ctx, muts)?;
                self.mk_const_app("StateT", &[u, v], &[s, base])
            }
            Layer::Break => self.mk_const_app("BreakT", &[u, v], &[base]),
            Layer::Continue => self.mk_const_app("ContinueT", &[u, v], &[base]),
        })
    }

    /// The `stM` of the top layer alone.
    fn layer_st_m(&mut self, ctx: &DoCtx<C>, layer: &Layer, a: Expr) -> R<Expr> {
        let u = ctx.mi.u;
        Ok(match layer {
            Layer::EarlyReturn(_) => {
                let rt = ctx.ci.ret.ty;
                self.mk_const_app("Except", &[u, u], &[rt, a])
            }
            Layer::State(muts) => {
                let s = self.state_type(ctx, muts)?;
                self.mk_const_app("Prod", &[u, u], &[a, s])
            }
            Layer::Break | Layer::Continue => self.mk_const_app("Option", &[u], &[a]),
        })
    }

    /// `ControlStack.stM`.
    fn stack_st_m(&mut self, ctx: &DoCtx<C>, layers: &[Layer], a: Expr) -> R<Expr> {
        let Some((top, rest)) = layers.split_last() else { return Ok(a) };
        let a = self.layer_st_m(ctx, top, a)?;
        self.stack_st_m(ctx, rest, a)
    }

    /// `ControlStack.runInBase`.
    fn stack_run_in_base(&mut self, ctx: &DoCtx<C>, layers: &[Layer], e: Expr) -> R<Expr> {
        let Some((top, rest)) = layers.split_last() else { return Ok(e) };
        let e = match top {
            Layer::State(muts) => {
                let mut vs = Vec::new();
                for v in muts.iter() {
                    vs.push(self.mut_state_value(v)?);
                }
                let (tuple, _) = self.mk_prod_mk_n(&vs, ctx.mi.u)?;
                self.m.st().app(e, tuple)
            }
            Layer::EarlyReturn(_) => self.mk_app_m("ExceptT.run", &[e])?,
            Layer::Break | Layer::Continue => self.mk_app_m("OptionT.run", &[e])?,
        };
        self.stack_run_in_base(ctx, rest, e)
    }

    /// `ControlStack.restoreCont`: `dec` taking the stack's result apart.
    fn stack_restore_cont(&mut self, ctx: &DoCtx<C>, layers: &[Layer], dec: DoCont<C>) -> R<DoCont<C>> {
        let Some((top, rest)) = layers.split_last() else { return Ok(dec) };
        let ty = self.layer_st_m(ctx, top, dec.ty)?;
        let (u, v) = (ctx.mi.u, ctx.mi.v);
        let new = match top {
            Layer::State(muts) => {
                let name = self.fresh_user_name("p");
                let mut names = vec![dec.name];
                names.extend(muts.iter().map(|m| m.name));
                let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
                    let p = me.do_local(name)?;
                    me.bind_mut_vars_from_tuple(ctx, &names, p, |me| (dec.k)(me, ctx))
                });
                DoCont { name, ty, k, dup: false }
            }
            Layer::Break | Layer::Continue => {
                let name = self.fresh_user_name("e");
                let brk = matches!(top, Layer::Break);
                let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
                    let e = me.do_local(name)?;
                    let outer = if brk { ctx.ci.brk.clone() } else { ctx.ci.cont.clone() };
                    let Some(outer) = outer else { return err(if brk { "`break` must be nested inside a loop" } else { "`continue` must be nested inside a loop" }) };
                    let unit = me.mk_const_app("Unit", &[], &[]);
                    let rn = me.fresh_user_name("r");
                    let kexit = me.lambda1(rn, unit, |me| outer(me, ctx))?;
                    let ksucc = me.lambda1(dec.name, dec.ty, |me| (dec.k)(me, ctx))?;
                    let b = me.monad_app(ctx, ctx.block_ty);
                    let c = if brk { "Break.runK" } else { "Continue.runK" };
                    Ok(me.mk_const_app(c, &[u, v], &[dec.ty, b, e, kexit, ksucc]))
                });
                DoCont { name, ty, k, dup: false }
            }
            Layer::EarlyReturn(eps) => {
                let name = self.fresh_user_name("e");
                let eps = *eps;
                let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
                    let e = me.do_local(name)?;
                    let outer = ctx.ci.ret.clone();
                    let rn = me.fresh_user_name("r");
                    let kexit = me.lambda1(rn, outer.ty, |me| {
                        let r = me.do_local(rn)?;
                        (outer.k)(me, ctx, r)
                    })?;
                    let mut beta = None;
                    let ksucc = me.lambda1(dec.name, dec.ty, |me| {
                        let body = (dec.k)(me, ctx)?;
                        beta = Some(me.m.infer(body)?);
                        Ok(body)
                    })?;
                    Ok(me.mk_const_app("EarlyReturn.runK", &[u, v], &[eps, dec.ty, beta.unwrap(), e, kexit, ksucc]))
                });
                DoCont { name, ty, k, dup: false }
            }
        };
        self.stack_restore_cont(ctx, rest, new)
    }

    /// `fun x : t => k` with `x` in context while `k` runs.
    fn lambda1(&mut self, x: crate::name::Name, t: Expr, k: impl FnOnce(&mut Self) -> R<Expr>) -> R<Expr> {
        let saved = self.m.lctx();
        let r = (|| {
            let xv = self.m.push_local(x, t, None, BI::Default, false);
            let b = k(self)?;
            self.m.mk_lambda(&[xv], b)
        })();
        self.m.set_lctx(saved);
        r
    }

    /// The stack's monad as a `MonadInfo`'s `m`, and its `Monad` instance.
    fn stack_monad(&mut self, ctx: &DoCtx<C>, layers: &[Layer]) -> R<(Expr, Expr)> {
        let m = self.stack_m(ctx, layers)?;
        let cls = self.mk_const_app("Monad", &[ctx.mi.u, ctx.mi.v], &[m]);
        let inst = self.mk_inst_mvar(cls)?;
        Ok((m, inst))
    }

    /// `ControlStack.mkBreak` / `mkContinue`.
    fn stack_jump(&mut self, ctx: &DoCtx<C>, layers: &[Layer], brk: bool, has_continue: bool) -> R<Expr> {
        let (m, inst) = self.stack_monad(ctx, layers)?;
        let mut a = self.fresh_result_type(ctx);
        if brk && has_continue {
            a = self.mk_const_app("Option", &[ctx.mi.u], &[a]);
        }
        let mg = self.monad_app(ctx, ctx.block_ty);
        let c = if brk { "BreakT.break" } else { "ContinueT.continue" };
        let j = self.mk_const_app(c, &[ctx.mi.u, ctx.mi.v], &[a, m, inst]);
        let res = self.stack_run_in_base(ctx, layers, j)?;
        let ty = self.m.infer(res)?;
        if !self.m.is_def_eq(mg, ty)? {
            return err(format!("Failed to synthesize {} result type.", if brk { "break" } else { "continue" }));
        }
        Ok(res)
    }

    /// `ControlStack.mkReturn`.
    fn stack_return(&mut self, ctx: &DoCtx<C>, layers: &[Layer], r: Expr) -> R<Expr> {
        let (m, inst) = self.stack_monad(ctx, layers)?;
        let rho = self.m.infer(r)?;
        let delta = self.fresh_result_type(ctx);
        let mg = self.monad_app(ctx, ctx.block_ty);
        let ex = self.mk_const_app("Except", &[ctx.mi.u, ctx.mi.v], &[rho, delta]);
        let mg2 = self.monad_app(ctx, ex);
        if !self.m.is_def_eq(mg, mg2)? {
            return err("Failed to synthesize early return result type.");
        }
        let ret = self.mk_const_app("EarlyReturnT.return", &[ctx.mi.u, ctx.mi.v], &[rho, m, delta, inst, r]);
        self.stack_run_in_base(ctx, layers, ret)
    }

    /// `ControlStack.mkPure`.
    fn stack_pure(&mut self, ctx: &DoCtx<C>, layers: &[Layer], result: crate::name::Name) -> R<Expr> {
        let (m, inst) = self.stack_monad(ctx, layers)?;
        let (u, v) = (ctx.mi.u, ctx.mi.v);
        let app = self.mk_const_app("Monad.toApplicative", &[u, v], &[m, inst]);
        let pure_inst = self.mk_const_app("Applicative.toPure", &[u, v], &[m, app]);
        let r = self.do_local(result)?;
        let t = self.m.infer(r)?;
        let p = self.mk_const_app("Pure.pure", &[u, v], &[m, pure_inst, t, r]);
        self.stack_run_in_base(ctx, layers, p)
    }

    /// `EffectForwarder.ofCont`.
    fn forwarder(&mut self, ctx: &DoCtx<C>, info: &ControlInfo, dec: DoCont<C>) -> R<Forwarder<C>> {
        let reassigned: Vec<MutVar> = ctx.muts.iter().filter(|v| info.reassigns.contains(&v.name)).cloned().collect();
        let mut layers = Vec::new();
        let (mut return_base, mut break_base, mut continue_base) = (None, None, None);
        if info.returns_early {
            return_base = Some(layers.len());
            layers.push(Layer::EarlyReturn(ctx.ci.ret.ty));
        }
        if !reassigned.is_empty() {
            layers.push(Layer::State(Rc::new(reassigned)));
        }
        if info.breaks && ctx.ci.brk.is_some() {
            break_base = Some(layers.len());
            layers.push(Layer::Break);
        }
        if info.continues && ctx.ci.cont.is_some() {
            continue_base = Some(layers.len());
            layers.push(Layer::Continue);
        }
        let lifted_ty = self.stack_st_m(ctx, &layers, dec.ty)?;
        Ok(Forwarder { orig: dec, layers: Rc::new(layers), return_base, break_base, continue_base, lifted_ty })
    }

    /// `EffectForwarder.lift`: `elab_elem` in the lifted stack, its jumps and its result through the stack's layers.
    fn forwarder_lift(&mut self, ctx: &DoCtx<C>, fw: &Forwarder<C>, elab_elem: impl FnOnce(&mut Self, &DoCtx<C>, DoCont<C>) -> R<Expr>) -> R<Expr> {
        let brk: Option<DoK<C>> = match (&ctx.ci.brk, fw.break_base) {
            (Some(_), Some(b)) => {
                let (ls, hc) = (fw.layers.clone(), fw.continue_base.is_some());
                Some(Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| me.stack_jump(ctx, &ls[..b], true, hc)))
            }
            _ => ctx.ci.brk.clone(),
        };
        let cont: Option<DoK<C>> = match (&ctx.ci.cont, fw.continue_base) {
            (Some(_), Some(b)) => {
                let ls = fw.layers.clone();
                Some(Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| me.stack_jump(ctx, &ls[..b], false, false)))
            }
            _ => ctx.ci.cont.clone(),
        };
        let ret = match fw.return_base {
            Some(b) => {
                let ls = fw.layers.clone();
                ReturnCont { ty: ctx.ci.ret.ty, k: Rc::new(move |me: &mut Self, ctx: &DoCtx<C>, r: Expr| me.stack_return(ctx, &ls[..b], r)) }
            }
            None => ctx.ci.ret.clone(),
        };
        let (ls, name) = (fw.layers.clone(), fw.orig.name);
        let pure: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| me.stack_pure(ctx, &ls, name));
        let pure_cont = DoCont { k: pure, dup: true, ..fw.orig.clone() };
        let ctx2 = DoCtx { ci: Rc::new(ContInfo { ret, brk, cont }), block_ty: fw.lifted_ty, ..ctx.clone() };
        elab_elem(self, &ctx2, pure_cont)
    }

    /// Lean's `Forward.matchApp?`.
    pub(super) fn match_do_forward(&self, term: &Syntax) -> Option<ForwardArg> {
        let strip = |mut term: Syntax| {
            while term.kind() == self.k.paren {
                term = term.arg(1);
            }
            term
        };
        let term = strip(term.clone());
        if term.kind() != self.k.app {
            return None;
        }
        let head = term.arg(0);
        let args = term.arg(1);
        let (last, args) = args.args().split_last()?;
        let last = strip(last.clone());
        let (body, lambda) = if last.kind() == self.k.fun_ {
            let fun = last.arg(1);
            if fun.kind() != self.k.basic_fun || fun.arg(1).nargs() != 0 {
                return None;
            }
            (strip(fun.arg(3)), Some(last))
        } else {
            (last, None)
        };
        (body.kind() == self.k.do_forward).then(|| ForwardArg {
            head, args: args.to_vec(), lambda, body: body.arg(2),
        })
    }

    /// Lean's `tryElabForwardApp?`: elaborate the wrapper with a fresh slot, then elaborate the forwarded
    /// body with the enclosing block's control effects and assign the slot.
    pub(super) fn elab_do_forward(&mut self, ctx: &DoCtx<C>, dec: DoCont<C>, arg: ForwardArg) -> R<Expr> {
        let slot_ty = self.m.new_type_mvar();
        let slot = self.m.new_mvar(slot_ty, MKind::SyntheticOpaque);
        // Elaborate the partial application separately. Its elaboration can eta-expand a
        // missing argument when named or optional parameters follow it.
        let head = if arg.args.is_empty() {
            arg.head
        } else {
            let args = self.null(arg.args);
            Syntax::node(self.k.app, vec![arg.head, args])
        };
        let slot_stx = self.expr_syntax(slot);
        let args = self.null(vec![slot_stx]);
        let app = Syntax::node(self.k.app, vec![head, args]);
        let probe = self.elab(&app, None)?;
        self.validate_do_forward(slot, probe)?;
        let info = self.control_info_seq(&arg.body)?;
        let forwarder = self.forwarder(ctx, &info, dec)?;
        let slot_ty = self.m.instantiate_mvars(slot_ty);
        let lifted_body = if let Some(lambda) = arg.lambda {
            let fun = lambda.arg(1);
            if self.expand_fun_binders(fun.arg(0).args(), &arg.body)?.is_some() {
                return err("A `do←` binder must be a variable. Bind a variable and `match` on it in the body.");
            }
            let fw = forwarder.clone();
            let body = arg.body;
            self.with_fixed_scope(|me| {
                let lifted = me.do_elab_to_syntax(ctx, move |me, ctx, _| {
                    me.forwarder_lift(ctx, &fw, |me, ctx, pc| me.elab_do_seq(ctx, &body, pc, true))
                });
                let fun = Syntax::node(fun.kind(), vec![fun.arg(0), fun.arg(1), fun.arg(2), lifted]);
                me.elab_fun(&Syntax::node(lambda.kind(), vec![lambda.arg(0), fun]), Some(slot_ty))
            })?
        } else {
            self.forwarder_lift(ctx, &forwarder, |me, ctx, pc| me.elab_do_seq(ctx, &arg.body, pc, true))?
        };
        let saved = self.m.cfg_mut().assign_synthetic_opaque;
        self.m.cfg_mut().assign_synthetic_opaque = true;
        let assigned = self.m.is_def_eq(slot, lifted_body);
        self.m.cfg_mut().assign_synthetic_opaque = saved;
        if !assigned? || !self.m.is_assigned(self.mvar_id(slot)) {
            return err("the lifted body's type does not match the wrapper's body slot type");
        }
        let cont = self.stack_restore_cont(ctx, &forwarder.layers, forwarder.orig)?;
        self.mk_bind_unless_pure(ctx, cont, probe)
    }

    /// Its slot has type `… → m α` with the same result as the whole wrapper, and the
    /// result parameter `α` is unconstrained and absent from each input of the slot and every other explicit argument.
    fn validate_do_forward(&mut self, slot: Expr, probe: Expr) -> R<()> {
        let reject = |reason: &str| err(format!("Invalid `do←` wrapper: {reason}. The wrapper must have type `(… → m α) → m α` for a universally quantified `α` that does not appear elsewhere."));
        let ty = self.m.infer(probe)?;
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.whnf_d(ty);
        let E::App(_, alpha) = self.m.st_ref().get(ty) else {
            return reject("its return type is not of the form `m α`");
        };
        if !matches!(self.m.st_ref().get(alpha), E::MVar(_)) {
            return reject("its return type pins `α` to a concrete type");
        }
        let saved = self.m.lctx();
        let result = (|| {
            let slot_ty = self.m.infer(slot)?;
            let (args, result) = self.m.forall_telescope_reducing(slot_ty);
            let result = self.m.instantiate_mvars(result);
            let result = self.whnf_d(result);
            if !self.m.is_def_eq(ty, result)? {
                return reject("the forwarded body's result differs from the wrapper's result");
            }
            for a in args {
                if self.do_forward_arg_mentions(a, alpha)? {
                    return reject("`α` appears in the forwarded body's input type");
                }
            }
            self.m.set_lctx(saved);
            let (f, args) = self.m.st().app_args(probe);
            let f_ty = self.m.infer(f)?;
            let (params, _) = self.m.forall_telescope_reducing(f_ty);
            for (p, arg) in params.into_iter().zip(args) {
                if self.m.fdecl(self.m.fvar_id(p)).bi == BI::Default
                    && self.m.instantiate_mvars(arg) != slot
                    && self.do_forward_arg_mentions(arg, alpha)?
                {
                    return reject("`α` appears in another explicit argument's type");
                }
            }
            Ok(())
        })();
        self.m.set_lctx(saved);
        result
    }

    fn do_forward_arg_mentions(&mut self, arg: Expr, alpha: Expr) -> R<bool> {
        let ty = self.m.infer(arg)?;
        let ty = self.m.instantiate_mvars(ty);
        let mut found = false;
        self.m.st().replace(ty, &mut |_, t, _| {
            found |= t == alpha;
            if found { Some(t) } else { None }
        });
        Ok(found)
    }

    /// `elabDoTry`.
    pub(super) fn elab_do_try(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>) -> R<Expr> {
        let catches: Vec<Syntax> = stx.arg(2).args().to_vec();
        let fin = (stx.arg(3).nargs() > 0).then(|| stx.arg(3).arg(0).arg(1));
        let names: Vec<_> = catches.iter().filter(|c| c.kind() == self.k.do_catch).map(|c| c.arg(1)).filter(Syntax::is_ident).collect();
        self.check_mut_shadowing(ctx, &names)?;
        if catches.is_empty() && fin.is_none() {
            return err("Invalid `try`. There must be a `catch` or `finally`.");
        }
        let mi = ctx.mi;
        let info = self.control_info_elem(stx)?;
        let fw = self.forwarder(ctx, &info, dec)?;
        let try_seq = stx.arg(1);
        let mut body = self.forwarder_lift(ctx, &fw, |me, ctx, pc| me.elab_do_seq(ctx, &try_seq, pc, true))?;
        for c in &catches {
            let c = if c.kind() == self.k.do_catch_match {
                // `catch x => match x with alts`.
                let x = Syntax::ident(self.fresh_user_name("x"));
                let discr = Syntax::node(self.k.match_discr, vec![self.null(vec![]), x.clone()]);
                let m = Syntax::node(self.k.do_match, vec![Syntax::atom("match"), self.null(vec![]), self.null(vec![]), self.null(vec![]), self.null(vec![discr]), Syntax::atom("with"), c.arg(1)]);
                let seq = self.do_seq(vec![m]);
                Syntax::node(self.k.do_catch, vec![Syntax::atom("catch"), x, self.null(vec![]), Syntax::atom("=>"), seq])
            } else {
                c.clone()
            };
            body = self.elab_do_catch(ctx, &fw, body, &c)?;
        }
        if let Some(fin) = fin {
            let beta = self.fresh_result_type(ctx);
            let fail: DoK<C> = Rc::new(|_: &mut Self, _: &DoCtx<C>| err("This `do` block does not support `break`, `continue` or `return`."));
            let fail2 = fail.clone();
            let ret = ReturnCont { ty: ctx.ci.ret.ty, k: Rc::new(move |me: &mut Self, ctx: &DoCtx<C>, _: Expr| fail2(me, ctx)) };
            let fctx = DoCtx { ci: Rc::new(ContInfo { ret, brk: Some(fail.clone()), cont: Some(fail) }), block_ty: beta, ..ctx.clone() };
            let pc = self.pure_cont(beta);
            let f = self.elab_do_seq(&fctx, &fin, pc, true)?;
            let c1 = self.mk_const_app("MonadFinally", &[mi.u, mi.v], &[mi.m]);
            let i1 = self.mk_inst_mvar(c1)?;
            let c2 = self.mk_const_app("Functor", &[mi.u, mi.v], &[mi.m]);
            let i2 = self.mk_inst_mvar(c2)?;
            body = self.mk_const_app("tryFinally", &[mi.u, mi.v], &[mi.m, fw.lifted_ty, beta, i1, i2, body, f]);
        }
        let mut rc = self.stack_restore_cont(ctx, &fw.layers, fw.orig.clone())?;
        let k = rc.k;
        rc.k = Rc::new(move |me, ctx| me.continue_after_region(ctx, &k, info.no_fallthrough));
        self.mk_bind_unless_pure(ctx, rc, body)
    }

    /// `elabDoCatch`: `tryCatch body (fun x => handler)`.
    fn elab_do_catch(&mut self, ctx: &DoCtx<C>, fw: &Forwarder<C>, body: Expr, c: &Syntax) -> R<Expr> {
        let mi = ctx.mi;
        let x = match c.arg(1).ident_name() {
            Some(n) => n,
            None => self.fresh_user_name("x"),
        };
        let typed = c.arg(2).nargs() > 0;
        let ty_stx = if typed { c.arg(2).arg(1) } else { self.do_hole() };
        let seq = c.arg(4);
        let saved = self.m.lctx();
        let r = (|| {
            let eps = self.elab_type(&ty_stx)?;
            let xv = self.m.push_local(x, eps, None, BI::Default, false);
            let ue = self.dec_level_of(eps)?;
            let catcher = if typed {
                let cls = self.mk_const_app("MonadExceptOf", &[ue, mi.u, mi.v], &[eps, mi.m]);
                let inst = self.mk_inst_mvar(cls)?;
                self.mk_const_app("tryCatchThe", &[ue, mi.u, mi.v], &[eps, mi.m, inst, fw.lifted_ty, body])
            } else {
                let cls = self.mk_const_app("MonadExcept", &[ue, mi.u, mi.v], &[eps, mi.m]);
                let inst = self.mk_inst_mvar(cls)?;
                self.mk_const_app("MonadExcept.tryCatch", &[ue, mi.u, mi.v], &[eps, mi.m, inst, fw.lifted_ty, body])
            };
            let h = self.forwarder_lift(ctx, fw, |me, ctx, pc| me.elab_do_seq(ctx, &seq, pc, true))?;
            let h = self.m.mk_lambda(&[xv], h)?;
            Ok(self.m.st().app(catcher, h))
        })();
        self.m.set_lctx(saved);
        r
    }
}
