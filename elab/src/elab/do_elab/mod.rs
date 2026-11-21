//! Lean's `do` notation (`Lean.Elab.Do` and `Lean.Elab.BuiltinDo`, the default elaborator): a block elaborated
//! element by element, each given the continuation that elaborates the rest of the block (`DoElemCont`), with `pure`
//! and `bind` built directly, join points where branches share a continuation, `mut` variables rebound as `let`s and
//! carried through loops and handlers in state tuples. The elements' terms are expanded as Lean's `do` elaborator
//! expands them, after lifting their nested actions (`expand_term_macros`).
mod control;
mod control_info;
mod do_match;
mod elems;
mod for_loop;

use super::Elab;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::{Level, LevelStore};
use crate::meta::{Ctx, Ex, MKind, R, err};
use crate::name::{Name, Part};
use crate::syntax::{Node, Pre, Syntax};
use control_info::ControlInfo;
use std::rc::Rc;

/// An elaborator an `elabToSyntax%` node stands for (Lean's `FixedTermElab`).
pub type FixedElab<C> = Rc<dyn Fn(&mut Elab<C>, Option<Expr>) -> R<Expr>>;
/// The reader's fixed term elaborators. Lean callbacks remain in their shared array. Rust
/// continuations extend it in lexical order and use declaration-local storage for their bodies.
#[derive(Clone, Default)]
pub struct FixedScope {
    pub(super) interpreted: Option<lean_rt::obj::Obj>,
    native: Option<Rc<Vec<usize>>>,
}

impl FixedScope {
    pub(super) fn from_lean(array: lean_rt::obj::Ref<'_>) -> Self {
        Self {
            interpreted: (unsafe { lean_rt::obj::array_size(array.raw()) } != 0).then(|| array.to_owned()),
            native: None,
        }
    }

    fn interpreted_len(&self) -> usize {
        self.interpreted.as_ref().map_or(0, |a| unsafe { lean_rt::obj::array_size(a.borrow().raw()) })
    }

    pub(super) fn native_ids(&self) -> &[usize] {
        self.native.as_deref().map(Vec::as_slice).unwrap_or_default()
    }

    fn push(&mut self, id: usize) {
        Rc::make_mut(self.native.get_or_insert_with(Rc::default)).push(id);
    }

    fn len(&self) -> usize { self.interpreted_len() + self.native_ids().len() }
}

impl std::fmt::Debug for FixedScope {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("FixedScope").field(&self.len()).finish()
    }
}

/// A computation of the `do` elaborator (Lean's `DoElabM Expr`), run in the context it is given.
type DoK<C> = Rc<dyn Fn(&mut Elab<C>, &DoCtx<C>) -> R<Expr>>;

/// Lean's `MonadInfo`: the monad `m : Type u → Type v`.
#[derive(Clone, Copy)]
struct MonadInfo {
    m: Expr,
    u: Level,
    v: Level,
}

/// A `let mut` variable: its name and the variable of its declaration.
#[derive(Clone)]
struct MutVar {
    name: Name,
}

/// Lean's `ReturnCont`: the jump of `return e`, given `e`.
struct ReturnCont<C: Core> {
    ty: Expr,
    k: Rc<dyn Fn(&mut Elab<C>, &DoCtx<C>, Expr) -> R<Expr>>,
}

impl<C: Core> Clone for ReturnCont<C> {
    fn clone(&self) -> Self {
        ReturnCont { ty: self.ty, k: self.k.clone() }
    }
}

/// Lean's `ContInfo`: the continuations of `return`, `break` and `continue`.
struct ContInfo<C: Core> {
    ret: ReturnCont<C>,
    brk: Option<DoK<C>>,
    cont: Option<DoK<C>>,
}

impl<C: Core> Clone for ContInfo<C> {
    fn clone(&self) -> Self {
        ContInfo { ret: self.ret.clone(), brk: self.brk.clone(), cont: self.cont.clone() }
    }
}

/// Lean's `Do.Context`.
struct DoCtx<C: Core> {
    mi: MonadInfo,
    /// The `mut` variables in declaration order.
    muts: Rc<Vec<MutVar>>,
    /// The result type of the current block.
    block_ty: Expr,
    ci: Rc<ContInfo<C>>,
}

impl<C: Core> Clone for DoCtx<C> {
    fn clone(&self) -> Self {
        DoCtx { mi: self.mi, muts: self.muts.clone(), block_ty: self.block_ty, ci: self.ci.clone() }
    }
}

/// Lean's `DoElemCont`: the rest of the block, elaborated with its result bound to `name : ty`; `dup` when it may be
/// elaborated more than once (Lean's `.duplicable`).
struct DoCont<C: Core> {
    name: Name,
    ty: Expr,
    k: DoK<C>,
    dup: bool,
}

impl<C: Core> Clone for DoCont<C> {
    fn clone(&self) -> Self {
        DoCont { name: self.name, ty: self.ty, k: self.k.clone(), dup: self.dup }
    }
}

impl<C: Core> Elab<C> {
    /// `do seq` (Lean's `elabDo`).
    pub(super) fn elab_do(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        self.try_postpone_if_none_or_mvar(expected)?;
        let (mi, ty) = self.extract_monad_info(expected)?;
        let ret = ReturnCont {
            ty,
            k: Rc::new(|me: &mut Self, ctx: &DoCtx<C>, x: Expr| {
                let t = me.m.infer(x)?;
                me.mk_pure_app(ctx, t, x)
            }),
        };
        let ctx = DoCtx { mi, muts: Rc::new(Vec::new()), block_ty: ty, ci: Rc::new(ContInfo { ret, brk: None, cont: None }) };
        let cont = self.pure_cont(ty);
        self.elab_do_seq(&ctx, &stx.arg(1), cont, true)
    }

    /// `elabFixedTermElab`.
    pub(super) fn elab_fixed(&mut self, stx: &Syntax, expected: Option<Expr>) -> R<Expr> {
        let Some(index) = self.syntax_nat_lit(&stx.arg(1)) else {
            return err("unexpected syntax");
        };
        let size = self.term_reader.fixed.len();
        let Some(i) = usize::try_from(&index).ok().filter(|&i| i < size) else {
            return err(format!("Fixed term elaborator {index} not found. There were only {size} fixed term elaborators registered."));
        };
        if let Some(offset) = i.checked_sub(self.term_reader.fixed.interpreted_len()) {
            self.run_native_fixed(self.term_reader.fixed.native_ids()[offset], expected)
        } else {
            self.lean_fixed_term(stx, expected)
        }
    }

    pub(super) fn run_native_fixed(&mut self, id: usize, expected: Option<Expr>) -> R<Expr> {
        let Some(f) = id.checked_sub(self.fixed_elab_base).and_then(|i| self.fixed_elabs.get(i)).cloned() else {
            return err("Fixed term elaborator belongs to a finished declaration");
        };
        f(self, expected)
    }

    fn with_fixed_scope<T>(&mut self, k: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.term_reader.fixed.clone();
        let r = k(self);
        self.term_reader.fixed = saved;
        r
    }

    /// `doElabToSyntax`: syntax that elaborates as `f` in the context `ctx`.
    fn do_elab_to_syntax(&mut self, ctx: &DoCtx<C>, f: impl Fn(&mut Self, &DoCtx<C>, Option<Expr>) -> R<Expr> + 'static) -> Syntax {
        let ctx = ctx.clone();
        let i = self.term_reader.fixed.len();
        self.term_reader.fixed.push(self.fixed_elab_base + self.fixed_elabs.len());
        self.fixed_elabs.push(Rc::new(move |me: &mut Self, ty: Option<Expr>| f(me, &ctx, ty)));
        Syntax::node(self.k.native_fixed_term, vec![Syntax::atom("elabToSyntax%"), Syntax::node(self.k.num, vec![Syntax::atom(&i.to_string())])])
    }

    /// `doElabToSyntax f (postponeElabTerm · (m γ))`: `f` postponed.
    fn postpone_do(&mut self, ctx: &DoCtx<C>, f: impl Fn(&mut Self, &DoCtx<C>) -> R<Expr> + 'static) -> R<Expr> {
        self.with_fixed_scope(|me| {
            let stx = me.do_elab_to_syntax(ctx, move |me, ctx, _| f(me, ctx));
            let mg = me.monad_app(ctx, ctx.block_ty);
            me.postpone_elab_pub(&stx, Some(mg))
        })
    }

    // The monad.

    /// Lean's `extractMonadInfo`: the monad and result type of the expected type `m α`.
    fn extract_monad_info(&mut self, expected: Option<Expr>) -> R<(MonadInfo, Expr)> {
        let Some(et) = expected else { return self.unknown_monad() };
        let mut t = self.m.instantiate_mvars(et);
        loop {
            if let Some(r) = self.split_monad_app(t)? {
                return Ok(r);
            }
            let t2 = self.m.whnf_core(t);
            if t2 != t {
                t = t2;
                continue;
            }
            if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(t)), E::MVar(_)) {
                return self.unknown_monad();
            }
            match self.m.unfold_definition(t) {
                Some(t3) => t = t3,
                None => {
                    return err(format!(
                        "invalid `do` notation, expected type is not a monad application {}\nYou can use the `do` notation in pure code by writing `Id.run do` instead of `do`, where `Id` is the identity monad.",
                        self.show(t)
                    ));
                }
            }
        }
    }

    fn unknown_monad(&mut self) -> R<(MonadInfo, Expr)> {
        let (u, v) = (self.m.new_lmvar(), self.m.new_lmvar());
        let (su, sv) = (self.m.st().lv.succ(u), self.m.st().lv.succ(v));
        let (a, b) = (self.m.st().sort(su), self.m.st().sort(sv));
        let arr = self.do_arrow(a, b);
        let m = self.m.new_mvar(arr, MKind::Natural);
        let ty = self.m.new_mvar(a, MKind::Natural);
        Ok((MonadInfo { m, u, v }, ty))
    }

    /// `DoOps.default.splitMonadApp?`.
    fn split_monad_app(&mut self, ty: Expr) -> R<Option<(MonadInfo, Expr)>> {
        let t = self.consume_mdata(ty);
        let E::App(m, r) = self.m.st_ref().get(t) else { return Ok(None) };
        if !self.m.is_type(r) {
            return Ok(None);
        }
        let u = self.dec_level_of(r)?;
        let v = self.dec_level_of(ty)?;
        let (u, v) = (self.m.normalize_level(u), self.m.normalize_level(v));
        Ok(Some((MonadInfo { m, u, v }, r)))
    }

    fn consume_mdata(&self, mut e: Expr) -> Expr {
        while let E::MData(_, x) = self.m.st_ref().get(e) {
            e = x;
        }
        e
    }

    fn monad_app(&mut self, ctx: &DoCtx<C>, a: Expr) -> Expr {
        self.m.st().app(ctx.mi.m, a)
    }

    /// `PUnit` at the monad's level (`Unit` at level 0).
    fn punit(&mut self, ctx: &DoCtx<C>) -> Expr {
        if ctx.mi.u == LevelStore::ZERO {
            return self.mk_const_app("Unit", &[], &[]);
        }
        let l = self.m.st().lv.succ(ctx.mi.u);
        self.mk_const_app("PUnit", &[l], &[])
    }

    fn punit_unit(&mut self, ctx: &DoCtx<C>) -> Expr {
        if ctx.mi.u == LevelStore::ZERO {
            return self.mk_const_app("Unit.unit", &[], &[]);
        }
        let l = self.m.st().lv.succ(ctx.mi.u);
        self.mk_const_app("PUnit.unit", &[l], &[])
    }

    /// `mkFreshResultType`: a fresh `α` of `m α`.
    fn fresh_result_type(&mut self, ctx: &DoCtx<C>) -> Expr {
        let l = self.m.st().lv.succ(ctx.mi.u);
        let s = self.m.st().sort(l);
        self.m.new_mvar(s, MKind::Natural)
    }

    /// Lean's `mkArrow`.
    fn do_arrow(&mut self, a: Expr, b: Expr) -> Expr {
        let x = self.fresh_user_name("x");
        let b = self.m.st().lift_loose(b, 0, 1);
        self.m.st().pi(x, BI::Default, a, b)
    }

    /// Lean's `mkFreshUserName`.
    fn fresh_user_name(&mut self, base: &str) -> Name {
        let n = self.m.n(base);
        self.inaccessible(n)
    }

    /// `pure (α := α) e` (`DoOps.default.mkPureApp`).
    fn mk_pure_app(&mut self, ctx: &DoCtx<C>, a: Expr, e: Expr) -> R<Expr> {
        let MonadInfo { m, u, v } = ctx.mi;
        let l = self.m.st().lv.succ(u);
        let s = self.m.st().sort(l);
        let a = self.ensure_has_type(Some(s), a)?;
        let e = self.ensure_has_type(Some(a), e)?;
        let cls = self.mk_const_app("Pure", &[u, v], &[m]);
        let inst = self.mk_inst_mvar(cls)?;
        let inst = self.m.instantiate_mvars(inst);
        Ok(self.mk_const_app("Pure.pure", &[u, v], &[m, inst, a, e]))
    }

    /// `bind (α := α) (β := β) e k` (`DoOps.default.mkBindApp`).
    fn mk_bind_app(&mut self, ctx: &DoCtx<C>, a: Expr, b: Expr, e: Expr, k: Expr) -> R<Expr> {
        let MonadInfo { m, u, v } = ctx.mi;
        let l = self.m.st().lv.succ(u);
        let s = self.m.st().sort(l);
        let a = self.ensure_has_type(Some(s), a)?;
        let ma = self.m.st().app(m, a);
        let e = self.ensure_has_type(Some(ma), e)?;
        let mb = self.m.st().app(m, b);
        let arr = self.do_arrow(a, mb);
        let k = self.ensure_has_type(Some(arr), k)?;
        let cls = self.mk_const_app("Bind", &[u, v], &[m]);
        let inst = self.mk_inst_mvar(cls)?;
        Ok(self.mk_const_app("Bind.bind", &[u, v], &[m, inst, a, b, e, k]))
    }

    /// `DoOps.default.isPureApp?`.
    fn is_pure_app(&mut self, e: Expr) -> Option<Expr> {
        let pure = self.m.n("Pure.pure");
        if !self.m.st_ref().is_app_of(e, pure, 4) {
            return None;
        }
        Some(self.m.st_ref().app_args(e).1[3])
    }

    /// `isDefEqGuarded`.
    fn do_def_eq_guarded(&mut self, a: Expr, b: Expr) -> bool {
        self.m.is_def_eq(a, b).unwrap_or(false)
    }

    /// The latest local named `n` (Lean's `getFVarFromUserName`).
    fn do_local(&mut self, n: Name) -> R<Expr> {
        let lctx = self.m.lctx();
        match self.m.ctx_fvars(lctx).into_iter().rev().find(|&x| self.m.fdecl(x).name == n) {
            Some(x) => Ok(self.m.st().fvar(x)),
            None => err(format!("unknown free variable `{}`", self.m.st_ref().names.display(n))),
        }
    }

    fn local_type(&mut self, n: Name) -> R<Expr> {
        let x = self.do_local(n)?;
        Ok(self.m.fdecl(self.m.fvar_id(x)).ty)
    }

    /// `observingPostpone`: `None` (the state restored) when `f` postpones.
    fn observing_postpone(&mut self, f: impl FnOnce(&mut Self) -> R<Expr>) -> R<Option<Expr>> {
        let s = self.save_elab();
        match f(self) {
            Ok(e) => Ok(Some(e)),
            Err(Ex::Postpone) => {
                self.restore_elab(&s);
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    /// `mapLetDeclZeta`: `k` with `name : ty := val` in context, the variable replaced by `val` in its result.
    fn map_let_decl_zeta(&mut self, name: Name, ty: Expr, val: Expr, k: impl FnOnce(&mut Self) -> R<Expr>) -> R<Expr> {
        let lctx = self.m.lctx();
        let r = (|| {
            let x = self.m.push_binder(name, ty, Some(val), BI::Default, true);
            let b = k(self)?;
            let id = self.m.fvar_id(x);
            // `replaceFVarsM`: `abstractM`, which eliminates the metavariables' dependencies on `x` first.
            let b = self.m.elim_mvar_deps(&[id], b)?;
            let b = self.m.st().abstract_fvars(b, &[id]);
            Ok(self.m.st().instantiate1(b, val))
        })();
        self.m.set_lctx(lctx);
        r
    }

    // Continuations.

    /// `DoElemCont.mkPure`.
    fn pure_cont(&mut self, ty: Expr) -> DoCont<C> {
        let r = self.fresh_user_name("r");
        let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
            let x = me.do_local(r)?;
            let t = me.m.fdecl(me.m.fvar_id(x)).ty;
            me.mk_pure_app(ctx, t, x)
        });
        DoCont { name: r, ty, k, dup: true }
    }

    /// `DoElemCont.ensureHasTypeAt`: under `errToSorry`, a mismatch is logged and the continuation gets its result
    /// as an implementation-detail `have` of a synthetic `sorry`.
    fn ensure_cont_type(&mut self, dec: DoCont<C>, ty: Expr) -> R<DoCont<C>> {
        if self.do_def_eq_guarded(dec.ty, ty) {
            return Ok(dec);
        }
        use crate::meta::msg_data::MsgData;
        let msg = self.msg(crate::md![
            "Type mismatch. The `do` element has monadic result type",
            MsgData::indent_expr(ty),
            "\nbut the rest of the `do` block has monadic result type",
            MsgData::indent_expr(dec.ty)
        ]);
        if !self.err_to_sorry {
            return Err(Ex::Error(msg));
        }
        let r = self.get_ref().clone();
        self.log_at(&r, super::log::Severity::Error, msg)?;
        let name = self.fresh_user_name("__r");
        let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| {
            let v = me.mk_sorry(dec.ty, true)?;
            let lctx = me.m.lctx();
            let r = (|| {
                let x = me.m.push_impl_detail(dec.name, dec.ty, Some(v), true);
                let body = (dec.k)(me, ctx)?;
                let id = me.m.fvar_id(x);
                me.m.mk_let_fvars(&[id], body, true)
            })();
            me.m.set_lctx(lctx);
            r
        });
        Ok(DoCont { name, ty, k, dup: dec.dup })
    }

    /// `DoElemCont.ensureUnit`.
    fn ensure_unit(&mut self, ctx: &DoCtx<C>, dec: DoCont<C>) -> R<DoCont<C>> {
        let t = self.punit(ctx);
        self.ensure_cont_type(dec, t)
    }

    /// `DoElemCont.continueWithUnit`.
    fn continue_with_unit(&mut self, ctx: &DoCtx<C>, dec: DoCont<C>) -> R<Expr> {
        let dec = self.ensure_unit(ctx, dec)?;
        let (t, v) = (self.punit(ctx), self.punit_unit(ctx));
        self.map_let_decl_zeta(dec.name, t, v, |me| (dec.k)(me, ctx))
    }

    /// `DoElemCont.mkBindUnlessPure`: `e >>= fun dec.name => dec.k`, contracted when the continuation is `pure` of its
    /// result, or `e` is `pure` of a `PUnit`.
    fn mk_bind_unless_pure(&mut self, ctx: &DoCtx<C>, dec: DoCont<C>, e: Expr) -> R<Expr> {
        let (x, ety) = (dec.name, dec.ty);
        let kty = self.fresh_result_type(ctx);
        let lctx = self.m.lctx();
        let r = (|| {
            let xf = self.m.push_binder(x, ety, None, BI::Default, false);
            let body = (dec.k)(self, ctx)?;
            let body1 = self.consume_mdata(body);
            if self.is_pure_app(body1) == Some(xf) {
                let body2 = self.mk_pure_app(ctx, ety, xf)?;
                if self.m.new_depth(|m| m.is_def_eq(body1, body2))? {
                    return Ok(e);
                }
            }
            let e1 = self.consume_mdata(e);
            if let Some(eres) = self.is_pure_app(e1) {
                let e2 = self.mk_pure_app(ctx, ety, eres)?;
                let unit = self.punit(ctx);
                let (is_pure, is_dup) = self.m.new_depth(|m| -> R<(bool, bool)> { Ok((m.is_def_eq(e, e2)?, m.is_def_eq(ety, unit)?)) })?;
                if is_pure && is_dup {
                    return self.map_let_decl_zeta(x, ety, eres, |me| (dec.k)(me, ctx));
                }
            }
            let mk = self.m.st().app(ctx.mi.m, kty);
            let body = self.ensure_has_type(Some(mk), body)?;
            let k = self.m.mk_lambda(&[xf], body)?;
            self.mk_bind_app(ctx, ety, kty, e, k)
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// `withLCtxKeepingMutVarDefs`: `k` in the local context `old`, to which the latest definitions of the `mut`
    /// variables `muts` and of `result` (and what their types mention) are added, with `muts` as the `mut` variables.
    fn with_lctx_keeping_mut_var_defs(&mut self, cur: &DoCtx<C>, old: Ctx, muts: Rc<Vec<MutVar>>, result: Name, k: impl FnOnce(&mut Self, &DoCtx<C>) -> R<Expr>) -> R<Expr> {
        let mut names: Vec<Name> = muts.iter().map(|v| v.name).collect();
        names.push(result);
        let child = self.m.lctx();
        let start = self.m.ctx_fvars(old).len();
        let ids = self.m.ctx_fvars(child);
        let mut tunnel = Vec::new();
        for (i, &x) in ids.iter().enumerate().rev() {
            if names.is_empty() || i < start {
                break;
            }
            if let Some(p) = names.iter().position(|&n| n == self.m.local_name(child, x)) {
                names.remove(p);
                tunnel.push(x);
            }
        }
        tunnel.reverse();
        let mut deps = Vec::new();
        for &x in &tunnel {
            let t = self.m.fdecl(x).ty;
            for y in self.fvars_of(t) {
                if !deps.contains(&y) && ids.iter().position(|&z| z == y).is_some_and(|i| i >= start) {
                    deps.push(y);
                }
            }
        }
        deps.sort_by_key(|y| ids.iter().position(|z| z == y));
        tunnel.retain(|x| !deps.contains(x));
        let mut c = old;
        for x in deps.into_iter().chain(tunnel) {
            let n = self.m.local_name(child, x);
            c = self.m.ctx_push(c, x, n);
        }
        self.m.set_lctx(c);
        let ctx = DoCtx { muts, ..cur.clone() };
        let r = k(self, &ctx);
        self.m.set_lctx(child);
        r
    }

    /// `DoElemCont.withDuplicableCont`: `caller` given a duplicable continuation, a jump to a join point whose
    /// right-hand side is `nondup`'s continuation when it is not duplicable.
    fn with_duplicable_cont(&mut self, ctx: &DoCtx<C>, nondup: DoCont<C>, info: &ControlInfo, caller: Rc<dyn Fn(&mut Self, &DoCtx<C>, DoCont<C>) -> R<Expr>>) -> R<Expr> {
        if nondup.dup {
            return caller(self, ctx, nondup);
        }
        let mg = self.monad_app(ctx, ctx.block_ty);
        let muts: Rc<Vec<MutVar>> = Rc::new(ctx.muts.iter().filter(|v| info.reassigns.contains(&v.name)).cloned().collect());
        let jn = self.fresh_user_name("__do_jp");
        let mut tys = Vec::new();
        for v in muts.iter() {
            tys.push(self.local_type(v.name)?);
        }
        let mut jty = mg;
        for &t in tys.iter().rev() {
            jty = self.do_arrow(t, jty);
        }
        let jty = self.do_arrow(nondup.ty, jty);
        let rhs_mv = self.m.new_mvar(jty, MKind::SyntheticOpaque);
        let rhs_id = self.mvar_id(rhs_mv);
        let lctx = self.m.lctx();
        let r = (|| {
            let jp = self.m.push_local(jn, jty, Some(rhs_mv), BI::Default, true);
            let (result, muts2) = (nondup.name, muts.clone());
            let jump: DoK<C> = Rc::new(move |me: &mut Self, _: &DoCtx<C>| {
                let j = me.do_local(jn)?;
                let r = me.do_local(result)?;
                let mut e = me.m.st().app(j, r);
                for v in muts2.iter() {
                    let x = me.do_local(v.name)?;
                    e = me.m.st().app(e, x);
                }
                Ok(e)
            });
            let jdec = DoCont { k: jump, dup: true, ..nondup.clone() };
            let body_k = {
                let caller = caller.clone();
                move |me: &mut Self, ctx: &DoCtx<C>| caller(me, ctx, jdec.clone())
            };
            let body = self.observing_postpone(|me| body_k(me, ctx))?;
            let saved = self.m.lctx();
            let mctx = self.m.mdecl(rhs_id).lctx;
            self.m.set_lctx(mctx);
            let rhs = (|| {
                let r = self.m.push_local(nondup.name, nondup.ty, None, BI::Default, false);
                let mut xs = vec![r];
                for (v, &t) in muts.iter().zip(&tys) {
                    xs.push(self.m.push_local(v.name, t, None, BI::Default, false));
                }
                let e = (nondup.k)(self, ctx)?;
                self.m.mk_lambda(&xs, e)
            })();
            self.m.set_lctx(saved);
            let rhs = rhs?;
            if !self.assign_checked(rhs_id, rhs) {
                return err("Bug in a `do` elaborator. Failed to assign join point RHS");
            }
            let body = match body {
                Some(b) => b,
                None => self.postpone_do(ctx, body_k)?,
            };
            let jid = self.m.fvar_id(jp);
            if info.num_regular_exits > 1 {
                self.m.mk_let_fvars(&[jid], body, true)
            } else {
                let body = self.m.elim_mvar_deps(&[jid], body)?;
                let b = self.m.st().abstract_fvars(body, &[jid]);
                Ok(self.m.instantiate_beta_rev(b, &[rhs]))
            }
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// `bindMutVarsFromTuple`: `k` with the variables `vars` bound to the components of the tuple `tuple`.
    fn bind_mut_vars_from_tuple(&mut self, vars: &[Name], tuple: Expr, k: impl FnOnce(&mut Self) -> R<Expr>) -> R<Expr> {
        let lctx = self.m.lctx();
        let r = (|| {
            let mut lets = Vec::new();
            let mut t = tuple;
            let mut rest = vars;
            loop {
                let tid = self.m.fvar_id(t);
                let tty = self.m.fdecl(tid).ty;
                match rest {
                    [] => break,
                    [x] => {
                        let xf = self.m.push_local(*x, tty, Some(t), BI::Default, false);
                        lets.push(self.m.fvar_id(xf));
                        break;
                    }
                    [x, y] => {
                        let (fst, fty, snd, sty) = self.prod_fields(t, tty)?;
                        let xf = self.m.push_local(*x, fty, Some(fst), BI::Default, false);
                        let yf = self.m.push_local(*y, sty, Some(snd), BI::Default, false);
                        lets.extend([self.m.fvar_id(xf), self.m.fvar_id(yf)]);
                        break;
                    }
                    [x, xs @ ..] => {
                        let (fst, fty, snd, sty) = self.prod_fields(t, tty)?;
                        let xf = self.m.push_local(*x, fty, Some(fst), BI::Default, false);
                        let tn = self.m.fdecl(tid).name;
                        let r = self.m.push_local(tn, sty, Some(snd), BI::Default, false);
                        lets.extend([self.m.fvar_id(xf), self.m.fvar_id(r)]);
                        t = r;
                        rest = xs;
                    }
                }
            }
            let b = k(self)?;
            self.m.mk_binding(false, &lets, b, true)
        })();
        self.m.set_lctx(lctx);
        r
    }

    /// `getProdFields`.
    fn prod_fields(&mut self, tuple: Expr, ty: Expr) -> R<(Expr, Expr, Expr, Expr)> {
        let ty = if matches!(self.m.st_ref().get(self.m.st_ref().app_fn(ty)), E::MVar(_)) { self.m.instantiate_mvars(ty) } else { ty };
        let prod = self.m.n("Prod");
        if !self.m.st_ref().is_app_of(ty, prod, 2) {
            return err(format!("Internal error: Expected Prod, got {}", self.show(ty)));
        }
        let (f, args) = self.m.st_ref().app_args(ty);
        let E::Const(_, us) = self.m.st_ref().get(f) else { unreachable!() };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        let (a, b) = (args[0], args[1]);
        let fst = self.mk_const_app("Prod.fst", &us, &[a, b, tuple]);
        let snd = self.mk_const_app("Prod.snd", &us, &[a, b, tuple]);
        Ok((fst, a, snd, b))
    }

    /// `mkProdMkN`: the tuple of `es` and its type, `PUnit.unit` at level `u` when there are none.
    fn mk_prod_mk_n(&mut self, es: &[Expr], u: Level) -> R<(Expr, Expr)> {
        let Some((&last, init)) = es.split_last() else {
            let l = self.m.st().lv.succ(u);
            return Ok((self.mk_const_app("PUnit.unit", &[l], &[]), self.mk_const_app("PUnit", &[l], &[])));
        };
        let mut tuple = last;
        let mut tty = self.m.infer(last)?;
        let mut u = self.dec_level_of(tty)?;
        for &e in init.iter().rev() {
            let t = self.m.infer(e)?;
            let u2 = self.dec_level_of(t)?;
            tuple = self.mk_const_app("Prod.mk", &[u2, u], &[t, tty, e, tuple]);
            tty = self.mk_const_app("Prod", &[u2, u], &[t, tty]);
            let mx = self.m.st().lv.max(u, u2);
            u = self.m.normalize_level(mx);
        }
        Ok((tuple, tty))
    }

    /// `mkProdN`: the tuple type of `ts`, `PUnit` at level `u` when there are none.
    fn mk_prod_n(&mut self, ts: &[Expr], u: Level) -> R<Expr> {
        let Some((&last, init)) = ts.split_last() else {
            let l = self.m.st().lv.succ(u);
            return Ok(self.mk_const_app("PUnit", &[l], &[]));
        };
        let mut tty = last;
        let mut u = self.dec_level_of(last)?;
        for &t in init.iter().rev() {
            let u2 = self.dec_level_of(t)?;
            tty = self.mk_const_app("Prod", &[u2, u], &[t, tty]);
            let mx = self.m.st().lv.max(u, u2);
            u = self.m.normalize_level(mx);
        }
        Ok(tty)
    }

    // Elements.

    /// `elabDoSeq`.
    fn elab_do_seq(&mut self, ctx: &DoCtx<C>, seq: &Syntax, dec: DoCont<C>, catch_postpone: bool) -> R<Expr> {
        let elems = self.do_elems(seq);
        if elems.is_empty() {
            return err("Empty array of `do` elements passed to `elabDoElems1`.");
        }
        let s = self.save_elab();
        match self.elab_do_elems(ctx, Rc::new(elems), dec.clone(), catch_postpone) {
            Err(Ex::Postpone) if catch_postpone => {
                self.restore_elab(&s);
                let seq = seq.clone();
                self.postpone_do(ctx, move |me, ctx| me.elab_do_seq(ctx, &seq, dec.clone(), true))
            }
            r => r,
        }
    }

    /// Lean's `getDoElems`.
    fn do_elems(&self, seq: &Syntax) -> Vec<Syntax> {
        let items = if seq.kind() == self.k.do_seq_bracketed {
            seq.arg(1)
        } else if seq.kind() == self.k.do_seq_indent {
            seq.arg(0)
        } else {
            return Vec::new();
        };
        items.args().iter().map(|i| i.arg(0)).collect()
    }

    /// `elabDoElems1`: each element continued by the next, the last by `dec`.
    fn elab_do_elems(&mut self, ctx: &DoCtx<C>, elems: Rc<Vec<Syntax>>, dec: DoCont<C>, catch_postpone: bool) -> R<Expr> {
        let r = self.fresh_user_name("__r");
        let unit = self.punit(ctx);
        self.elab_do_elems_from(ctx, elems, 0, dec, (r, unit), catch_postpone)
    }

    fn elab_do_elems_from(&mut self, ctx: &DoCtx<C>, elems: Rc<Vec<Syntax>>, i: usize, dec: DoCont<C>, unit: (Name, Expr), catch_postpone: bool) -> R<Expr> {
        let el = elems[i].clone();
        if i + 1 == elems.len() {
            return self.elab_do_elem(ctx, &el, dec, catch_postpone);
        }
        let k: DoK<C> = Rc::new(move |me: &mut Self, ctx: &DoCtx<C>| me.elab_do_elems_from(ctx, elems.clone(), i + 1, dec.clone(), unit, catch_postpone));
        self.elab_do_elem(ctx, &el, DoCont { name: unit.0, ty: unit.1, k, dup: false }, catch_postpone)
    }

    /// `elabDoElem`: the element's macro expanded, its nested actions lifted, then its elaborator.
    fn elab_do_elem(&mut self, ctx: &DoCtx<C>, stx: &Syntax, dec: DoCont<C>, catch_postpone: bool) -> R<Expr> {
        if let Some(r) = self.lean_meta_expand_macro(stx) {
            let s = r.map_err(Ex::error)?;
            return self.elab_do_elem(ctx, &s, dec, catch_postpone);
        }
        let (mut lifted, stx) = self.expand_nested_actions(stx)?;
        if !lifted.is_empty() {
            lifted.push(stx);
            return self.elab_do_elems(ctx, Rc::new(lifted), dec, catch_postpone);
        }
        let stx = self.expand_elem_terms(&stx)?;
        let s = self.save_elab();
        let result = self.elab_do_elem_core(ctx, &stx, dec.clone());
        if crate::tactic_dump::enabled() && let Ok(value) = result {
            let expected = self.monad_app(ctx, ctx.block_ty);
            crate::tactic_dump::do_term(self, &stx, expected, value);
        }
        match result {
            Err(Ex::Postpone) if catch_postpone => {
                self.restore_elab(&s);
                self.postpone_do(ctx, move |me, ctx| me.elab_do_elem_core(ctx, &stx, dec.clone()))
            }
            r => r,
        }
    }

    /// The element `stx` with the macros of its terms expanded, its sequences left to their turn and its patterns to
    /// the elaborators that take them (which treat quotations as syntax patterns).
    fn expand_elem_terms(&mut self, stx: &Syntax) -> R<Syntax> {
        let Node::Node(k, args) = &*stx.0 else { return Ok(stx.clone()) };
        let kk = &self.k;
        if [kk.do_seq_indent, kk.do_seq_bracketed, kk.term_do, kk.do_forward, kk.expr_stx, kk.native_fixed_term].contains(k) {
            return Ok(stx.clone());
        }
        // Pattern positions (a `do` `match`'s alternatives, whose right-hand sides are sequences).
        let pat_at = if *k == kk.do_let_else {
            Some(3)
        } else if *k == kk.do_pat_decl || *k == kk.let_pat_decl {
            Some(0)
        } else if *k == kk.do_match || *k == kk.do_catch_match {
            Some(stx.nargs() - 1)
        } else {
            None
        };
        let compound = self.is_do_elem(stx) || [kk.do_id_decl, kk.do_pat_decl, kk.let_decl, kk.let_pat_decl, kk.let_id_decl, kk.let_id_decl_no_binders, kk.do_if_prop, kk.do_for_decl, kk.do_catch, kk.do_catch_match, kk.null].contains(k)
            || self.contains_seq(stx);
        if !compound {
            return self.expand_term_macros(stx).map_err(Ex::error);
        }
        let mut out = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            out.push(if pat_at == Some(i) { a.clone() } else { self.expand_elem_terms(a)? });
        }
        Ok(Syntax::node(*k, out))
    }

    /// Whether `stx` has a sequence of the element in it (not one of a `do` term's).
    fn contains_seq(&self, stx: &Syntax) -> bool {
        let Node::Node(k, args) = &*stx.0 else { return false };
        *k == self.k.do_seq_indent || *k == self.k.do_seq_bracketed || *k != self.k.term_do && args.iter().any(|a| self.contains_seq(a))
    }

    // Nested actions.

    /// Lean's `expandNestedActions`: the `let x ← e` elements of the nested actions `(← e)` of `stx`, and `stx` with
    /// them replaced by their variables.
    fn expand_nested_actions(&mut self, stx: &Syntax) -> R<(Vec<Syntax>, Syntax)> {
        if !self.has_nested_actions(stx) {
            return Ok((Vec::new(), stx.clone()));
        }
        let base = self.fresh_user_name("__do_lift");
        let mut lifts = Vec::new();
        let s = self.expand_nested_actions_aux(base, false, false, stx, &mut lifts)?;
        Ok((lifts, s))
    }

    /// `liftNestedActionDelimiter`.
    fn nested_action_delimiter(&self, k: Name) -> bool {
        let kk = &self.k;
        [kk.term_do, kk.do_forward, kk.do_seq_indent, kk.do_seq_bracketed, kk.term_return, kk.term_unless, kk.term_try, kk.term_for].contains(&k)
    }

    /// `hasNestedActionsToLift`.
    fn has_nested_actions(&self, stx: &Syntax) -> bool {
        let Node::Node(k, args) = &*stx.0 else { return false };
        if self.nested_action_delimiter(*k) {
            return false;
        }
        if *k == self.k.nested_action {
            return true;
        }
        if *k == self.k.term_if_then_else || *k == self.k.term_dep_if_then_else {
            return args.len() >= 2 && self.has_nested_actions(&args[1]);
        }
        args.iter().any(|a| self.has_nested_actions(a))
    }

    pub(in crate::elab) fn is_quot(&self, stx: &Syntax) -> bool {
        let k = stx.kind();
        k == self.k.dynamic_quot || matches!(self.m.st_ref().names.part(k), Part::Str(s) if self.m.st_ref().names.sym_str(s) == "quot")
    }

    pub(super) fn is_antiquot(&self, stx: &Syntax) -> bool {
        matches!(&*stx.0, Node::Node(..)) && matches!(self.m.st_ref().names.part(stx.kind()), Part::Str(s) if self.m.st_ref().names.sym_str(s) == "antiquot")
    }

    /// `nestedActionForbiddenBinder`. Quotations reach the elaborator expanded (`syntax_cmds::quot`), where Lean lifts
    /// their antiquotations' nested actions first: the expansion's own `fun`s, whose binders are hygienic, are no
    /// binders of the source.
    fn nested_action_forbidden_binder(&self, stx: &Syntax) -> bool {
        let k = stx.kind();
        let kk = &self.k;
        if k == kk.fun_ {
            let bs = stx.arg(1).arg(0);
            let names = &self.m.st_ref().names;
            return !(stx.arg(1).kind() == kk.basic_fun && bs.nargs() > 0 && bs.args().iter().all(|b| b.ident_name().is_some_and(|n| names.has_macro_scopes(n))));
        }
        if k == kk.match_alts || k == kk.do_let_rec || k == kk.letrec {
            return true;
        }
        if k == kk.let_decl {
            let d = stx.arg(0);
            return d.kind() == kk.let_eqns_decl || d.kind() == kk.let_id_decl && d.arg(1).nargs() > 0;
        }
        false
    }

    /// `expandNestedActionsAux`.
    fn expand_nested_actions_aux(&mut self, base: Name, in_quot: bool, in_binder: bool, stx: &Syntax, lifts: &mut Vec<Syntax>) -> R<Syntax> {
        let Node::Node(k, args) = &*stx.0 else { return Ok(stx.clone()) };
        let k = *k;
        if k == self.k.choice {
            let mut alts = Vec::new();
            let mut first: Option<Vec<Syntax>> = None;
            for a in args {
                let mut ls = Vec::new();
                alts.push(self.expand_nested_actions_aux(base, in_quot, in_binder, a, &mut ls)?);
                match &first {
                    None => first = Some(ls),
                    Some(f) if f.len() != ls.len() => return err("Cannot lift nested action over inconsistent syntax variants.\nConsider lifting out the binding manually."),
                    _ => {}
                }
            }
            lifts.extend(first.unwrap_or_default());
            return Ok(Syntax::node(k, alts));
        }
        if self.nested_action_delimiter(k) {
            return Ok(stx.clone());
        }
        let quot = self.is_quot(stx);
        let in_antiquot = self.is_antiquot(stx) && stx.arg(1).nargs() == 0;
        if args.len() >= 2 && (k == self.k.term_if_then_else || k == self.k.term_dep_if_then_else) {
            let a1 = self.expand_nested_actions_aux(base, in_quot && !in_antiquot || quot, in_binder, &args[1], lifts)?;
            let mut args = args.clone();
            args[1] = a1;
            return Ok(Syntax::node(k, args));
        }
        if k == self.k.nested_action && !in_quot {
            if in_binder {
                return err(format!(
                    "Cannot lift nested action `{}` over a binder.\nThis error usually happens when you are trying to lift a method nested in a `fun`, `let`, or `match`-alternative, and it can often be fixed by adding a missing `do`.",
                    self.text(stx)
                ));
            }
            let arg = self.expand_nested_actions_aux(base, in_quot, in_binder, &args[1], lifts)?;
            let act = if self.is_do_elem(&arg) { arg } else { Syntax::node(self.k.do_expr, vec![arg]) };
            let id = self.m.st().names.num(base, lifts.len() as u64);
            lifts.push(self.do_let_arrow(Syntax::ident(id), act));
            return Ok(Syntax::ident(id));
        }
        let in_binder = in_binder || !in_quot && self.nested_action_forbidden_binder(stx);
        let in_quot = in_quot && !in_antiquot || quot;
        let args = args.iter().map(|a| self.expand_nested_actions_aux(base, in_quot, in_binder, a, lifts)).collect::<R<Vec<_>>>()?;
        Ok(Syntax::node(k, args))
    }

    /// Whether `stx` is a `do` element.
    fn is_do_elem(&self, stx: &Syntax) -> bool {
        let k = stx.kind();
        let kk = &self.k;
        [
            kk.do_expr, kk.do_let, kk.do_let_else, kk.do_let_rec, kk.do_let_arrow, kk.do_reassign, kk.do_reassign_arrow, kk.do_have, kk.do_if, kk.do_unless, kk.do_for,
            kk.do_match, kk.do_match_expr, kk.do_try, kk.do_break, kk.do_continue, kk.do_return, kk.do_dbg_trace, kk.do_assert, kk.do_debug_assert, kk.do_repeat, kk.do_nested, kk.do_skip,
        ]
        .contains(&k)
    }

    // Syntax.

    fn do_hole(&self) -> Syntax {
        Syntax::node(self.k.hole, vec![Syntax::atom("_")])
    }

    fn null(&self, xs: Vec<Syntax>) -> Syntax {
        Syntax::node(self.k.null, xs)
    }

    /// An identifier for the global constant `n`, whatever is in scope (as a quotation's).
    fn do_global(&mut self, n: &str) -> Syntax {
        let n = self.m.n(n);
        Syntax::of_node(Node::Ident(n, vec![Pre::Decl(n, Vec::new())]))
    }

    /// `let x ← act`.
    fn do_let_arrow(&self, x: Syntax, act: Syntax) -> Syntax {
        let decl = Syntax::node(self.k.do_id_decl, vec![x, self.null(vec![]), Syntax::atom("←"), act]);
        Syntax::node(self.k.do_let_arrow, vec![Syntax::atom("let"), self.null(vec![]), self.empty_let_config(), decl])
    }

    fn empty_let_config(&self) -> Syntax {
        Syntax::node(self.k.let_config, vec![self.null(vec![])])
    }

    /// A `doSeq` of the elements `xs`.
    fn do_seq(&self, xs: Vec<Syntax>) -> Syntax {
        let items = xs.into_iter().map(|x| Syntax::node(self.k.do_seq_item, vec![x, self.null(vec![])])).collect();
        Syntax::node(self.k.do_seq_indent, vec![self.null(items)])
    }

    /// `(e : t)`.
    fn type_ascription(&self, e: Syntax, t: Syntax) -> Syntax {
        Syntax::node(self.k.type_ascription, vec![Syntax::atom("("), e, Syntax::atom(":"), self.null(vec![t]), Syntax::atom(")")])
    }

    /// `let_mvar% ?m := c; wait_if_type_mvar% ?m; body ?m`, the expansion of `if` (and of a `do` block's `let` pattern).
    fn let_mvar_wait(&mut self, c: Syntax, body: impl FnOnce(&mut Self, Syntax) -> Syntax) -> Syntax {
        let m = self.fresh_user_name("m");
        let hole = Syntax::node(self.k.synthetic_hole, vec![Syntax::atom("?"), Syntax::ident(m)]);
        let b = body(self, hole);
        let wait = Syntax::node(self.k.wait_if_type_mvar, vec![Syntax::atom("wait_if_type_mvar%"), Syntax::atom("?"), Syntax::ident(m), Syntax::atom(";"), b]);
        Syntax::node(self.k.let_mvar, vec![Syntax::atom("let_mvar%"), Syntax::atom("?"), Syntax::ident(m), Syntax::atom(":="), c, Syntax::atom(";"), wait])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::Meta};

    #[test]
    fn zeta_scope_closure_preserves_assignment_application_boundaries() {
        let mut m = Meta::new(Store::empty(), Env::new(vec![]), Default::default());
        let prop = m.st.prop();
        let p = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let q = m.push_local_raw(Name::ANON, prop, None, BI::Default);
        let arrow = m.st.pi(Name::ANON, BI::Default, prop, prop);
        let binary = m.st.pi(Name::ANON, BI::Default, prop, arrow);
        let f = m.new_mvar(binary, MKind::Natural);
        let E::MVar(fid) = m.st.get(f) else { unreachable!() };
        let one = m.st.bvar(1);
        let body = m.st.lam(Name::ANON, BI::Default, prop, one);
        let choose_first = m.st.lam(Name::ANON, BI::Default, prop, body);
        m.assign(fid, choose_first);
        let g = m.new_mvar(arrow, MKind::Natural);
        let E::MVar(gid) = m.st.get(g) else { unreachable!() };
        let partial = m.st.app(f, p);
        m.assign(gid, partial);
        let call = m.st.app(g, q);
        let lambda = m.st.lam(Name::ANON, BI::Default, prop, p);
        let expected = m.st.app(lambda, q);
        let mut e = Elab::new(m);
        let result = e.map_let_decl_zeta(Name::ANON, prop, p, |_| Ok(call)).unwrap();
        assert_eq!(result, expected);
    }
}
