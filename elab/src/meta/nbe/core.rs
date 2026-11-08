//! The value core as the elaborator's `Core`: its queries and instance synthesis, and the
//! reference core's state and helpers for everything else.
use super::{Nbe, V};
use crate::core::Core;
use crate::env::{Const, Env, Kind, Store};
use crate::expr::{BI, E, Expr};
use crate::info::Info;
use crate::known::Known;
use crate::level::{Level, Levels};
use crate::meta::defeq::{Cfg, FunInfo};
use crate::meta::infer::LB3;
use crate::meta::{Ctx, Ex, Delayed, FVarDecl, MKind, MVarDecl, Meta, Opts, R, Saved, Snap, Transparency};
use crate::name::Name;
use num_bigint::BigUint;

impl Core for Nbe {
    type Saved = Saved;
    type Snap = Snap;

    fn st(&mut self) -> &mut Store {
        &mut self.st
    }
    fn st_ref(&self) -> &Store {
        &self.st
    }
    fn env(&self) -> &Env {
        &self.env
    }
    fn info(&self) -> &Info {
        &self.info
    }
    fn info_mut(&mut self) -> &mut Info {
        &mut self.info
    }
    fn k(&self) -> &Known {
        &self.k
    }
    fn n(&mut self, s: &str) -> Name {
        Meta::n(&mut self.m, s)
    }
    fn fresh_name(&mut self, base: &str) -> Name {
        Meta::fresh_name(&mut self.m, base)
    }
    fn find(&self, n: Name) -> Option<&Const> {
        Meta::find(&self.m, n)
    }
    fn const_kind(&self, n: Name) -> Option<&Kind> {
        Meta::const_kind(&self.m, n)
    }
    fn is_hidden(&self, n: Name) -> bool {
        Meta::is_hidden(&self.m, n)
    }
    fn shared_begin(&mut self) -> bool {
        Meta::shared_begin(&mut self.m)
    }
    fn shared_end(&mut self, mark: bool) -> Option<crate::meta::Found> {
        Meta::shared_end(&mut self.m, mark)
    }
    fn shared_readable(&self, found: &crate::meta::Found) -> bool {
        Meta::shared_readable(&self.m, found)
    }
    fn is_structure_like(&self, n: Name) -> Option<(Name, u32, u32)> {
        Meta::is_structure_like(&self.m, n)
    }

    fn reset(&mut self) {
        Nbe::reset(self)
    }
    fn set_hidden(&mut self, hidden: &[Name]) {
        self.set_hidden_names(hidden);
    }
    fn add_aux(&mut self, c: Const) {
        self.m.aux.push(c);
    }
    fn set_scope(&mut self, active: &[Name], local: &[(Name, u32)], erased: &[Name]) {
        Meta::set_scope(&mut self.m, active, local, erased)
    }
    fn opts(&self) -> &Opts {
        &self.opts
    }
    fn opts_mut(&mut self) -> &mut Opts {
        &mut self.opts
    }
    fn cfg_mut(&mut self) -> &mut Cfg {
        &mut self.cfg
    }
    fn tick(&mut self) -> bool {
        Meta::tick(&mut self.m)
    }
    fn qlog_start(&mut self, index: usize) {
        Meta::qlog_start(&mut self.m, index)
    }
    fn qlog_finish(&mut self) {
        Meta::qlog_finish(&mut self.m)
    }

    fn lctx(&self) -> Ctx {
        self.lctx
    }
    fn set_lctx(&mut self, c: Ctx) {
        self.lctx = c;
    }
    fn fdecl(&self, x: u32) -> &FVarDecl {
        Meta::fdecl(&self.m, x)
    }
    fn fvar_id(&self, e: Expr) -> u32 {
        Meta::fvar_id(&self.m, e)
    }
    fn push_local(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool) -> Expr {
        Meta::push_local(&mut self.m, name, ty, val, bi, nondep)
    }
    fn push_local_raw(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI) -> Expr {
        Meta::push_local_raw(&mut self.m, name, ty, val, bi)
    }
    fn ctx_fvars(&self, c: Ctx) -> Vec<u32> {
        Meta::ctx_fvars(&self.m, c)
    }
    fn ctx_erase(&mut self, c: Ctx, xs: &[u32]) -> Ctx {
        Meta::ctx_erase(&mut self.m, c, xs)
    }
    fn ctx_push(&mut self, c: Ctx, x: u32) -> Ctx {
        Meta::push_node_pub(&mut self.m, c, x)
    }

    fn new_mvar(&mut self, ty: Expr, kind: MKind) -> Expr {
        Meta::new_mvar(&mut self.m, ty, kind)
    }
    fn new_type_mvar(&mut self) -> Expr {
        Meta::new_type_mvar(&mut self.m)
    }
    fn new_lmvar(&mut self) -> Level {
        Meta::new_lmvar(&mut self.m)
    }
    fn mdecl(&self, m: u32) -> &MVarDecl {
        Meta::mdecl(&self.m, m)
    }
    fn num_mvars(&self) -> usize {
        self.mvars.len()
    }
    fn assignment(&self, m: u32) -> Option<Expr> {
        self.massign.get(m as usize).copied().flatten()
    }
    fn is_assigned(&self, m: u32) -> bool {
        Meta::is_assigned(&self.m, m)
    }
    fn is_assignable(&self, m: u32) -> bool {
        Meta::is_assignable(&self.m, m)
    }
    fn delayed(&self, m: u32) -> Option<&Delayed> {
        self.dassign.get(&m)
    }
    fn assign_delayed(&mut self, m: u32, fvars: Vec<u32>, pending: u32) {
        Meta::assign_delayed(&mut self.m, m, fvars, pending)
    }
    fn assign(&mut self, m: u32, v: Expr) {
        Meta::assign(&mut self.m, m, v)
    }
    fn lassignment(&self, m: u32) -> Option<Level> {
        Meta::lassignment(&self.m, m)
    }
    fn is_lassignable(&self, m: u32) -> bool {
        Meta::is_lassignable(&self.m, m)
    }
    fn lassign_set(&mut self, m: u32, l: Level) {
        Meta::lassign_set(&mut self.m, m, l)
    }
    fn collect_mvars(&mut self, e: Expr) -> Vec<u32> {
        Meta::collect_mvars(&mut self.m, e)
    }
    fn new_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        Nbe::new_depth(self, f)
    }
    fn enter_depth(&mut self) {
        self.depth += 1;
    }
    fn exit_depth(&mut self) {
        self.depth -= 1;
    }
    fn save(&self) -> Saved {
        Meta::save(&self.m)
    }
    fn restore(&mut self, s: Saved) {
        Meta::restore(&mut self.m, s)
    }
    fn snapshot(&self, base: &Saved) -> Snap {
        Meta::snapshot(&self.m, base)
    }
    fn goto(&mut self, base: &Saved, snap: &Snap) {
        Meta::goto(&mut self.m, base, snap)
    }
    fn process_postponed(&mut self, may_postpone: bool) -> bool {
        Meta::process_postponed(&mut self.m, may_postpone)
    }

    fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T {
        Nbe::with_transparency(self, t, f)
    }
    fn transparency(&self) -> Transparency {
        self.transparency
    }
    fn set_transparency(&mut self, t: Transparency) {
        self.transparency = t;
    }
    fn is_def_eq(&mut self, t: Expr, s: Expr) -> R<bool> {
        Nbe::is_def_eq(self, t, s)
    }
    fn full_approx_def_eq(&mut self, t: Expr, s: Expr) -> R<bool> {
        Nbe::full_approx_def_eq(self, t, s)
    }
    fn whnf(&mut self, e: Expr) -> Expr {
        Nbe::whnf(self, e)
    }
    fn whnf_r(&mut self, e: Expr) -> Expr {
        Nbe::whnf_r(self, e)
    }
    fn whnf_core(&mut self, e: Expr) -> Expr {
        Nbe::whnf_core(self, e)
    }
    fn whnf_forall(&mut self, e: Expr) -> Expr {
        Nbe::whnf_forall(self, e)
    }
    fn unfold_definition(&mut self, e: Expr) -> Option<Expr> {
        Nbe::unfold_definition(self, e)
    }
    fn infer(&mut self, e: Expr) -> R<Expr> {
        Nbe::infer(self, e)
    }
    fn get_level(&mut self, ty: Expr) -> R<Level> {
        Nbe::get_level(self, ty)
    }
    fn is_type(&mut self, e: Expr) -> bool {
        Nbe::is_type(self, e)
    }
    fn is_type_correct(&mut self, e: Expr) -> bool {
        Nbe::is_type_correct(self, e)
    }
    fn is_class(&mut self, ty: Expr) -> Option<Name> {
        Meta::is_class(&mut self.m, ty)
    }
    fn fun_info(&mut self, f: Expr, nargs: usize) -> FunInfo {
        Meta::fun_info(&mut self.m, f, nargs)
    }
    fn instantiate_mvars(&mut self, e: Expr) -> Expr {
        Meta::instantiate_mvars(&mut self.m, e)
    }
    fn instantiate_level(&mut self, l: Level) -> Level {
        Meta::instantiate_level(&mut self.m, l)
    }
    fn normalize_level(&mut self, l: Level) -> Level {
        Meta::normalize_level(&mut self.m, l)
    }
    fn dec_level(&mut self, l: Level) -> Option<Level> {
        Meta::dec_level(&mut self.m, l)
    }
    fn instantiate_value(&mut self, n: Name, us: Levels) -> Option<Expr> {
        Meta::instantiate_value(&mut self.m, n, us)
    }
    fn synth_instance(&mut self, ty: Expr) -> R<Option<Expr>> {
        Nbe::synth_instance(self, ty)
    }

    fn mk_lambda(&mut self, xs: &[Expr], e: Expr) -> R<Expr> {
        Meta::mk_lambda(&mut self.m, xs, e)
    }
    fn mk_forall(&mut self, xs: &[Expr], e: Expr) -> R<Expr> {
        Meta::mk_forall(&mut self.m, xs, e)
    }
    fn mk_binding(&mut self, lambda: bool, xs: &[u32], e: Expr, used_only: bool) -> R<Expr> {
        Meta::mk_binding(&mut self.m, lambda, xs, e, used_only)
    }
    fn elim_mvar_deps(&mut self, xs: &[u32], e: Expr) -> R<Expr> {
        Meta::elim_mvar_deps(&mut self.m, xs, e)
    }
    fn forall_telescope(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        Meta::forall_telescope(&mut self.m, t)
    }
    fn forall_telescope_reducing(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        Meta::forall_telescope_reducing(&mut self.m, t)
    }
    fn instantiate_beta_rev(&mut self, e: Expr, args: &[Expr]) -> Expr {
        Meta::instantiate_beta_rev(&mut self.m, e, args)
    }
    fn consume_type_annotations(&mut self, e: Expr) -> Expr {
        Meta::consume_type_annotations(&mut self.m, e)
    }
    fn kabstract(&mut self, e: Expr, p: Expr) -> R<Expr> {
        Meta::kabstract(&mut self.m, e, p)
    }
    fn mk_nat_big(&mut self, n: BigUint) -> Expr {
        Meta::mk_nat_big(&mut self.m, n)
    }

    fn is_prop(&mut self, e: Expr) -> bool {
        Nbe::is_prop(self, e)
    }
    fn is_proof(&mut self, e: Expr) -> bool {
        Nbe::is_proof(self, e)
    }
    fn project_core(&mut self, e: Expr, i: u32) -> Option<Expr> {
        Meta::project_core(&mut self.m, e, i)
    }
    fn is_constructor_app(&mut self, e: Expr) -> Option<Name> {
        Meta::is_constructor_app(&mut self.m, e)
    }
    fn dt_get_match_with_extra<T: crate::meta::discr::TrieRead + ?Sized>(&mut self, trie: &T, e: Expr) -> R<Vec<(u32, u32)>> {
        Meta::dt_get_match_with_extra(&mut self.m, trie, e)
    }
    fn visible_module(&self, m: u32) -> bool {
        Meta::visible_module(&self.m, m)
    }
    fn enter_module(&mut self, module: Name) {
        Meta::enter_module(&mut self.m, module)
    }
    fn dt_path(&mut self, e: Expr) -> R<Vec<crate::meta::discr::Key>> {
        Meta::dt_path(&mut self.m, e)
    }
}

/// The queries' entry points.
impl Nbe {
    pub fn is_def_eq(&mut self, t: Expr, s: Expr) -> R<bool> {
        self.v_is_def_eq_top(t, s)
    }
    pub fn full_approx_def_eq(&mut self, t: Expr, s: Expr) -> R<bool> {
        let old = self.cfg;
        self.cfg.fo_approx = true;
        self.cfg.ctx_approx = true;
        self.cfg.quasi_pattern_approx = true;
        let r = self.is_def_eq(t, s);
        self.cfg = old;
        r
    }
    pub fn infer(&mut self, e: Expr) -> R<Expr> {
        self.v_infer_top(e)
    }
    pub fn whnf(&mut self, e: Expr) -> Expr {
        match self.st.get(e) {
            E::Pi(..) | E::Lam(..) | E::Sort(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) | E::BVar(_) => return e,
            E::FVar(x) => match self.fvars[x as usize].val {
                Some(v) if !self.fvars[x as usize].nondep => return self.whnf(v),
                _ => return e,
            },
            E::MVar(m) => match Meta::assignment(&self.m, m) {
                Some(v) => return self.whnf(v),
                None => return e,
            },
            _ => {}
        }
        if !self.tick() {
            return e;
        }
        // Results for terms with metavariables hold while no assignment changes. Match reduction's
        // unfolding predicate bypasses the caches, which are by transparency.
        let use_cache = !self.st.has_mvar(e);
        let slot = ((e.0 ^ (self.transparency as u32) << 29).wrapping_mul(0x9E37_79B9) >> (32 - crate::meta::IMV_MEMO_BITS)) as usize;
        if !self.at_matcher {
            if use_cache {
                if let Some(&r) = self.caches.whnf.get(&(e, self.transparency)) {
                    return r;
                }
            } else {
                let (k, r, ep, t) = self.m.whnf_memo[slot];
                if k == e.0 && t == self.m.transparency && ep == self.m.assign_epoch {
                    return Expr(r);
                }
            }
        }
        // A head that no step reduces.
        let v = V::ex(e);
        if !self.v_head_redex(v) {
            let h = self.hview(v);
            if !self.v_may_whnf(h) {
                if !self.at_matcher {
                    if use_cache {
                        self.m.caches.whnf.insert((e, self.m.transparency), e);
                    } else {
                        self.m.whnf_memo[slot] = (e.0, e.0, self.m.assign_epoch, self.m.transparency);
                    }
                }
                return e;
            }
        }
        if self.at_matcher {
            return self.v_scope(|m| {
                let v = m.v_whnf(V::ex(e));
                m.quote(v)
            });
        }
        let r = self.v_scope(|m| {
            let v = m.v_whnf(V::ex(e));
            m.quote(v)
        });
        if !use_cache {
            self.m.whnf_memo[slot] = (e.0, r.0, self.m.assign_epoch, self.m.transparency);
        }
        r
    }
    pub fn whnf_at(&mut self, t: Transparency, e: Expr) -> Expr {
        self.with_transparency(t, |m| m.whnf(e))
    }
    pub fn whnf_r(&mut self, e: Expr) -> Expr {
        self.whnf_at(Transparency::Reducible, e)
    }
    pub fn whnf_d(&mut self, e: Expr) -> Expr {
        self.whnf_at(Transparency::Default, e)
    }
    pub fn whnf_forall(&mut self, e: Expr) -> Expr {
        let w = self.whnf(e);
        if matches!(self.st.get(w), E::Pi(..)) { w } else { e }
    }
    pub fn whnf_core(&mut self, e: Expr) -> Expr {
        self.v_scope(|m| {
            let v = m.v_whnf_core(V::ex(e));
            m.quote(v)
        })
    }
    pub fn unfold_definition(&mut self, e: Expr) -> Option<Expr> {
        self.v_scope(|m| {
            let v = m.v_unfold(V::ex(e))?;
            Some(m.quote(v))
        })
    }
    pub fn check(&mut self, e: Expr) -> R<()> {
        self.v_check(e)
    }
    pub fn is_type_correct(&mut self, e: Expr) -> bool {
        self.check(e).is_ok()
    }
    pub fn get_level(&mut self, ty: Expr) -> R<Level> {
        let tt = self.infer(ty)?;
        let tt = self.whnf_d(tt);
        match self.st.get(tt) {
            E::Sort(l) => Ok(l),
            E::MVar(m) if self.is_assignable(m) && self.mvars[m as usize].kind != MKind::SyntheticOpaque => {
                let l = self.new_lmvar();
                let s = self.st.sort(l);
                self.assign(m, s);
                Ok(l)
            }
            _ => Err(Ex::Error("type expected".into())),
        }
    }
    pub fn is_type(&mut self, e: Expr) -> bool {
        let Ok(t) = self.infer(e) else { return false };
        let t = self.whnf_d(t);
        matches!(self.st.get(t), E::Sort(_))
    }
    pub fn is_prop(&mut self, e: Expr) -> bool {
        match self.is_prop_quick(e) {
            LB3::True => return true,
            LB3::False => return false,
            LB3::Undef => {}
        }
        let Ok(t) = self.infer(e) else { return false };
        let t = self.whnf_d(t);
        match self.st.get(t) {
            E::Sort(l) => self.is_always_zero(l),
            _ => false,
        }
    }
    pub fn is_proof(&mut self, e: Expr) -> bool {
        match self.is_proof_quick(e) {
            LB3::True => return true,
            LB3::False => return false,
            LB3::Undef => {}
        }
        let Ok(t) = self.infer(e) else { return false };
        self.is_prop(t)
    }
}
