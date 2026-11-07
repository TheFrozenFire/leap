//! The hybrid core: the reference core's queries, except that top-level `whnf` runs on values, where
//! the value core is faster; reductions inside the reference's own queries stay on terms.
use super::Nbe;
use crate::core::Core;
use crate::env::{Const, Env, Kind, Store};
use crate::expr::{BI, Expr};
use crate::info::Info;
use crate::known::Known;
use crate::level::{Level, Levels};
use crate::meta::defeq::{Cfg, FunInfo};
use crate::meta::{Ctx, Delayed, FVarDecl, MKind, MVarDecl, Meta, Opts, R, Saved, Snap, Transparency};
use crate::name::Name;
use num_bigint::BigUint;

pub struct Hybrid {
    pub n: Nbe,
}

impl Hybrid {
    pub fn new(m: Meta) -> Hybrid {
        Hybrid { n: Nbe::new(m) }
    }
}

impl AsMut<Meta> for Hybrid {
    fn as_mut(&mut self) -> &mut Meta {
        &mut self.n.m
    }
}

impl Core for Hybrid {
    type Saved = Saved;
    type Snap = Snap;

    fn st(&mut self) -> &mut Store {
        &mut self.n.m.st
    }
    fn st_ref(&self) -> &Store {
        &self.n.m.st
    }
    fn env(&self) -> &Env {
        &self.n.m.env
    }
    fn info(&self) -> &Info {
        &self.n.m.info
    }
    fn info_mut(&mut self) -> &mut Info {
        &mut self.n.m.info
    }
    fn k(&self) -> &Known {
        &self.n.m.k
    }
    fn n(&mut self, s: &str) -> Name {
        Meta::n(&mut self.n.m, s)
    }
    fn fresh_name(&mut self, base: &str) -> Name {
        Meta::fresh_name(&mut self.n.m, base)
    }
    fn find(&self, n: Name) -> Option<&Const> {
        Meta::find(&self.n.m, n)
    }
    fn const_kind(&self, n: Name) -> Option<&Kind> {
        Meta::const_kind(&self.n.m, n)
    }
    fn is_hidden(&self, n: Name) -> bool {
        Meta::is_hidden(&self.n.m, n)
    }
    fn shared_begin(&mut self) -> bool {
        Meta::shared_begin(&mut self.n.m)
    }
    fn shared_end(&mut self, mark: bool) -> Option<crate::meta::Found> {
        Meta::shared_end(&mut self.n.m, mark)
    }
    fn shared_readable(&self, found: &crate::meta::Found) -> bool {
        Meta::shared_readable(&self.n.m, found)
    }
    fn is_structure_like(&self, n: Name) -> Option<(Name, u32, u32)> {
        Meta::is_structure_like(&self.n.m, n)
    }

    fn reset(&mut self) {
        self.n.reset()
    }
    fn set_hidden(&mut self, n: Option<Name>) {
        self.n.m.hidden = n;
    }
    fn set_scope(&mut self, active: &[Name], local: &[Name], erased: &[Name]) {
        Meta::set_scope(&mut self.n.m, active, local, erased)
    }
    fn opts(&self) -> &Opts {
        &self.n.m.opts
    }
    fn opts_mut(&mut self) -> &mut Opts {
        &mut self.n.m.opts
    }
    fn cfg_mut(&mut self) -> &mut Cfg {
        &mut self.n.m.cfg
    }
    fn tick(&mut self) -> bool {
        Meta::tick(&mut self.n.m)
    }
    fn qlog_start(&mut self, index: usize, target: Name) {
        Meta::qlog_start(&mut self.n.m, index, target)
    }
    fn qlog_finish(&mut self) {
        Meta::qlog_finish(&mut self.n.m)
    }

    fn lctx(&self) -> Ctx {
        self.n.m.lctx
    }
    fn set_lctx(&mut self, c: Ctx) {
        self.n.m.lctx = c;
    }
    fn fdecl(&self, x: u32) -> &FVarDecl {
        Meta::fdecl(&self.n.m, x)
    }
    fn fvar_id(&self, e: Expr) -> u32 {
        Meta::fvar_id(&self.n.m, e)
    }
    fn push_local(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI, nondep: bool) -> Expr {
        Meta::push_local(&mut self.n.m, name, ty, val, bi, nondep)
    }
    fn push_local_raw(&mut self, name: Name, ty: Expr, val: Option<Expr>, bi: BI) -> Expr {
        Meta::push_local_raw(&mut self.n.m, name, ty, val, bi)
    }
    fn ctx_fvars(&self, c: Ctx) -> Vec<u32> {
        Meta::ctx_fvars(&self.n.m, c)
    }
    fn ctx_erase(&mut self, c: Ctx, xs: &[u32]) -> Ctx {
        Meta::ctx_erase(&mut self.n.m, c, xs)
    }

    fn new_mvar(&mut self, ty: Expr, kind: MKind) -> Expr {
        Meta::new_mvar(&mut self.n.m, ty, kind)
    }
    fn new_type_mvar(&mut self) -> Expr {
        Meta::new_type_mvar(&mut self.n.m)
    }
    fn new_lmvar(&mut self) -> Level {
        Meta::new_lmvar(&mut self.n.m)
    }
    fn mdecl(&self, m: u32) -> &MVarDecl {
        Meta::mdecl(&self.n.m, m)
    }
    fn num_mvars(&self) -> usize {
        self.n.m.mvars.len()
    }
    fn assignment(&self, m: u32) -> Option<Expr> {
        self.n.m.massign.get(m as usize).copied().flatten()
    }
    fn is_assigned(&self, m: u32) -> bool {
        Meta::is_assigned(&self.n.m, m)
    }
    fn is_assignable(&self, m: u32) -> bool {
        Meta::is_assignable(&self.n.m, m)
    }
    fn delayed(&self, m: u32) -> Option<&Delayed> {
        self.n.m.dassign.get(&m)
    }
    fn assign(&mut self, m: u32, v: Expr) {
        Meta::assign(&mut self.n.m, m, v)
    }
    fn lassignment(&self, m: u32) -> Option<Level> {
        Meta::lassignment(&self.n.m, m)
    }
    fn is_lassignable(&self, m: u32) -> bool {
        Meta::is_lassignable(&self.n.m, m)
    }
    fn lassign_set(&mut self, m: u32, l: Level) {
        Meta::lassign_set(&mut self.n.m, m, l)
    }
    fn collect_mvars(&mut self, e: Expr) -> Vec<u32> {
        Meta::collect_mvars(&mut self.n.m, e)
    }
    fn new_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.n.m.depth += 1;
        let r = f(self);
        self.n.m.depth -= 1;
        r
    }
    fn enter_depth(&mut self) {
        self.n.m.depth += 1;
    }
    fn exit_depth(&mut self) {
        self.n.m.depth -= 1;
    }
    fn save(&self) -> Saved {
        Meta::save(&self.n.m)
    }
    fn restore(&mut self, s: Saved) {
        Meta::restore(&mut self.n.m, s)
    }
    fn snapshot(&self, base: &Saved) -> Snap {
        Meta::snapshot(&self.n.m, base)
    }
    fn goto(&mut self, base: &Saved, snap: &Snap) {
        Meta::goto(&mut self.n.m, base, snap)
    }
    fn process_postponed(&mut self, may_postpone: bool) -> bool {
        Meta::process_postponed(&mut self.n.m, may_postpone)
    }

    fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T {
        let old = self.n.m.transparency;
        self.n.m.transparency = t;
        let r = f(self);
        self.n.m.transparency = old;
        r
    }
    fn transparency(&self) -> Transparency {
        self.n.m.transparency
    }
    fn set_transparency(&mut self, t: Transparency) {
        self.n.m.transparency = t;
    }
    fn is_def_eq(&mut self, t: Expr, s: Expr) -> R<bool> {
        Meta::is_def_eq(&mut self.n.m, t, s)
    }
    fn full_approx_def_eq(&mut self, t: Expr, s: Expr) -> R<bool> {
        Meta::full_approx_def_eq(&mut self.n.m, t, s)
    }
    fn whnf(&mut self, e: Expr) -> Expr {
        self.n.whnf(e)
    }
    fn whnf_r(&mut self, e: Expr) -> Expr {
        self.n.whnf_r(e)
    }
    fn whnf_core(&mut self, e: Expr) -> Expr {
        Meta::whnf_core(&mut self.n.m, e)
    }
    fn whnf_forall(&mut self, e: Expr) -> Expr {
        self.n.whnf_forall(e)
    }
    fn unfold_definition(&mut self, e: Expr) -> Option<Expr> {
        Meta::unfold_definition(&mut self.n.m, e)
    }
    fn infer(&mut self, e: Expr) -> R<Expr> {
        Meta::infer(&mut self.n.m, e)
    }
    fn get_level(&mut self, ty: Expr) -> R<Level> {
        Meta::get_level(&mut self.n.m, ty)
    }
    fn is_type(&mut self, e: Expr) -> bool {
        Meta::is_type(&mut self.n.m, e)
    }
    fn is_type_correct(&mut self, e: Expr) -> bool {
        Meta::is_type_correct(&mut self.n.m, e)
    }
    fn is_class(&mut self, ty: Expr) -> Option<Name> {
        Meta::is_class(&mut self.n.m, ty)
    }
    fn fun_info(&mut self, f: Expr, nargs: usize) -> FunInfo {
        Meta::fun_info(&mut self.n.m, f, nargs)
    }
    fn instantiate_mvars(&mut self, e: Expr) -> Expr {
        Meta::instantiate_mvars(&mut self.n.m, e)
    }
    fn instantiate_level(&mut self, l: Level) -> Level {
        Meta::instantiate_level(&mut self.n.m, l)
    }
    fn normalize_level(&mut self, l: Level) -> Level {
        Meta::normalize_level(&mut self.n.m, l)
    }
    fn dec_level(&mut self, l: Level) -> Option<Level> {
        Meta::dec_level(&mut self.n.m, l)
    }
    fn instantiate_value(&mut self, n: Name, us: Levels) -> Option<Expr> {
        Meta::instantiate_value(&mut self.n.m, n, us)
    }
    fn synth_instance(&mut self, ty: Expr) -> R<Option<Expr>> {
        Meta::synth_instance(&mut self.n.m, ty)
    }

    fn mk_lambda(&mut self, xs: &[Expr], e: Expr) -> R<Expr> {
        Meta::mk_lambda(&mut self.n.m, xs, e)
    }
    fn mk_forall(&mut self, xs: &[Expr], e: Expr) -> R<Expr> {
        Meta::mk_forall(&mut self.n.m, xs, e)
    }
    fn mk_binding(&mut self, lambda: bool, xs: &[u32], e: Expr, used_only: bool) -> R<Expr> {
        Meta::mk_binding(&mut self.n.m, lambda, xs, e, used_only)
    }
    fn elim_mvar_deps(&mut self, xs: &[u32], e: Expr) -> R<Expr> {
        Meta::elim_mvar_deps(&mut self.n.m, xs, e)
    }
    fn forall_telescope(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        Meta::forall_telescope(&mut self.n.m, t)
    }
    fn forall_telescope_reducing(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        Meta::forall_telescope_reducing(&mut self.n.m, t)
    }
    fn instantiate_beta_rev(&mut self, e: Expr, args: &[Expr]) -> Expr {
        Meta::instantiate_beta_rev(&mut self.n.m, e, args)
    }
    fn consume_type_annotations(&mut self, e: Expr) -> Expr {
        Meta::consume_type_annotations(&mut self.n.m, e)
    }
    fn kabstract(&mut self, e: Expr, p: Expr) -> R<Expr> {
        Meta::kabstract(&mut self.n.m, e, p)
    }
    fn mk_nat_big(&mut self, n: BigUint) -> Expr {
        Meta::mk_nat_big(&mut self.n.m, n)
    }

    fn is_prop(&mut self, e: Expr) -> bool {
        Meta::is_prop(&mut self.n.m, e)
    }
    fn is_proof(&mut self, e: Expr) -> bool {
        Meta::is_proof(&mut self.n.m, e)
    }
    fn project_core(&mut self, e: Expr, i: u32) -> Option<Expr> {
        Meta::project_core(&mut self.n.m, e, i)
    }
    fn is_constructor_app(&mut self, e: Expr) -> Option<Name> {
        Meta::is_constructor_app(&mut self.n.m, e)
    }
    fn dt_get_match_with_extra(&mut self, trie: &crate::meta::discr::Trie, e: Expr) -> R<Vec<(u32, u32)>> {
        Meta::dt_get_match_with_extra(&mut self.n.m, trie, e)
    }
    fn dt_path(&mut self, e: Expr) -> R<Vec<crate::meta::discr::Key>> {
        Meta::dt_path(&mut self.n.m, e)
    }
}
