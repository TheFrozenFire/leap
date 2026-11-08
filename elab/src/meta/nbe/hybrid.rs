//! The hybrid core: the reference core's queries, except that a top-level `whnf` whose cost predicts the
//! value core to be faster runs on values; reductions inside the reference's own queries stay on terms.
use super::Nbe;
use crate::core::Core;
use crate::env::{Const, Env, Kind, Store};
use crate::expr::E;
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
    /// The kind of applications headed by a constant, by constant and transparency, direct-mapped
    /// and stamped with the declaration.
    heads: Vec<(u32, Transparency, u32, HeadKind)>,
}

impl Hybrid {
    pub fn new(m: Meta) -> Hybrid {
        Hybrid { n: Nbe::new(m), heads: vec![(u32::MAX, Transparency::All, 0, HeadKind::Inert); 1 << HEAD_BITS] }
    }

    /// Whether the value core is predicted to take `e` to weak head normal form in fewer
    /// instructions than the reference, from the kind of its head, its number of arguments and the
    /// transparency. The rule is fitted to per-query costs over the query logs (elab/NBE.md).
    fn by_values(&mut self, e: Expr) -> bool {
        let m = &self.n.m;
        let (h, n) = m.st.app_head(e);
        let t = m.transparency;
        let head = match m.st.get(h) {
            E::Const(c, _) => {
                let slot = ((c.0 ^ (t as u32) << 29).wrapping_mul(0x9E37_79B9) >> (32 - HEAD_BITS)) as usize;
                let decl = self.n.a.decl;
                let (k, kt, d, kind) = self.heads[slot];
                if k == c.0 && kt == t && d == decl {
                    kind
                } else {
                    let kind = match HeadKind::of_const(m, c) {
                        HeadKind::Reducible | HeadKind::Instance | HeadKind::Regular if !m.can_unfold_name(c) => HeadKind::Stuck,
                        k => k,
                    };
                    self.heads[slot] = (c.0, t, decl, kind);
                    kind
                }
            }
            E::Lam(..) | E::Let(..) | E::MData(..) => HeadKind::Redex,
            E::FVar(x) if m.fvars[x as usize].val.is_some() => HeadKind::Redex,
            E::MVar(x) if m.massign.get(x as usize).copied().flatten().is_some() => HeadKind::Redex,
            _ => return false,
        };
        match head {
            HeadKind::Stuck | HeadKind::StructRec | HeadKind::Matcher | HeadKind::Recursor => true,
            HeadKind::Redex => n >= 4 || t < Transparency::Default,
            HeadKind::Reducible => t == Transparency::Default,
            HeadKind::ClassProj => t == Transparency::Reducible,
            _ => false,
        }
    }
}

const HEAD_BITS: u32 = 12;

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
    fn set_hidden(&mut self, hidden: &[Name]) {
        self.n.m.set_hidden_names(hidden);
    }
    fn add_aux(&mut self, c: Const) {
        self.n.m.aux.push(c);
    }
    fn set_scope(&mut self, active: &[Name], local: &[(Name, u32)], erased: &[Name]) {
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
    fn qlog_start(&mut self, index: usize) {
        Meta::qlog_start(&mut self.n.m, index)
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
    fn ctx_push(&mut self, c: Ctx, x: u32) -> Ctx {
        Meta::push_node_pub(&mut self.n.m, c, x)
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
    fn assign_delayed(&mut self, m: u32, fvars: Vec<u32>, pending: u32) {
        Meta::assign_delayed(&mut self.n.m, m, fvars, pending)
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
        // Both cores answer the terms that need no step and the cached ones first, as here, before any
        // routing.
        let m = &mut self.n.m;
        if m.at_matcher || matches!(m.st.get(e), E::Pi(..) | E::Lam(..) | E::Sort(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) | E::BVar(_) | E::FVar(_) | E::MVar(_)) {
            return Meta::whnf(m, e);
        }
        let hit = if !m.st.has_mvar(e) {
            m.caches.whnf.get(&(e, m.transparency)).copied()
        } else {
            let slot = ((e.0 ^ (m.transparency as u32) << 29).wrapping_mul(0x9E37_79B9) >> (32 - crate::meta::IMV_MEMO_BITS)) as usize;
            let (k, r, ep, t) = m.whnf_memo[slot];
            (k == e.0 && t == m.transparency && ep == m.assign_epoch).then_some(Expr(r))
        };
        if let Some(r) = hit {
            return if m.tick() { r } else { e };
        }
        if self.by_values(e) { self.n.whnf(e) } else { Meta::whnf(&mut self.n.m, e) }
    }
    fn whnf_r(&mut self, e: Expr) -> Expr {
        self.with_transparency(Transparency::Reducible, |h| h.whnf(e))
    }
    fn whnf_core(&mut self, e: Expr) -> Expr {
        Meta::whnf_core(&mut self.n.m, e)
    }
    fn whnf_forall(&mut self, e: Expr) -> Expr {
        let w = self.whnf(e);
        if matches!(self.n.st.get(w), E::Pi(..)) { w } else { e }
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
    fn dt_get_match_with_extra<T: crate::meta::discr::TrieRead + ?Sized>(&mut self, trie: &T, e: Expr) -> R<Vec<(u32, u32)>> {
        Meta::dt_get_match_with_extra(&mut self.n.m, trie, e)
    }
    fn visible_module(&self, m: u32) -> bool {
        Meta::visible_module(&self.n.m, m)
    }
    fn enter_module(&mut self, module: Name) {
        Meta::enter_module(&mut self.n.m, module)
    }
    fn dt_path(&mut self, e: Expr) -> R<Vec<crate::meta::discr::Key>> {
        Meta::dt_path(&mut self.n.m, e)
    }
}

/// What the hybrid knows of a `whnf` query before it runs: the kind of the term's head, its number
/// of arguments, and whether the reference's cache already holds the answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WhnfFeatures {
    pub head: HeadKind,
    pub nargs: u32,
    pub mvar: bool,
    pub cached: bool,
    pub transparency: Transparency,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HeadKind {
    /// No step reduces the term: a sort, binder, literal, unassigned metavariable or a local
    /// without a value.
    Inert,
    /// A beta redex or `let`, an assigned metavariable or a local with a value.
    Redex,
    Matcher,
    Recursor,
    /// A structurally recursive definition (smart unfolding).
    StructRec,
    /// A class projection function.
    ClassProj,
    /// A `Nat` operation on literals.
    NatOp,
    /// Another definition, by reducibility.
    Reducible,
    Instance,
    Regular,
    /// A constant that does not unfold at this transparency (a constructor, inductive, axiom, or
    /// irreducible definition).
    Stuck,
    Proj,
}

impl WhnfFeatures {
    pub fn of(m: &Meta, e: Expr) -> WhnfFeatures {
        let (head, nargs) = HeadKind::of(m, e);
        let mvar = m.st.has_mvar(e);
        let cached = !mvar && m.caches.whnf.contains_key(&(e, m.transparency));
        WhnfFeatures { head, nargs, mvar, cached, transparency: m.transparency }
    }
}

impl HeadKind {
    /// The kind of `e`'s head and its number of arguments.
    pub fn of(m: &Meta, e: Expr) -> (HeadKind, u32) {
        let (h, n) = m.st.app_head(e);
        let head = match m.st.get(h) {
            E::Const(c, _) => match HeadKind::of_const(m, c) {
                HeadKind::Reducible | HeadKind::Instance | HeadKind::Regular if !m.can_unfold_name(c) => HeadKind::Stuck,
                k => k,
            },
            E::Lam(..) | E::Let(..) | E::MData(..) => HeadKind::Redex,
            E::FVar(x) if m.fvars[x as usize].val.is_some() => HeadKind::Redex,
            E::MVar(x) if m.massign.get(x as usize).copied().flatten().is_some() => HeadKind::Redex,
            E::Proj(..) => HeadKind::Proj,
            _ => HeadKind::Inert,
        };
        (head, n)
    }

    /// The kind of an application of `c`, at a transparency that unfolds it if it is a definition.
    fn of_const(m: &Meta, c: Name) -> HeadKind {
        if m.info.matchers.contains_key(&c) {
            HeadKind::Matcher
        } else if m.info.structural_rec.contains_key(&c) {
            HeadKind::StructRec
        } else if m.info.projections.get(&c).is_some_and(|p| p.from_class) {
            HeadKind::ClassProj
        } else if m.st.names.prefix(c) == m.k.nat {
            HeadKind::NatOp
        } else {
            match m.aux_const(c).or_else(|| m.env.get(c)).map(|ci| &ci.kind) {
                Some(Kind::Rec { .. } | Kind::Quot(_)) => HeadKind::Recursor,
                Some(Kind::Def { .. }) => match m.info.red(c) {
                    crate::info::Red::Reducible => HeadKind::Reducible,
                    crate::info::Red::InstanceReducible => HeadKind::Instance,
                    _ => HeadKind::Regular,
                },
                _ => HeadKind::Stuck,
            }
        }
    }
}
