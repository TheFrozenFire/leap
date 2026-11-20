//! The simplifier (Lean's `Meta.Tactic.Simp`): rewriting with simp sets, congruence and
//! discharging, over any core.
//!
//! `simp e` returns `e'` and a proof of `e = e'` (none when they are definitionally equal by
//! reduction or `rfl` lemmas). As in Lean, a term is first given to the `pre` procedures (rewriting
//! with `↓` lemmas and pre simprocs), then reduced (beta, projections, matchers, `let`, unfolding),
//! then its parts are simplified (congruence), then the `post` procedures run (rewriting with
//! lemmas and post simprocs), and the result is simplified again until nothing changes.
use super::Elab;
use crate::syntax::Syntax;
use crate::core::Core;
use crate::expr::{BI, E, Expr};
use crate::level::{Level, Levels};
use crate::meta::discr::Trie;
use crate::meta::{R, Transparency as T, err};
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};

/// A simplification result: the new term and a proof of `e = expr`, if not by reflexivity.
#[derive(Clone, Copy, Debug)]
pub struct SRes {
    pub expr: Expr,
    pub proof: Option<Expr>,
}

impl SRes {
    pub fn same(e: Expr) -> SRes {
        SRes { expr: e, proof: None }
    }
}

/// `simpHaveTelescopeAux`'s result (Lean's `SimpHaveResult`): the simplified term and the original one in
/// `(fun x => b) v` form, their type, the simplified term in `have` form, and the proof `init = expr`.
struct HaveRes {
    expr: Expr,
    ty: Expr,
    init: Expr,
    result: Expr,
    proof: Expr,
    modified: bool,
}

pub(crate) enum Step {
    Done(SRes),
    Visit(SRes),
    Continue(Option<SRes>),
}

#[derive(Clone, Copy)]
pub struct SimpCfg {
    pub max_steps: u32,
    pub single_pass: bool,
    pub max_discharge_depth: u32,
    pub dsimp: bool,
    pub instances: bool,
    pub fail_if_unchanged: bool,
    pub zeta_delta: bool,
    pub zeta_unused: bool,
    /// Lean's `Simp.neutralConfig`: no reduction steps (`iota` off as well).
    pub neutral: bool,
    /// Matcher and recursor applications reduced or rewritten by their equations (`simpMatch`).
    pub iota: bool,
    /// The hypotheses of an implication, and binders that are proofs, become local theorems for
    /// what is under them (`withNewLemmas`).
    pub contextual: bool,
    /// Definitions to unfold are unfolded also when partially applied.
    pub unfold_partial_app: bool,
    /// Unfold recursive definitions and matches that reduce on their discriminants.
    pub auto_unfold: bool,
    /// Closed propositions are decided (`simpUsingDecide`).
    pub decide: bool,
    /// Linear arithmetic normalization (`simpArith`).
    pub arith: bool,
    /// A `rfl` theorem's rewrite leaves its proof implicit (`implicitDefEqProofs`).
    pub implicit_def_eq_proofs: bool,
    /// Congruence through the `f.congr_simp` theorems, realized when missing (`congrConsts`).
    pub congr_consts: bool,
}

impl Default for SimpCfg {
    fn default() -> Self {
        SimpCfg {
            max_steps: 100_000,
            single_pass: false,
            max_discharge_depth: 2,
            dsimp: true,
            instances: false,
            fail_if_unchanged: true,
            zeta_delta: false,
            zeta_unused: true,
            neutral: false,
            iota: true,
            contextual: false,
            unfold_partial_app: false,
            auto_unfold: false,
            decide: false,
            arith: false,
            implicit_def_eq_proofs: true,
            congr_consts: true,
        }
    }
}

impl SimpCfg {
    pub fn neutral() -> Self {
        Self { neutral: true, iota: false, zeta_unused: false, ..Default::default() }
    }
}

/// The steps of `norm_cast`'s `derive` that use their own `post` method and no `pre` method.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NormCastStep {
    /// Numerals `(n : α)` become `((n : ℕ) : α)`.
    Numerals,
    /// Casts move up by the `up` set (hypotheses discharging side conditions) and the splitting
    /// procedure.
    Up,
}

/// Lean's `Meta.unfold` and `zetaDeltaTarget`: with an unfold equation, simp's `pre` method
/// rewrites an occurrence by it, the result (with a matcher application reduced) final; otherwise
/// the whole term is transformed at once.
#[derive(Clone, Copy)]
pub enum UnfoldPre {
    EqDef { decl: Name, eq_def: Name, arity: usize },
    /// `deltaExpand`: every occurrence, applied or not, the result revisited; no proof.
    Delta(Name),
    /// `zetaDeltaFVars`: every occurrence of the `let` variable; no proof.
    Local(u32),
    /// `split`'s `simpMatchCore`: an application of the matcher reduced, or else rewritten by its equation.
    Match { matcher: Name, eqn: Name, arity: usize },
}

/// The proof of a local theorem: a constant (instantiated with fresh universe levels at each
/// use) or a term.
/// A theorem a constant gives: its proof, keys, and whether it is a permutation.
pub type ConstThm = (LocalProof, Vec<crate::meta::discr::Key>, bool);

/// The local theorems a list of declarations (name, `←`, post, priority) gives a context without local theorems: the
/// constants' theorems they were made of (`simp_const_thms` entries) and the auxiliary lemmas of their preprocessed
/// forms in the context (`private`) they were made in, to check that those still hold.
pub struct LocalBlock {
    consts: Vec<std::rc::Rc<Vec<ConstThm>>>,
    aux: Vec<Name>,
    private: bool,
    local: Vec<LocalThm>,
    pre: Trie,
    post: Trie,
}

#[derive(Clone, Copy)]
pub enum LocalProof {
    Const(Name),
    /// The `i`-th equation `preprocess` makes of a constant (reversed when the flag is set).
    ConstPre(Name, u32, bool),
    /// The equation theorem `f.eq_1 : ∀ xs, f xs = body` of a non-recursive definition.
    Eqn1(Name),
    /// A term over the universe parameters given (`SimpTheorem.levelParams`), instantiated with fresh
    /// universe levels at each use.
    Term(Expr, Levels),
}

/// A theorem given to `simp` as an argument or hypothesis.
/// Lean's default simp theorem priority (`eval_prio default`).
pub(crate) const DEFAULT_PRIO: u32 = 1000;

#[derive(Clone)]
pub struct LocalThm {
    pub proof: LocalProof,
    pub perm: bool,
    pub rfl: bool,
    /// What it came from (Lean's `SimpTheorem.origin`): its identity in the statistics and for erasure.
    pub origin: super::simp_stats::Origin,
    /// The discrimination tree path of the left side.
    pub keys: Vec<crate::meta::discr::Key>,
    /// Its priority among the candidates of a rewrite.
    pub prio: u32,
}

/// What `simp` rewrites with, and its state during one call.
pub struct SimpCtx {
    /// Simp sets, in order (`@[simp]` first unless `only`).
    pub sets: Vec<Name>,
    /// The erased origins by key: declarations (both directions) and the other origins but hypotheses.
    pub erased: FxHashSet<Name>,
    /// The erased hypotheses (`.fvar` origins).
    pub erased_fvars: FxHashSet<u32>,
    /// Theorems of the simp sets erased in one direction: a declaration given as an argument erases
    /// its use in the other direction (Lean's `eraseFwdIfBwd`), so that `simp [← c]` cannot loop
    /// against `@[simp] c`.
    pub erased_dir: FxHashSet<(Name, bool)>,
    /// Declarations to unfold.
    pub unfold: FxHashSet<Name>,
    /// `let` variables to unfold (`addLetDeclToUnfold`).
    pub unfold_fvars: FxHashSet<u32>,
    pub local: Vec<LocalThm>,
    pub local_pre: Trie,
    pub local_post: Trie,
    pub cfg: SimpCfg,
    /// Whether the default simprocs run.
    pub simprocs: bool,
    /// The simprocs given as arguments, which run when the default ones do not.
    pub listed_simprocs: FxHashSet<Name>,
    /// The phases (`post`) the run's simproc sets and arguments give the native `reduceIte`, `reduceDIte` and
    /// `reduceCtorEq`; a run without them gives each its builtin phase.
    pub native_phases: FxHashSet<(Name, bool)>,
    pub erased_simprocs: FxHashSet<Name>,
    pub unfold_pre: Option<UnfoldPre>,
    /// A step of `norm_cast`'s `derive`, whose `post` method replaces simp's rewriting.
    pub norm_cast: Option<NormCastStep>,
    /// `ac_rfl`'s `rewriteUnnormalized`, whose `post` method normalizes operator applications.
    pub ac: bool,
    /// The let-variables the arguments' theorems are indexed through (`toZetaDeltaSet`).
    pub index_zeta_set: FxHashSet<u32>,
    /// The application, binder or congruence target whose parts simp visits (`Simp.Context.parent?`).
    pub parent: Option<Expr>,
    /// The only simproc that runs, when set.
    pub simproc_only: Option<&'static str>,
    /// The tactic of `(disch := tac)`, which discharges side conditions instead of simp.
    pub disch: Option<Syntax>,
    /// `SplitIf.discharge?` with the hypotheses it uses, and whether it discharges `True` too (`split_ifs`'s).
    pub split_disch: Option<(Vec<u32>, bool)>,
    /// Whether simplifying a goal's target to `True` or a hypothesis to `False` closes the goal (`mayCloseGoal`).
    pub may_close_goal: bool,
    /// The discharger of Lean code that calls `Simp.main` (`lean_meta`), which replaces the default one.
    pub lean_disch: Option<super::lean_meta::LeanDisch>,
    /// The context of the `mainCore` call the run stands for, where its Lean simprocs and discharger run; none for a
    /// native simp tactic's run.
    pub lean_env: Option<super::lean_meta::LeanEnv>,
    /// For a native simp tactic's run, its theorems as Lean's `SimpTheoremsArray`, made when Lean code it calls
    /// back first needs them (`Simp.Context.simpTheorems`).
    pub lean_thms: Option<super::lean_meta::LeanThms>,
    /// The simprocs of Lean code that calls `Simp.main` that leap-elab does not implement, run from IR after
    /// the native ones; `lean_simproc_pre`/`post` index them by their keys.
    pub lean_simprocs: Vec<super::lean_meta::LeanSimproc>,
    pub lean_simproc_pre: Trie,
    pub lean_simproc_post: Trie,
    /// `WF.preprocess`'s dsimprocs `paramMatcher`, `paramProj` and `paramLet` on `wfParam` markers.
    pub wf_param: bool,
    /// Whether the `@[congr]` theorems apply (Lean's `Simp.Context.congrTheorems`, empty in `WF.preprocess`).
    pub user_congr: bool,
    pub(crate) discharge_depth: u32,
    /// Simp's cache, keyed as Lean's `SExprMap` is, by `Expr.eqv` (up to binder names and annotations): the terms
    /// with their binders anonymous and default (`alpha_keys`).
    cache: FxHashMap<Expr, SRes>,
    /// `Simp.State.dsimpCache`: structural transformation results shared by this simp run.
    dsimp_cache: FxHashMap<Expr, Expr>,
    /// Each term's key in `cache`.
    alpha_keys: FxHashMap<Expr, Expr>,
    steps: u32,
    /// The run's statistics (Lean's `Simp.State.usedTheorems` and `diag`), handed in and out by the entry points.
    pub stats: super::simp_stats::SimpStats,
}

impl SimpCtx {
    pub fn add_lean_simproc(&mut self, sp: super::lean_meta::LeanSimproc) {
        let i = self.lean_simprocs.len() as u32;
        if sp.post { self.lean_simproc_post.insert(&sp.keys, i) } else { self.lean_simproc_pre.insert(&sp.keys, i) }
        self.lean_simprocs.push(sp);
    }

    pub fn new(sets: Vec<Name>, cfg: SimpCfg) -> SimpCtx {
        SimpCtx {
            sets,
            erased: FxHashSet::default(),
            erased_fvars: FxHashSet::default(),
            erased_dir: FxHashSet::default(),
            unfold: FxHashSet::default(),
            unfold_fvars: FxHashSet::default(),
            local: Vec::new(),
            local_pre: Trie::new(),
            local_post: Trie::new(),
            cfg,
            simprocs: true,
            listed_simprocs: FxHashSet::default(),
            native_phases: FxHashSet::default(),
            erased_simprocs: FxHashSet::default(),
            unfold_pre: None,
            norm_cast: None,
            ac: false,
            index_zeta_set: FxHashSet::default(),
            parent: None,
            simproc_only: None,
            disch: None,
            split_disch: None,
            may_close_goal: true,
            lean_disch: None,
            lean_env: None,
            lean_thms: None,
            lean_simprocs: Vec::new(),
            lean_simproc_pre: Trie::new(),
            lean_simproc_post: Trie::new(),
            wf_param: false,
            user_congr: true,
            discharge_depth: 0,
            cache: FxHashMap::default(),
            dsimp_cache: FxHashMap::default(),
            alpha_keys: FxHashMap::default(),
            steps: 0,
            stats: Default::default(),
        }
    }
}

impl<C: Core> Elab<C> {
    // Proof terms.

    fn eq_parts(&mut self, t: Expr) -> Option<(Expr, Expr, Expr, crate::level::Levels)> {
        let t = self.m.whnf_r(t);
        let (f, args) = self.m.st_ref().app_args(t);
        let E::Const(c, us) = self.m.st_ref().get(f) else { return None };
        (c == self.m.k().eq && args.len() == 3).then(|| (args[0], args[1], args[2], us))
    }
    pub(super) fn mk_const_app(&mut self, n: &str, us: &[Level], args: &[Expr]) -> Expr {
        let c = self.m.n(n);
        let c = self.m.st().cnst(c, us);
        self.m.st().apps(c, args)
    }
    fn mk_refl(&mut self, e: Expr) -> R<Expr> {
        let t = self.m.infer(e)?;
        let u = self.m.get_level(t)?;
        Ok(self.mk_const_app("Eq.refl", &[u], &[t, e]))
    }
    pub(super) fn get_proof(&mut self, r: SRes) -> R<Expr> {
        match r.proof {
            Some(p) => Ok(p),
            None => self.mk_refl(r.expr),
        }
    }
    /// Lean's `mkOfEqTrue`: `h` of `eq_true h`, else `of_eq_true h` at the left-hand side of `h`'s type.
    fn mk_of_eq_true(&mut self, h: Expr) -> R<Expr> {
        let (f, args) = self.m.st_ref().app_args(h);
        if args.len() == 2 && matches!(self.m.st_ref().get(f), E::Const(n, _) if self.m.st_ref().names.display(n) == "eq_true") {
            return Ok(args[1]);
        }
        let ht = self.m.infer(h)?;
        let ht = self.m.instantiate_mvars(ht);
        let Some((_, p, _, _)) = self.eq_parts(ht) else { return err("of_eq_true: equality expected") };
        Ok(self.mk_const_app("of_eq_true", &[], &[p, h]))
    }
    pub(super) fn mk_eq_trans(&mut self, p1: Expr, p2: Expr) -> R<Expr> {
        let t1 = self.m.infer(p1)?;
        let t2 = self.m.infer(p2)?;
        let (Some((a, x, y, us)), Some((_, _, z, _))) = (self.eq_parts(t1), self.eq_parts(t2)) else { return err("Eq.trans: equalities expected") };
        let us = self.m.st_ref().lv.list_get(us).to_vec();
        Ok(self.mk_const_app("Eq.trans", &us, &[a, x, y, z, p1, p2]))
    }
    /// `r₁` then `r₂` (`Result.mkEqTrans`).
    pub(super) fn trans(&mut self, r1: SRes, r2: SRes) -> R<SRes> {
        let proof = match (r1.proof, r2.proof) {
            (None, p) => p,
            (Some(p), None) => Some(p),
            (Some(p), Some(q)) => Some(self.mk_eq_trans(p, q)?),
        };
        Ok(SRes { expr: r2.expr, proof })
    }
    pub(super) fn mk_congr_arg(&mut self, f: Expr, h: Expr) -> R<Expr> {
        let ht = self.m.infer(h)?;
        let Some((a, x, y, _)) = self.eq_parts(ht) else { return err("congrArg: equality expected") };
        let fx = self.m.st().app(f, x);
        let b = self.m.infer(fx)?;
        let u = self.m.get_level(a)?;
        let v = self.m.get_level(b)?;
        Ok(self.mk_const_app("congrArg", &[u, v], &[a, b, x, y, f, h]))
    }
    pub(super) fn mk_congr_fun(&mut self, h: Expr, a: Expr) -> R<Expr> {
        let ht = self.m.infer(h)?;
        let Some((ft, f, g, _)) = self.eq_parts(ht) else { return err("congrFun: equality expected") };
        let ft = self.whnf_d(ft);
        let E::Pi(x, _, d, b) = self.m.st_ref().get(ft) else { return err("congrFun: function expected") };
        let beta = self.m.st().lam(x, BI::Default, d, b);
        let u = self.m.get_level(d)?;
        let fa = self.m.st().app(f, a);
        let ty = self.m.infer(fa)?;
        let v = self.m.get_level(ty)?;
        Ok(self.mk_const_app("congrFun", &[u, v], &[d, beta, f, g, h, a]))
    }
    pub(super) fn mk_congr(&mut self, h1: Expr, h2: Expr) -> R<Expr> {
        let t1 = self.m.infer(h1)?;
        let t2 = self.m.infer(h2)?;
        let (Some((_, f, g, _)), Some((a, x, y, _))) = (self.eq_parts(t1), self.eq_parts(t2)) else { return err("congr: equalities expected") };
        let fx = self.m.st().app(f, x);
        let b = self.m.infer(fx)?;
        let u = self.m.get_level(a)?;
        let v = self.m.get_level(b)?;
        Ok(self.mk_const_app("congr", &[u, v], &[a, b, f, g, x, y, h1, h2]))
    }
    /// `f a` from results for `f` and `a` (`mkCongr`).
    pub(super) fn congr_app(&mut self, rf: SRes, ra: SRes) -> R<SRes> {
        let e = self.m.st().app(rf.expr, ra.expr);
        let proof = match (rf.proof, ra.proof) {
            (None, None) => None,
            (Some(h), None) => Some(self.mk_congr_fun(h, ra.expr)?),
            (None, Some(h)) => Some(self.mk_congr_arg(rf.expr, h)?),
            (Some(h1), Some(h2)) => Some(self.mk_congr(h1, h2)?),
        };
        Ok(SRes { expr: e, proof })
    }
    pub(super) fn congr_fun_res(&mut self, rf: SRes, a: Expr) -> R<SRes> {
        let e = self.m.st().app(rf.expr, a);
        let proof = match rf.proof {
            None => None,
            Some(h) => Some(self.mk_congr_fun(h, a)?),
        };
        Ok(SRes { expr: e, proof })
    }

    // The main loop.

    /// Lean's `Simp.main`: one run of the simplifier on `e` from a fresh state (no steps taken, empty caches); the
    /// context's statistics accumulate across runs.
    pub fn simp_main(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        ctx.steps = 0;
        ctx.cache.clear();
        ctx.dsimp_cache.clear();
        self.simp(ctx, e)
    }

    /// Lean's `Simp.simp` within a run, under simp's `Meta` configuration (`withSimpContext`'s `mkMetaConfig`):
    /// reducible transparency, `zetaDelta` as configured, the let variables given as arguments unfolding regardless.
    pub fn simp(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        if self.m.is_proof(e) {
            return Ok(SRes::same(e));
        }
        let set = if ctx.cfg.zeta_delta { Default::default() } else { ctx.unfold_fvars.clone() };
        let saved = self.m.enter_zeta_delta(ctx.cfg.zeta_delta, set);
        let t = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let r = self.simp_loop(ctx, e);
        self.m.set_transparency(t);
        self.m.exit_zeta_delta(saved);
        r
    }

    fn simp_loop(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        if self.trace_simp {
            eprintln!("simp {}", self.show(e));
        }
        let key = self.alpha_key(&mut ctx.alpha_keys, e);
        if let Some(&r) = ctx.cache.get(&key) {
            return Ok(r);
        }
        if ctx.steps > ctx.cfg.max_steps {
            return err("simp failed: maximum number of steps exceeded");
        }
        if !self.m.tick() {
            return Err(self.m.limit_error("simp"));
        }
        ctx.steps += 1;
        let r = match self.simp_pre(ctx, e)? {
            Step::Done(r) => r,
            Step::Visit(r) => {
                let r2 = self.simp_loop(ctx, r.expr)?;
                self.trans(r, r2)?
            }
            Step::Continue(r) => self.visit_pre_continue(ctx, e, r.unwrap_or(SRes::same(e)))?,
        };
        if self.trace_simp
            && let Some(p) = r.proof
            && !self.m.is_type_correct(p)
        {
            let bad = self.smallest_ill_typed(p);
            eprintln!("ILL-TYPED proof for {} => {}: smallest {}", self.show(e), self.show(r.expr), self.show(bad));
        }
        ctx.cache.insert(key, r);
        Ok(r)
    }

    /// Lean's `zetaDeltaFVars e #[x]`: each application of `x` replaced by its value applied to the arguments,
    /// beta-reduced, and visited again.
    pub(super) fn zeta_delta_fvar(&mut self, e: Expr, x: u32, v: Expr, cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if !self.m.st_ref().has_fvar(e) {
            return e;
        }
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let r = if self.m.st_ref().get(f) == E::FVar(x) {
            let b = self.m.st().beta(v, &args);
            self.zeta_delta_fvar(b, x, v, cache)
        } else {
            match self.m.st_ref().get(e) {
                E::App(g, a) => {
                    let (g, a) = (self.zeta_delta_fvar(g, x, v, cache), self.zeta_delta_fvar(a, x, v, cache));
                    self.m.st().app(g, a)
                }
                E::Lam(n, bi, t, b) => {
                    let (t, b) = (self.zeta_delta_fvar(t, x, v, cache), self.zeta_delta_fvar(b, x, v, cache));
                    self.m.st().lam(n, bi, t, b)
                }
                E::Pi(n, bi, t, b) => {
                    let (t, b) = (self.zeta_delta_fvar(t, x, v, cache), self.zeta_delta_fvar(b, x, v, cache));
                    self.m.st().pi(n, bi, t, b)
                }
                E::Let(n, t, val, b, nd) => {
                    let (t, val, b) = (self.zeta_delta_fvar(t, x, v, cache), self.zeta_delta_fvar(val, x, v, cache), self.zeta_delta_fvar(b, x, v, cache));
                    self.m.st().mk(E::Let(n, t, val, b, nd))
                }
                E::Proj(n, i, s) => {
                    let s = self.zeta_delta_fvar(s, x, v, cache);
                    self.m.st().mk(E::Proj(n, i, s))
                }
                E::MData(k, s) => {
                    let s = self.zeta_delta_fvar(s, x, v, cache);
                    self.m.st().mk(E::MData(k, s))
                }
                _ => e,
            }
        };
        cache.insert(e, r);
        r
    }

    /// Lean's `==` on `Expr` (`Expr.eqv`): equal up to binder names and annotations.
    fn eqv(&mut self, ctx: &mut SimpCtx, a: Expr, b: Expr) -> bool {
        a == b || self.alpha_key(&mut ctx.alpha_keys, a) == self.alpha_key(&mut ctx.alpha_keys, b)
    }

    /// `e` with its binders anonymous and default, the key of the terms `Expr.eqv` to it.
    fn alpha_key(&mut self, keys: &mut FxHashMap<Expr, Expr>, e: Expr) -> Expr {
        if let Some(&k) = keys.get(&e) {
            return k;
        }
        let k = match self.m.st_ref().get(e) {
            E::App(f, a) => {
                let (f, a) = (self.alpha_key(keys, f), self.alpha_key(keys, a));
                self.m.st().mk(E::App(f, a))
            }
            E::Lam(_, _, t, b) => {
                let (t, b) = (self.alpha_key(keys, t), self.alpha_key(keys, b));
                self.m.st().mk(E::Lam(Name::ANON, BI::Default, t, b))
            }
            E::Pi(_, _, t, b) => {
                let (t, b) = (self.alpha_key(keys, t), self.alpha_key(keys, b));
                self.m.st().mk(E::Pi(Name::ANON, BI::Default, t, b))
            }
            E::Let(_, t, v, b, _) => {
                let (t, v, b) = (self.alpha_key(keys, t), self.alpha_key(keys, v), self.alpha_key(keys, b));
                self.m.st().mk(E::Let(Name::ANON, t, v, b, false))
            }
            E::Proj(n, i, x) => {
                let x = self.alpha_key(keys, x);
                self.m.st().mk(E::Proj(n, i, x))
            }
            E::MData(kv, x) => {
                let x = self.alpha_key(keys, x);
                self.m.st().mk(E::MData(kv, x))
            }
            _ => e,
        };
        keys.insert(e, k);
        k
    }

    fn visit_pre_continue(&mut self, ctx: &mut SimpCtx, e: Expr, r: SRes) -> R<SRes> {
        let e_new = self.reduce_step(ctx, r.expr)?;
        if !self.eqv(ctx, e_new, r.expr) {
            let r = SRes { expr: e_new, proof: r.proof };
            let r2 = self.simp_loop(ctx, e_new)?;
            return self.trans(r, r2);
        }
        let s = self.simp_step(ctx, r.expr)?;
        let r = self.trans(r, s)?;
        let r = match self.simp_post(ctx, r.expr)? {
            Step::Done(r2) => return self.trans(r, r2),
            Step::Continue(None) => r,
            Step::Visit(r2) | Step::Continue(Some(r2)) => self.trans(r, r2)?,
        };
        if !ctx.cfg.single_pass && !self.eqv(ctx, e, r.expr) {
            let r2 = self.simp_loop(ctx, r.expr)?;
            return self.trans(r, r2);
        }
        Ok(r)
    }

    pub(crate) fn simp_pre(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        if ctx.norm_cast.is_some() {
            return Ok(Step::Continue(None));
        }
        if let Some(u) = ctx.unfold_pre {
            match u {
                UnfoldPre::Delta(c) => {
                    let mut cache = FxHashMap::default();
                    return Ok(Step::Done(SRes::same(self.delta_expand(e, &[c], &mut cache))));
                }
                UnfoldPre::Local(x) => {
                    let d = self.m.fdecl(x);
                    let r = match d.val.filter(|_| !d.nondep) {
                        Some(v) => {
                            let v = self.m.instantiate_mvars(v);
                            self.zeta_delta_fvar(e, x, v, &mut FxHashMap::default())
                        }
                        None => e,
                    };
                    return Ok(Step::Done(SRes::same(r)));
                }
                UnfoldPre::Match { matcher, eqn, arity } => {
                    let f = self.m.st_ref().app_fn(e);
                    if self.m.st_ref().const_name(f) != Some(matcher) {
                        return Ok(Step::Continue(None));
                    }
                    // `reduceRecMatcher?`, then the equation at reducible transparency.
                    if let crate::meta::whnf::Matcher::Reduced(r) = self.m.reduce_matcher(e) {
                        return Ok(Step::Done(SRes::same(r)));
                    }
                    let old = self.m.transparency();
                    self.m.set_transparency(T::Reducible);
                    let extra = self.m.st_ref().app_args(e).1.len().saturating_sub(arity);
                    let r = self.try_match_equation(ctx, e, eqn, extra);
                    self.m.set_transparency(old);
                    return Ok(match r? {
                        Some(r) => Step::Done(r),
                        None => Step::Continue(None),
                    });
                }
                UnfoldPre::EqDef { .. } => {}
            }
            return Ok(match self.unfold_step(ctx, u, e)? {
                Some(r) => {
                    let reduced = match self.m.reduce_matcher(r.expr) {
                        crate::meta::whnf::Matcher::Reduced(e) => e,
                        _ => r.expr,
                    };
                    Step::Done(SRes { expr: reduced, proof: r.proof })
                }
                None => Step::Continue(None),
            });
        }
        if let Some(r) = self.rewrite(ctx, e, false, false)? {
            return Ok(Step::Visit(r));
        }
        if let Some(r) = self.simp_match(ctx, e)? {
            return Ok(Step::Visit(r));
        }
        if ctx.wf_param
            && let Some(x) = self.wf_param_pre(e)?
        {
            return Ok(Step::Continue(Some(SRes::same(x))));
        }
        if let Some(s) = self.simproc(ctx, e, false)? {
            return Ok(s);
        }
        if let Some(s) = self.lean_simproc(ctx, e, false)? {
            return Ok(s);
        }
        if let Some(s) = self.simp_using_decide(ctx, e)? {
            return Ok(s);
        }
        Ok(Step::Continue(None))
    }

    /// Lean's `simpMatch`: a matcher or recursor application reduced (`reduceRecMatcher?`), else a matcher
    /// application with its discriminants simplified (`simpMatchDiscrs?`), else rewritten by one of the matcher's
    /// equations at reducible transparency (`simpMatchCore`).
    fn simp_match(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<SRes>> {
        if ctx.cfg.neutral || !ctx.cfg.iota || !matches!(self.m.st_ref().get(e), E::App(..)) {
            return Ok(None);
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        if let Some(r) = self.simp_reduce_rec_matcher(c, e) {
            return Ok(Some(SRes::same(r)));
        }
        let Some(mi) = self.m.info().matchers.get(&c).cloned() else { return Ok(None) };
        let arity = mi.num_params as usize + 1 + mi.num_discrs as usize + mi.alt_num_params.len();
        if args.len() < arity {
            return Ok(None);
        }
        if let Some(r) = self.simp_match_discrs(ctx, &mi, e)? {
            return Ok(Some(r));
        }
        let eqns = self.match_eqns(c)?.eqn_names;
        let old = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let mut out = None;
        for eqn in eqns {
            match self.try_match_equation(ctx, e, eqn, args.len() - arity) {
                Ok(None) => {}
                r => {
                    out = Some(r);
                    break;
                }
            }
        }
        self.m.set_transparency(old);
        out.transpose().map(Option::flatten)
    }

    /// `Simp.tryTheorem?` first matches the entire application, then the matcher without its trailing arguments.
    fn try_match_equation(&mut self, ctx: &mut SimpCtx, e: Expr, eqn: Name, extra: usize) -> R<Option<SRes>> {
        let proof = LocalProof::Const(eqn);
        let rfl = self.rfl_or_backward(self.m.info().defeq.contains(&eqn), proof);
        let result = self.try_theorem(ctx, e, proof, false, rfl, 0)?;
        if result.is_some() || extra == 0 {
            return Ok(result);
        }
        self.try_theorem(ctx, e, proof, false, rfl, extra as u32)
    }

    /// `reduceRecMatcher?` at simp's transparency: a matcher or recursor application of `c` reduced, or an auxiliary
    /// recursor (`casesOn`, `recOn`, `brecOn`) or `noConfusion` application unfolded for the recursor step to follow.
    fn simp_reduce_rec_matcher(&mut self, c: Name, e: Expr) -> Option<Expr> {
        if self.m.info().matchers.contains_key(&c)
            || matches!(self.m.const_kind(c), Some(crate::env::Kind::Rec { .. } | crate::env::Kind::Quot(2 | 3)))
        {
            let r = self.m.with_transparency(T::Reducible, |m| m.whnf_core(e));
            if r != e {
                return Some(r);
            }
        }
        if self.m.info().aux_recursors.contains(&c) || self.m.info().no_confusion.contains(&c) {
            return self.m.with_transparency(T::All, |m| m.unfold_definition(e));
        }
        None
    }

    /// Lean's `simpMatchDiscrs?`: the matcher application with each discriminant simplified, or `dsimp`ed when later
    /// arguments depend on it; none when no discriminant changes.
    fn simp_match_discrs(&mut self, ctx: &mut SimpCtx, mi: &crate::info::MatcherInfo, e: Expr) -> R<Option<SRes>> {
        let (head, args) = self.m.st_ref().app_args(e);
        let args = args.to_vec();
        let prefix = mi.num_params as usize + 1;
        let n = args.len() - prefix;
        let f = self.m.st().apps(head, &args[..prefix]);
        let infos = self.param_deps(f, n);
        let mut r = SRes::same(f);
        let mut modified = false;
        for i in 0..mi.num_discrs as usize {
            let arg = args[prefix + i];
            let simp_it = if i < infos.len() && !infos[i].fwd {
                true
            } else {
                let t = self.m.infer(r.expr)?;
                let t = self.m.with_transparency(T::Default, |m| m.whnf(t));
                matches!(self.m.st_ref().get(t), E::Pi(_, _, _, b) if !self.m.st_ref().has_loose_bvar(b, 0))
            };
            if simp_it {
                let a = self.simp(ctx, arg)?;
                modified |= a.expr != arg;
                r = self.congr_app(r, a)?;
            } else {
                let a = self.dsimp(ctx, arg)?;
                modified |= a != arg;
                r = self.congr_fun_res(r, a)?;
            }
        }
        if !modified {
            return Ok(None);
        }
        for &a in &args[prefix + mi.num_discrs as usize..] {
            r = self.congr_fun_res(r, a)?;
        }
        Ok(Some(r))
    }

    /// Lean's `simpUsingDecide` (with `decide := true`): a closed proposition `decide` evaluates to `true` or
    /// `false` becomes `True` or `False`.
    fn simp_using_decide(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<Step>> {
        if !ctx.cfg.decide || self.m.st_ref().has_fvar(e) || self.m.st_ref().ex.has_any_mvar(e) || self.is_true(e) || self.is_false(e) {
            return Ok(None);
        }
        let dec = self.mk_const_app("Decidable", &[], &[e]);
        let s = self.m.save();
        let inst = match self.m.synth_instance(dec) {
            Ok(Some(i)) => i,
            _ => {
                self.m.restore(s);
                return Ok(None);
            }
        };
        let d = self.mk_const_app("Decidable.decide", &[], &[e, inst]);
        let r = self.m.with_transparency(T::Default, |m| m.whnf(d));
        let one = self.m.st().lv.one();
        let bool_ty = self.mk_const_app("Bool", &[], &[]);
        for (lit, prop, thm) in [("Bool.true", "True", "eq_true_of_decide"), ("Bool.false", "False", "eq_false_of_decide")] {
            let l = self.mk_const_app(lit, &[], &[]);
            if r == l {
                let rfl = self.mk_const_app("Eq.refl", &[one], &[bool_ty, l]);
                let p = self.mk_const_app(thm, &[], &[e, inst, rfl]);
                let t = self.mk_const_app(prop, &[], &[]);
                return Ok(Some(Step::Done(SRes { expr: t, proof: Some(p) })));
            }
        }
        Ok(None)
    }

    pub(crate) fn simp_post(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Step> {
        if let Some(step) = ctx.norm_cast {
            return self.norm_cast_post(ctx, step, e);
        }
        if ctx.ac {
            return self.ac_post(ctx, e);
        }
        // `Meta.unfold` gives `Simp.main` a `pre` method only; `Methods.post` defaults to `done`.
        if ctx.unfold_pre.is_some() {
            return Ok(Step::Done(SRes::same(e)));
        }
        if let Some(r) = self.rewrite(ctx, e, true, false)? {
            return Ok(Step::Visit(r));
        }
        if ctx.wf_param
            && let Some((x, done)) = self.wf_param_post(e)?
        {
            return Ok(if done { Step::Done(SRes::same(x)) } else { Step::Continue(Some(SRes::same(x))) });
        }
        if let Some(s) = self.simproc(ctx, e, true)? {
            return Ok(s);
        }
        if let Some(s) = self.lean_simproc(ctx, e, true)? {
            return Ok(s);
        }
        if let Some(s) = self.simp_arith(ctx, e)? {
            return Ok(s);
        }
        if let Some(s) = self.simp_using_decide(ctx, e)? {
            return Ok(s);
        }
        // Lean's `postDefault` continues when nothing applies, so a term the step changed is
        // simplified again (`visitPostContinue`).
        Ok(Step::Continue(None))
    }

    /// Lean's `Simp.unfold?` with `autoUnfold`: a smart-unfolding definition or a match whose branch is known.
    fn simp_auto_unfold(&mut self, ctx: &SimpCtx, c: Name, e: Expr) -> Option<Expr> {
        if ctx.erased.contains(&c) || self.m.info().projections.contains_key(&c) || self.m.info().red(c) == crate::info::Red::Irreducible {
            return None;
        }
        let sunfold = self.m.st().names.str(c, "_sunfold");
        if self.m.find(sunfold).is_some() {
            return self.m.with_transparency(T::Reducible, |m| m.unfold_definition_any(e));
        }
        let crate::env::Kind::Def { mut value, .. } = self.m.find(c)?.kind else { return None };
        let st = self.m.st_ref();
        while let E::Lam(_, _, _, body) = st.get(value) {
            value = body;
        }
        let matcher = st.const_name(st.app_fn(value))?;
        if !self.m.info().matchers.contains_key(&matcher) {
            return None;
        }
        self.m.with_transparency(T::Reducible, |m| {
            let value = m.unfold_definition_any(e)?;
            match m.reduce_matcher(value) {
                crate::meta::whnf::Matcher::Reduced(result) => Some(result),
                _ => None,
            }
        })
    }

    /// Lean's `reduceStep`: beta, projections, matchers and recursors, `let`, unfolding of the
    /// declarations to unfold, and orphan raw literals as `OfNat.ofNat`.
    fn reduce_step(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Expr> {
        if ctx.cfg.neutral {
            if ctx.cfg.auto_unfold
                && let Some(c) = self.m.st_ref().const_name(self.m.st_ref().app_fn(e))
                && let Some(r) = self.simp_auto_unfold(ctx, c, e)
            {
                self.record_simp_theorem(ctx, super::simp_stats::Origin::decl(c));
                return Ok(r);
            }
            return Ok(e);
        }
        let (f, args) = self.m.st_ref().app_args(e);
        match self.m.st_ref().get(f) {
            E::MVar(_) => return Ok(self.m.instantiate_mvars(e)),
            E::Lam(..) if !args.is_empty() => return Ok(self.m.st().beta(f, &args)),
            _ => {}
        }
        if let E::Proj(_, i, s) = self.m.st_ref().get(f) {
            let s2 = self.m.with_transparency(T::Reducible, |m| m.whnf(s));
            if let Some(v) = self.m.project_core(s2, i) {
                return Ok(self.m.st().apps(v, &args));
            }
        }
        if let E::Const(c, _) = self.m.st_ref().get(f) {
            if let Some(p) = self.m.info().projections.get(&c).copied() {
                // Class projections reduce only on constructor applications; structure projections
                // as their definitions do.
                // A class projection the user asked to unfold unfolds at instances transparency
                // even off a constructor (`unfoldProjInst?`).
                if p.from_class && ctx.unfold.contains(&c) {
                    if let Some(r) = self.m.with_transparency(T::Instances, |m| m.unfold_definition(e)) {
                        self.record_simp_theorem(ctx, super::simp_stats::Origin::decl(c));
                        return Ok(r);
                    }
                }
                if (args.len() as u32) > p.nparams {
                    let major = args[p.nparams as usize];
                    let reduce = !p.from_class || self.m.is_constructor_app(major).is_some();
                    if reduce {
                        let major = self.m.with_transparency(T::Reducible, |m| m.whnf(major));
                        if let Some(v) = self.m.project_core(major, p.i) {
                            return Ok(self.m.st().apps(v, &args[p.nparams as usize + 1..]));
                        }
                    }
                }
            }
            if let Some(r) = self.simp_reduce_rec_matcher(c, e) {
                return Ok(r);
            }
            if ctx.cfg.auto_unfold {
                if let Some(r) = self.simp_auto_unfold(ctx, c, e) {
                    self.record_simp_theorem(ctx, super::simp_stats::Origin::decl(c));
                    return Ok(r);
                }
            } else if ctx.unfold.contains(&c) && !self.m.info().projections.contains_key(&c) {
                // `unfoldDefinitionAny?`, not for partial applications.
                if let Some(ci) = self.m.find(c)
                    && let crate::env::Kind::Def { value, .. } = ci.kind
                {
                    let mut arity = 0;
                    let mut v = value;
                    while let E::Lam(_, _, _, b) = self.m.st_ref().get(v) {
                        arity += 1;
                        v = b;
                    }
                    // Lean's issue #2042 rule: partial applications only with `unfoldPartialApp` or smart unfolding.
                    let sunfold = self.m.st().names.str(c, "_sunfold");
                    let partial_ok = ctx.cfg.unfold_partial_app || self.m.find(sunfold).is_some();
                    if (partial_ok || arity <= args.len()) && self.m.info().red(c) != crate::info::Red::Irreducible {
                        if let Some(r) = self.m.unfold_definition_any(e) {
                            self.record_simp_theorem(ctx, super::simp_stats::Origin::decl(c));
                            return Ok(r);
                        }
                    }
                }
            }
        }
        if let E::Let(_, _, v, b, _) = self.m.st_ref().get(e) {
            return Ok(self.m.st().instantiate1(b, v));
        }
        if let E::Nat(n) = self.m.st_ref().get(e) {
            let of_nat = self.m.k().of_nat;
            if !ctx.unfold.contains(&of_nat) {
                return Ok(self.mk_nat_lit_expr(n));
            }
        }
        Ok(e)
    }

    fn unfold_step(&mut self, ctx: &mut SimpCtx, u: UnfoldPre, e: Expr) -> R<Option<SRes>> {
        let UnfoldPre::EqDef { decl, eq_def, arity } = u else { return Ok(None) };
        let (f, args) = self.m.st_ref().app_args(e);
        if self.m.st_ref().const_name(f) != Some(decl) || args.len() < arity {
            return Ok(None);
        }
        let extra = (args.len() - arity) as u32;
        let old = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let r = self.try_theorem(ctx, e, LocalProof::Const(eq_def), false, false, extra);
        self.m.set_transparency(old);
        r
    }

    /// Lean's `deltaExpand`: unfold every occurrence of the constants `cs` (`delta?`, `betaRev (useZeta := true)`
    /// with the arguments), revisiting the result.
    pub(super) fn delta_expand(&mut self, e: Expr, cs: &[Name], cache: &mut FxHashMap<Expr, Expr>) -> Expr {
        if let Some(&r) = cache.get(&e) {
            return r;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let r = if let E::Const(d, us) = self.m.st_ref().get(f)
            && cs.contains(&d)
            && let Some(v) = self.m.instantiate_value(d, us)
        {
            let b = self.m.st().beta_zeta(v, &args);
            self.delta_expand(b, cs, cache)
        } else {
            match self.m.st_ref().get(e) {
                E::App(g, a) => {
                    let g2 = self.delta_expand(g, cs, cache);
                    let a2 = self.delta_expand(a, cs, cache);
                    self.m.st().app(g2, a2)
                }
                E::Lam(n, bi, t, b) => {
                    let t2 = self.delta_expand(t, cs, cache);
                    let b2 = self.delta_expand(b, cs, cache);
                    self.m.st().lam(n, bi, t2, b2)
                }
                E::Pi(n, bi, t, b) => {
                    let t2 = self.delta_expand(t, cs, cache);
                    let b2 = self.delta_expand(b, cs, cache);
                    self.m.st().pi(n, bi, t2, b2)
                }
                E::Let(n, t, v, b, nd) => {
                    let t2 = self.delta_expand(t, cs, cache);
                    let v2 = self.delta_expand(v, cs, cache);
                    let b2 = self.delta_expand(b, cs, cache);
                    self.m.st().mk(E::Let(n, t2, v2, b2, nd))
                }
                E::Proj(sn, i, x) => {
                    let x2 = self.delta_expand(x, cs, cache);
                    self.m.st().mk(E::Proj(sn, i, x2))
                }
                E::MData(kv, x) => {
                    let x2 = self.delta_expand(x, cs, cache);
                    self.m.st().mdata(kv, x2)
                }
                _ => e,
            }
        };
        cache.insert(e, r);
        r
    }

    /// `OfNat.ofNat Nat n (instOfNatNat n)`.
    pub(super) fn mk_nat_lit_expr(&mut self, n: u64) -> Expr {
        let lit = self.m.st().nat_lit(n);
        let nat = self.m.n("Nat");
        let nat = self.m.st().cnst(nat, &[]);
        let inst = self.mk_const_app("instOfNatNat", &[], &[lit]);
        self.mk_const_app("OfNat.ofNat", &[crate::level::LevelStore::ZERO], &[nat, lit, inst])
    }

    /// Whether `c` names a simproc (Lean's `Simp.isSimproc`/`isBuiltinSimproc`).
    pub(super) fn is_simproc(&self, c: Name) -> bool {
        self.m.info().simprocs.iter().any(|s| s.name == c && self.m.visible_module(s.module))
    }

    /// Lean's `getOfNatValue? e ty`: `n` of `OfNat.ofNat ty n _` with `n` a raw literal.
    fn of_nat_value(&self, e: Expr, ty: &str) -> Option<u64> {
        let st = self.m.st_ref();
        let (f, args) = st.app_args(e);
        if st.const_name(f) != Some(self.m.k().of_nat) || args.len() != 3 || st.head_const(args[0]).map(|c| st.names.display(c).to_string()).as_deref() != Some(ty) {
            return None;
        }
        match st.get(args[1]) {
            E::Nat(n) => Some(n),
            _ => None,
        }
    }

    fn is_of_nat_lit(&self, e: Expr) -> bool {
        let st = self.m.st_ref();
        let (f, args) = st.app_args(e);
        st.const_name(f) == Some(self.m.k().of_nat) && args.len() >= 3 && matches!(st.get(args[1]), E::Nat(_) | E::BigNat(_))
    }

    fn simp_step(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        match self.m.st_ref().get(e) {
            E::App(..) => {
                if self.is_of_nat_lit(e) {
                    return Ok(SRes::same(e));
                }
                // Lean's `Simp.congr`: the user congruence theorems of the head first.
                if ctx.user_congr
                    && let Some(r) = self.user_congr(ctx, e)?
                {
                    return Ok(r);
                }
                // `congrDefault`'s `mkCongrSimp?`, through the global `f.congr_simp` under `congrConsts`.
                if ctx.cfg.congr_consts {
                    let f = self.m.st_ref().app_args(e).0;
                    self.realize_congr_simp(f)?;
                }
                self.simp_app(ctx, e)
            }
            E::Lam(..) => self.with_parent(ctx, e, |me, ctx| me.simp_lambda(ctx, e)),
            E::Pi(..) => self.with_parent(ctx, e, |me, ctx| me.simp_forall(ctx, e)),
            E::Proj(..) => self.simp_proj(ctx, e),
            E::Let(..) => self.simp_let(ctx, e),
            E::Const(..) => Ok(SRes::same(self.reduce_step(ctx, e)?)),
            E::MVar(_) => Ok(SRes::same(self.m.instantiate_mvars(e))),
            E::MData(kv, x) => {
                let r = self.simp(ctx, x)?;
                Ok(SRes { expr: self.m.st().mdata(kv, r.expr), proof: r.proof })
            }
            E::FVar(x) => {
                // `reduceFVar`: a let variable unfolded because it was given is recorded as used.
                if !ctx.cfg.zeta_delta && ctx.unfold_fvars.contains(&x) {
                    self.record_simp_theorem(ctx, super::simp_stats::Origin::Fvar(x));
                }
                let d = self.m.fdecl(x);
                match d.val {
                    // `getValue?`: not the value of a nondependent `let` (`have`).
                    Some(v) if (ctx.cfg.zeta_delta || ctx.unfold_fvars.contains(&x)) && !d.nondep => Ok(SRes::same(v)),
                    _ => Ok(SRes::same(e)),
                }
            }
            _ => Ok(SRes::same(e)),
        }
    }

    /// Lean's `simpProj`: a projection of a constructor reduced, else its structure simplified when the
    /// projection's type does not depend on it (the proof by `Eq.ndrec` on `fun s => e = s.i`), else `dsimp`.
    fn simp_proj(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        let E::Proj(sn, i, s) = self.m.st_ref().get(e) else { unreachable!() };
        let c = self.m.with_transparency(T::Reducible, |m| m.whnf(s));
        if let Some(v) = self.m.project_core(c, i) {
            return Ok(SRes::same(v));
        }
        let st = self.m.infer(s)?;
        let saved = self.m.lctx();
        let motive = (|| {
            let xn = self.m.n("s");
            let x = self.m.push_local(xn, st, None, BI::Default, false);
            let p = self.m.st().mk(E::Proj(sn, i, x));
            let pt = self.m.infer(p)?;
            let xi = self.m.fvar_id(x);
            if self.fvars_of(pt).contains(&xi) {
                return Ok(None);
            }
            let eq = self.mk_eq(e, p)?;
            let motive = self.m.mk_lambda(&[x], eq)?;
            Ok(self.m.is_type_correct(motive).then_some(motive))
        })();
        self.m.set_lctx(saved);
        let Some(motive) = motive? else { return Ok(SRes { expr: self.dsimp(ctx, e)?, proof: None }) };
        let r = self.simp(ctx, s)?;
        let e_new = self.m.st().mk(E::Proj(sn, i, r.expr));
        let Some(h) = r.proof else { return Ok(SRes::same(e_new)) };
        let refl = self.mk_eq_refl(e)?;
        let u = self.m.get_level(st)?;
        let h_new = self.mk_const_app("Eq.ndrec", &[crate::level::LevelStore::ZERO, u], &[st, s, motive, refl, r.expr, h]);
        Ok(SRes { expr: e_new, proof: Some(h_new) })
    }

    /// The first `@[congr]` theorem for `e`'s head constant that rewrites a part of `e`.
    fn user_congr(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Option<SRes>> {
        let f = self.m.st_ref().app_fn(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let Some(thms) = self.m.info().congr_thms.get(&c).cloned() else { return Ok(None) };
        for t in thms {
            let r = self.with_new_mctx_depth(|me| me.with_parent(ctx, e, |me, ctx| me.try_simp_congr(ctx, e, &t)))?;
            if r.is_some() {
                return Ok(r);
            }
        }
        Ok(None)
    }

    /// Lean's `trySimpCongrTheorem?`: the theorem's left side unifies with `e` (less extra
    /// arguments), each hypothesis `∀ zs, lhs = ?rhs zs` is solved by simplifying `lhs`, and at
    /// least one of them changes something.
    fn try_simp_congr(&mut self, ctx: &mut SimpCtx, e: Expr, t: &crate::info::CongrThm) -> R<Option<SRes>> {
        if self.m.find(t.name).is_none() {
            return Ok(None);
        }
        self.record_congr_theorem(ctx, t.name);
        let thm = self.const_fresh(t.name);
        let ty = self.m.infer(thm)?;
        let n = self.expected_num_args(ty).0;
        let (xs, _, ty) = self.meta_telescope(ty, n);
        if t.hyps.iter().any(|&i| i as usize >= xs.len()) {
            return Ok(None);
        }
        let ty = self.m.instantiate_mvars(ty);
        let (head, targs) = self.m.st_ref().app_args(ty);
        let is_iff = self.m.st_ref().const_name(head) == Some(self.m.n("Iff"));
        if targs.len() < 2 {
            return Ok(None);
        }
        let (lhs, rhs) = (targs[targs.len() - 2], targs[targs.len() - 1]);
        let num = self.m.st_ref().app_args(lhs).1.len();
        let (f, args) = self.m.st_ref().app_args(e);
        if args.len() < num {
            return Ok(None);
        }
        let core = self.m.st().apps(f, &args[..num]);
        let extra: Vec<Expr> = args[num..].to_vec();
        if !self.simp_def_eq(&ctx.cfg, lhs, core)? {
            return Ok(None);
        }
        let mut modified = false;
        for &i in &t.hyps {
            let h = xs[i as usize];
            let ht = self.m.infer(h)?;
            let ht = self.m.instantiate_mvars(ht);
            match self.process_congr_hyp(ctx, h, ht) {
                Ok(true) => modified = true,
                Ok(false) => {}
                Err(_) => return Ok(None),
            }
        }
        if !modified || !self.synthesize_args(ctx, &xs)? {
            return Ok(None);
        }
        let e_new = self.m.instantiate_mvars(rhs);
        let p = self.m.st().apps(thm, &xs);
        let mut proof = self.m.instantiate_mvars(p);
        if is_iff {
            let l = self.m.instantiate_mvars(lhs);
            proof = self.mk_const_app("propext", &[], &[l, e_new, proof]);
        }
        if self.has_assignable_mvar(proof) || self.has_assignable_mvar(e_new) {
            return Ok(None);
        }
        // `congrArgs` with the extra arguments.
        let mut r = SRes { expr: e_new, proof: Some(proof) };
        for a in extra {
            let ra = self.simp(ctx, a)?;
            r = self.congr_app(r, ra)?;
        }
        Ok(Some(r))
    }

    /// Lean's `processCongrHypothesis`: for `h : ∀ xs, lhs = ?m zs`, `lhs` simplified, `?m` assigned
    /// `fun zs => lhs'` and `h` the proof; whether that changed something.
    fn process_congr_hyp(&mut self, ctx: &mut SimpCtx, h: Expr, ht: Expr) -> R<bool> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut t = ht;
            let mut locals = Vec::new();
            loop {
                if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                    let w = self.m.whnf(t);
                    if !matches!(self.m.st_ref().get(w), E::Pi(..)) {
                        break;
                    }
                    t = w;
                }
                let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { break };
                let l = self.m.push_local(x, d, None, bi, false);
                locals.push(l);
                t = self.m.st().instantiate1(b, l);
            }
            let (head, args) = self.m.st_ref().app_args(t);
            if args.len() < 2 {
                return err("congr: hypothesis is not an equation");
            }
            let is_iff = self.m.st_ref().const_name(head) == Some(self.m.n("Iff"));
            let lhs = self.m.instantiate_mvars(args[args.len() - 2]);
            let r = self.with_new_lemmas(ctx, &locals, |me, ctx| me.simp(ctx, lhs))?;
            let (m, zs) = self.m.st_ref().app_args(args[args.len() - 1]);
            let val = self.m.mk_lambda(&zs, r.expr)?;
            if !self.simp_def_eq(&ctx.cfg, m, val)? {
                return err("congr: hypothesis failed");
            }
            let mut proof = self.get_proof(r)?;
            if is_iff {
                // `mkIffOfEq`: `h` of `propext h`, else `Iff.of_eq`.
                let (f, pargs) = self.m.st_ref().app_args(proof);
                proof = if self.m.st_ref().const_name(f) == Some(self.m.n("propext")) && pargs.len() == 3 {
                    pargs[2]
                } else {
                    self.mk_const_app("Iff.of_eq", &[], &[lhs, r.expr, proof])
                };
            }
            let pl = self.m.mk_lambda(&locals, proof)?;
            if !self.m.is_def_eq(h, pl)? {
                return err("congr: hypothesis failed");
            }
            Ok(r.proof.is_some() || (!locals.is_empty() && !self.eqv(ctx, lhs, r.expr)))
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Drop the unification failures, parameter information and constants' theorems found under other reducibility
    /// statuses (as the
    /// meta layer's reduction caches do, `Meta::sync_reducibility`).
    fn sync_simp_reducibility(&mut self) {
        let v = self.m.info().red.version();
        if v != self.simp_red {
            self.simp_red = v;
            self.simp_unify_failed.clear();
            self.simp_param_deps.clear();
            // Their keys are discrimination tree paths at reducible transparency.
            self.simp_const_thms.clear();
            self.simp_const_thms_decl.clear();
        }
    }

    /// The parameters of `f` applied to `n` arguments (Lean's `FunInfo`).
    pub(super) fn param_deps(&mut self, f: Expr, n: usize) -> std::rc::Rc<Vec<ParamDeps>> {
        if self.m.st_ref().ex.has_any_mvar(f) {
            return self.param_deps_core(f, n).into();
        }
        let key = (f, n, self.m.transparency().max(T::Default));
        self.sync_simp_reducibility();
        if let Some(r) = self.simp_param_deps.get(&key) {
            return r.clone();
        }
        let r: std::rc::Rc<Vec<ParamDeps>> = self.param_deps_core(f, n).into();
        self.simp_param_deps.insert(key, r.clone());
        r
    }
    fn param_deps_core(&mut self, f: Expr, n: usize) -> Vec<ParamDeps> {
        let saved = self.m.lctx();
        let transparency = self.m.transparency();
        self.m.set_transparency(transparency.max(T::Default));
        let r = (|| {
            let ft = self.m.infer(f).ok()?;
            // Lean's `getClassSubobjectMask?`: class constructor subobjects are eligible for congruence.
            let class_ctor = self.m.st_ref().const_name(f).and_then(|ctor| match self.m.const_kind(ctor) {
                Some(crate::env::Kind::Ctor { induct, nparams, .. }) if self.m.info().classes.contains_key(induct) => {
                    Some((*induct, *nparams as usize))
                }
                _ => None,
            });
            let mut t = ft;
            let mut xs: Vec<Expr> = Vec::new();
            let mut doms = Vec::new();
            let mut out = Vec::new();
            while xs.len() < n {
                if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                    t = self.m.whnf(t);
                }
                let E::Pi(x, bi, d, b) = self.m.st_ref().get(t) else { break };
                let is_prop = self.m.is_prop(d);
                let is_dec = {
                    // Lean's `isDecInst` opens all binders: predicate and relation decisions
                    // are functions returning `Decidable`, which can be resynthesized too.
                    let lctx = self.m.lctx();
                    let transparency = self.m.transparency().max(T::Default);
                    let h = self.m.with_transparency(transparency, |m| {
                        let (_, body) = m.forall_telescope_reducing(d);
                        m.whnf(body)
                    });
                    let hf = self.m.st_ref().app_fn(h);
                    let is_dec = self.m.st_ref().const_name(hf).is_some_and(|c| self.m.st_ref().names.display(c) == "Decidable");
                    self.m.set_lctx(lctx);
                    is_dec
                };
                let back: Vec<usize> = (0..xs.len()).filter(|&j| {
                    let xj = self.m.fvar_id(xs[j]);
                    self.mentions(d, xj)
                }).collect();
                let xe = self.m.push_local(x, d, None, bi, false);
                let inst = bi != BI::Default && self.m.is_class(d).is_some();
                let subobject = class_ctor.is_some_and(|(induct, nparams)| {
                    xs.len() >= nparams && self.m.info().structures.get(&induct)
                        .and_then(|info| info.field(x)).is_some_and(|field| field.subobject.is_some())
                });
                out.push(ParamDeps { inst, subobject, explicit: bi == BI::Default, fwd: false, res_dep: false, is_prop, is_dec, back });
                doms.push(d);
                xs.push(xe);
                t = self.m.st().instantiate1(b, xe);
            }
            let res = t;
            for i in 0..out.len() {
                let xi = self.m.fvar_id(xs[i]);
                out[i].res_dep = self.mentions(res, xi);
                // Lean's `hasFwdDeps`: a later parameter's type or the result type depends on it.
                out[i].fwd = out[i].res_dep || doms[i + 1..].iter().any(|&d| self.mentions(d, xi));
            }
            Some(out)
        })();
        self.m.set_lctx(saved);
        self.m.set_transparency(transparency);
        r.unwrap_or_default()
    }

    /// Which arguments of `f`'s parameters, all of them, its simp congruence lemma rewrites (`.eq` among
    /// `mkCongrSimp?`'s kinds).
    pub(super) fn congr_simp_eq_args(&mut self, f: Expr) -> Vec<bool> {
        let infos = self.param_deps(f, usize::MAX);
        Self::congr_kinds(&infos).into_iter().map(|k| k == Kind::Eq).collect()
    }

    /// Lean's `getCongrSimpKinds` with `fixKindsForDependencies`.
    pub(super) fn congr_kinds(infos: &[ParamDeps]) -> Vec<Kind> {
        let mut kinds: Vec<Kind> = Vec::with_capacity(infos.len());
        for p in infos {
            let k = if p.res_dep {
                Kind::Fixed
            } else if p.is_prop {
                Kind::Cast
            } else if p.inst && !p.subobject {
                if p.is_dec && p.back.iter().any(|&j| kinds[j] == Kind::Eq) { Kind::Subsingleton } else { Kind::Fixed }
            } else {
                Kind::Eq
            };
            kinds.push(k);
        }
        for i in 0..infos.len() {
            if (i + 1..infos.len()).any(|j| infos[j].back.contains(&i) && matches!(kinds[j], Kind::Eq | Kind::Fixed)) {
                kinds[i] = Kind::Fixed;
            }
        }
        kinds
    }

    fn mentions(&mut self, e: Expr, x: u32) -> bool {
        self.m.st_ref().has_fvar(e) && {
            let ab = self.m.st().abstract_fvars(e, &[x]);
            ab != e
        }
    }

    /// `congr`: Lean's automatic congruence for applications (`simpAppUsingCongr`); arguments the
    /// auto-generated congruence theorem would cast or resynthesize are not supported.
    fn simp_app(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        let (f, args) = self.m.st_ref().app_args(e);
        let infos = self.param_deps(f, args.len());
        let full = self.param_deps(f, usize::MAX);
        let kinds = Self::congr_kinds(&full);
        if !kinds.iter().all(|k| matches!(k, Kind::Fixed | Kind::Eq)) {
            return self.simp_app_auto(ctx, e, &args, &infos, &kinds);
        }
        self.with_parent(ctx, e, |me, ctx| me.simp_app_using_congr(ctx, f, &args, &infos))
    }

    /// `simpAppUsingCongr`: the function and the arguments simplified, combined by `congrArg`, `congrFun`,
    /// `congrFun'` and `congr` stated at the original application's function and arguments.
    fn simp_app_using_congr(&mut self, ctx: &mut SimpCtx, f: Expr, args: &[Expr], infos: &[ParamDeps]) -> R<SRes> {
        let mut r = self.simp(ctx, f)?;
        let mut e = f;
        let fty_arrow = |el: &mut Self, f: Expr| -> R<bool> {
            let t = el.m.infer(f)?;
            let t = el.m.with_transparency(T::Default, |m| m.whnf(t));
            Ok(matches!(el.m.st_ref().get(t), E::Pi(_, _, _, b) if el.m.st_ref().ex.lbr(b) == 0))
        };
        for (i, &a) in args.iter().enumerate() {
            let fe = e;
            e = self.m.st().app(fe, a);
            let simp_arg = if i < infos.len() {
                let (inst, fwd) = (infos[i].inst, infos[i].fwd);
                if inst && !ctx.cfg.instances {
                    None
                } else {
                    Some(!fwd || fty_arrow(self, fe)?)
                }
            } else {
                Some(fty_arrow(self, fe)?)
            };
            r = match simp_arg {
                None => self.congr_fun_at(e, r, a)?,
                Some(true) => {
                    let ra = self.simp(ctx, a)?;
                    self.congr_at(e, r, ra)?
                }
                Some(false) => {
                    let a2 = self.dsimp(ctx, a)?;
                    self.congr_fun_at(e, r, a2)?
                }
            };
        }
        Ok(r)
    }

    /// `mkCongrFun'` of `simpAppUsingCongr`: `e`'s function rewritten by `r`, applied to `a`, by `congrFun` at `e`'s
    /// function.
    fn congr_fun_at(&mut self, e: Expr, r: SRes, a: Expr) -> R<SRes> {
        let E::App(f, _) = self.m.st_ref().get(e) else { unreachable!("an application") };
        let e2 = self.m.st().app(r.expr, a);
        let Some(hf) = r.proof else { return Ok(SRes::same(e2)) };
        let alpha = self.m.infer(a)?;
        let u = self.m.get_level(alpha)?;
        let et = self.m.infer(e)?;
        let v = self.m.get_level(et)?;
        let ft = self.m.infer(f)?;
        let ft = self.m.with_transparency(T::Default, |m| m.whnf(ft));
        let E::Pi(x, _, _, bx) = self.m.st_ref().get(ft) else { return err("failed to build congruence proof, function expected") };
        let beta = self.m.st().lam(x, BI::Default, alpha, bx);
        let proof = self.mk_const_app("congrFun", &[u, v], &[alpha, beta, f, r.expr, hf, a]);
        Ok(SRes { expr: e2, proof: Some(proof) })
    }

    /// `mkCongr'` of `simpAppUsingCongr`: `e`'s function and argument rewritten by `rf` and `ra`, by `congrFun'`,
    /// `congrArg` or `congr` at `e`'s function and argument.
    fn congr_at(&mut self, e: Expr, rf: SRes, ra: SRes) -> R<SRes> {
        let e2 = self.m.st().app(rf.expr, ra.expr);
        if rf.proof.is_none() && ra.proof.is_none() {
            return Ok(SRes::same(e2));
        }
        let E::App(f, a) = self.m.st_ref().get(e) else { unreachable!("an application") };
        let alpha = self.m.infer(a)?;
        let u = self.m.get_level(alpha)?;
        let beta = self.m.infer(e)?;
        let v = self.m.get_level(beta)?;
        let proof = match (rf.proof, ra.proof) {
            (Some(hf), None) => self.mk_const_app("congrFun'", &[u, v], &[alpha, beta, f, rf.expr, hf, ra.expr]),
            (None, Some(ha)) => self.mk_const_app("congrArg", &[u, v], &[alpha, beta, a, ra.expr, rf.expr, ha]),
            (Some(hf), Some(ha)) => self.mk_const_app("congr", &[u, v], &[alpha, beta, f, rf.expr, a, ra.expr, hf, ha]),
            (None, None) => unreachable!(),
        };
        Ok(SRes { expr: e2, proof: Some(proof) })
    }

    /// Lean's `tryAutoCongrTheorem?`: fixed arguments `dsimp`ed, `eq` arguments simplified,
    /// propositions kept, `Decidable` instances depending on changed arguments resynthesized. The
    /// proof rewrites one argument at a time, by `congrArg`, or by `Eq.ndrec` with the dependent
    /// instances quantified and equated by `Subsingleton.elim`.
    fn simp_app_auto(&mut self, ctx: &mut SimpCtx, e: Expr, args: &[Expr], infos: &[ParamDeps], kinds: &[Kind]) -> R<SRes> {
        let (f, _) = self.m.st_ref().app_args(e);
        // `tryAutoCongrTheorem?` has no theorem for more arguments than the function's type shows (an over-applied
        // `dite` of functions); `congrDefault` then simplifies by `congrArgs`.
        if kinds.len() != args.len() {
            return self.with_parent(ctx, e, |me, ctx| me.simp_app_using_congr(ctx, f, args, infos));
        }
        let mut cur = args.to_vec();
        let mut changes: Vec<(usize, SRes)> = Vec::new();
        let mut simplified = false;
        for (i, &a) in args.iter().enumerate() {
            match kinds[i] {
                Kind::Fixed => {
                    let a2 = self.dsimp(ctx, a)?;
                    simplified |= !self.eqv(ctx, a2, a);
                    cur[i] = a2;
                }
                Kind::Eq => {
                    let r = self.simp(ctx, a)?;
                    if !self.eqv(ctx, r.expr, a) {
                        simplified = true;
                        changes.push((i, r));
                    }
                }
                Kind::Cast | Kind::Subsingleton => {}
            }
        }
        if !simplified {
            return Ok(SRes::same(e));
        }
        if changes.is_empty() {
            return Ok(SRes::same(self.m.st().apps(f, &cur)));
        }
        // Without a proof among the rewrites and without cast arguments, the application of the new arguments as is,
        // the instances left as they were (no congruence theorem).
        if changes.iter().all(|(_, r)| r.proof.is_none()) && !kinds.contains(&Kind::Cast) {
            for (i, r) in &changes {
                cur[*i] = r.expr;
            }
            return Ok(SRes::same(self.m.st().apps(f, &cur)));
        }
        // Lean's `tryAutoCongrTheorem?` gives up where a dependent instance cannot be synthesized at the new
        // arguments; `congrDefault` then simplifies by `congrArgs`.
        match self.congr_steps(f, cur, infos, kinds, changes, None)? {
            Some(r) => Ok(r),
            None => self.with_parent(ctx, e, |me, ctx| me.simp_app_using_congr(ctx, f, args, infos)),
        }
    }

    /// `f cur = f next`, rewriting the arguments of `changes` one at a time, by `congrArg`, or by
    /// `Eq.ndrec` with the dependent instances equated by `Subsingleton.elim` (resynthesized at the
    /// new argument) and the dependent proofs cast along.
    /// With `new_insts` (conv's congruence, Lean's `subsingletonInstImplicitRhs := false`), a dependent instance at a
    /// new argument is a fresh metavariable pushed there, a goal after the argument's; otherwise it is kept when its
    /// type still fits, else synthesized.
    fn congr_steps(&mut self, f: Expr, mut cur: Vec<Expr>, infos: &[ParamDeps], kinds: &[Kind], changes: Vec<(usize, SRes)>, mut new_insts: Option<&mut Vec<Expr>>) -> R<Option<SRes>> {
        let args = cur.clone();
        let mut proof: Option<Expr> = None;
        let mut eq_proofs: FxHashMap<usize, Expr> = FxHashMap::default();
        let mut changes = changes.into_iter().peekable();
        for i in 0..args.len() {
            let r = if let Some((_, r)) = changes.next_if(|(index, _)| *index == i) {
                r
            } else if kinds[i] == Kind::Subsingleton && new_insts.is_none() {
                // tryAutoCongrTheorem? checks every subsingleton instance against the RHS
                // binder. An earlier proofless rewrite may have kept an instance at its
                // original type, even when this pass only changes a later argument.
                let d = self.simp_param_type(f, &cur, i)?;
                let at = self.m.infer(cur[i])?;
                if self.m.is_def_eq(at, d)? {
                    continue;
                }
                let v = match self.m.synth_instance(d) {
                    Ok(Some(v)) => v,
                    Ok(None) | Err(crate::meta::Ex::Stuck) => return Ok(None),
                    Err(e) => return Err(e),
                };
                let h = self.subsingleton_eq_at(d, cur[i], v)?;
                SRes { expr: v, proof: Some(h) }
            } else {
                continue;
            };
            let deps: Vec<usize> = (i + 1..args.len()).filter(|&k| infos[k].back.contains(&i)).collect();
            // A dependent proof is cast along the rewrite; its type may not depend on another
            // dependent argument.
            if deps.iter().any(|&k| kinds[k] != Kind::Subsingleton && (kinds[k] != Kind::Cast || deps.iter().any(|j| infos[k].back.contains(j)))) {
                return err("simp: unsupported congruence (a proof depends on a rewritten argument)");
            }
            // The dependent instances and proofs at the new argument. A proof is cast unless the
            // rewrite is `Eq.refl`, a proofless one between reducibly defeq terms (Lean's
            // `Result.getProof'` and `removeUnnecessaryCasts`).
            let refl = r.proof.is_none() && self.m.with_transparency(T::Reducible, |m| m.is_def_eq(cur[i], r.expr))?;
            // `Result.getProof'`: a proofless rewrite between terms not reducibly defeq is `Eq.refl` with the
            // expected type `cur = new` as a hint (`mkExpectedTypeHint`).
            let h = if r.proof.is_none() && !refl {
                let p = self.mk_refl(r.expr)?;
                let t = self.mk_eq(cur[i], r.expr)?;
                self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[t, p])
            } else {
                self.get_proof(r)?
            };
            eq_proofs.insert(i, h);
            let mut next = cur.clone();
            next[i] = r.expr;
            for &k in &deps {
                if kinds[k] == Kind::Cast {
                    next[k] = if refl { cur[k] } else { self.cast_dep_proof(f, &cur, i, k, r.expr, h)? };
                    continue;
                }
                let d = self.simp_param_type(f, &next, k)?;
                if let Some(insts) = new_insts.as_deref_mut() {
                    let v = self.m.new_mvar(d, crate::meta::MKind::Natural);
                    insts.push(v);
                    next[k] = v;
                    continue;
                }
                let at = self.m.infer(cur[k])?;
                next[k] = if self.m.is_def_eq(at, d)? {
                    cur[k]
                } else {
                    match self.m.synth_instance(d)? {
                        Some(v) => v,
                        None => return Ok(None),
                    }
                };
            }
            let step = if deps.is_empty() {
                let lam = self.abstract_arg(f, &cur, i)?;
                self.mk_congr_arg(lam, h)?
            } else {
                self.dep_inst_step(f, &cur, i, r.expr, h, &deps, kinds, &next)?
            };
            proof = Some(match proof {
                None => step,
                Some(p) => self.mk_eq_trans(p, step)?,
            });
            cur = next;
        }
        // simp's congruence (`tryAutoCongrTheorem?`) takes the theorem's right side as the result.
        if new_insts.is_none() && kinds.contains(&Kind::Cast) {
            self.congr_thm_casts(f, &args, &mut cur, infos, kinds, &eq_proofs)?;
        }
        Ok(Some(SRes { expr: self.m.st().apps(f, &cur), proof }))
    }

    /// The cast arguments of `f next` as Lean's congruence theorem gives them (`mkCast`, then
    /// `removeUnnecessaryCasts`): proof `k` cast along the equation of every `eq` argument its type mentions, the
    /// first outermost, `Eq.refl` for an argument kept; the outer casts along `Eq.refl` dropped. The step proofs
    /// cast along the rewritten arguments only; the two agree by proof irrelevance. A cast argument whose type
    /// mentions an instance keeps the step proofs' cast.
    fn congr_thm_casts(&mut self, f: Expr, args: &[Expr], next: &mut [Expr], infos: &[ParamDeps], kinds: &[Kind], eq_proofs: &FxHashMap<usize, Expr>) -> R<()> {
        for k in 0..args.len() {
            if kinds[k] != Kind::Cast || infos[k].back.iter().any(|&d| kinds[d] == Kind::Subsingleton) {
                continue;
            }
            let deps: Vec<usize> = infos[k].back.iter().copied().filter(|&d| kinds[d] == Kind::Eq).collect();
            let mut t = args[k];
            for (p, &d) in deps.iter().enumerate().rev() {
                let h = match eq_proofs.get(&d) {
                    Some(&h) => h,
                    None => self.mk_refl(args[d])?,
                };
                let alpha = self.m.infer(args[d])?;
                let xn = self.simp_param(f, next, d)?.0;
                let saved = self.m.lctx();
                let motive = (|| {
                    let xv = self.m.push_local(xn, alpha, None, BI::Default, false);
                    let mut a = next.to_vec();
                    for &e in &deps[..p] {
                        a[e] = args[e];
                    }
                    a[d] = xv;
                    let ty = self.simp_param_type(f, &a, k)?;
                    self.m.mk_lambda(&[xv], ty)
                })();
                self.m.set_lctx(saved);
                let motive = motive?;
                let u2 = self.m.get_level(alpha)?;
                t = self.mk_const_app("Eq.ndrec", &[crate::level::LevelStore::ZERO, u2], &[alpha, args[d], motive, t, next[d], h]);
            }
            next[k] = t;
        }
        // `removeUnnecessaryCasts`.
        for a in next.iter_mut() {
            while let Some(m) = self.dummy_eq_rec(*a) {
                *a = m;
            }
        }
        Ok(())
    }

    /// The cast term of `Eq.rec`/`Eq.ndrec` along `Eq.refl` (Lean's `isDummyEqRec`).
    fn dummy_eq_rec(&self, e: Expr) -> Option<Expr> {
        let st = self.m.st_ref();
        let (head, xs) = st.app_args(e);
        let E::Const(n, _) = st.get(head) else { return None };
        let n = st.names.display(n);
        if (n != "Eq.rec" && n != "Eq.ndrec") || xs.len() != 6 {
            return None;
        }
        let (h, _) = st.app_args(xs[5]);
        matches!(st.get(h), E::Const(c, _) if st.names.display(c) == "Eq.refl").then_some(xs[3])
    }

    /// The congruence step of the conv tactics `arg` and `congr` (Lean's `mkCongrArgZeroThm` and
    /// `mkCongrThm`): `f args = f args'`, where each selected argument `args[i]` becomes a new `?rᵢ`
    /// with a new goal `?gᵢ : args[i] = ?rᵢ`. `arg_zero` selects the first argument with the kinds
    /// of `getCongrSimpKindsForArgZero`; otherwise the explicit arguments the congruence kinds
    /// equate. `arg` preserves `tag`; `congr` appends each argument binder name. Returns the step
    /// and the new goals.
    pub(super) fn conv_congr(&mut self, f: Expr, args: &[Expr], arg_zero: bool, tag: Name) -> R<(SRes, Vec<Expr>)> {
        let infos = self.param_deps(f, args.len());
        if infos.len() != args.len() {
            return err("conv: failed to create congruence theorem");
        }
        let kinds = if arg_zero {
            let mut kinds: Vec<Kind> = Vec::with_capacity(infos.len());
            for (i, p) in infos.iter().enumerate() {
                let k = if p.res_dep {
                    Kind::Fixed
                } else if i == 0 {
                    Kind::Eq
                } else if p.is_prop {
                    Kind::Cast
                } else if p.inst && p.is_dec && p.back.iter().any(|&j| kinds[j] == Kind::Eq) {
                    Kind::Subsingleton
                } else {
                    Kind::Fixed
                };
                kinds.push(k);
            }
            for i in 0..infos.len() {
                if (i + 1..infos.len()).any(|j| infos[j].back.contains(&i) && matches!(kinds[j], Kind::Eq | Kind::Fixed)) {
                    kinds[i] = Kind::Fixed;
                }
            }
            if kinds[0] != Kind::Eq {
                return err("conv: cannot select argument");
            }
            kinds
        } else {
            Self::congr_kinds(&infos)
        };
        let mut changes = Vec::new();
        let mut goals = Vec::new();
        let mut ft = self.m.infer(f)?;
        for i in 0..args.len() {
            if !matches!(self.m.st_ref().get(ft), E::Pi(..)) {
                ft = self.m.whnf(ft);
            }
            let E::Pi(name, _, _, body) = self.m.st_ref().get(ft) else { return err("conv: function expected") };
            ft = self.m.st().instantiate1(body, args[i]);
            if kinds[i] != Kind::Eq || !(arg_zero && i == 0 || !arg_zero && infos[i].explicit) {
                continue;
            }
            let ty = self.m.infer(args[i])?;
            let r = self.m.new_mvar(ty, crate::meta::MKind::Natural);
            let eq = self.mk_eq(args[i], r)?;
            let annotation = self.m.n("_lhsGoal");
            let eq = self.mk_annotation(annotation, eq);
            let tag = if arg_zero {
                tag
            } else {
                let name = self.m.st().names.erase_macro_scopes(name);
                self.m.st().names.append(tag, name)
            };
            let h = self.m.new_mvar_named(eq, crate::meta::MKind::SyntheticOpaque, tag);
            goals.push(h);
            changes.push((i, SRes { expr: r, proof: Some(h) }));
        }
        let mut insts = Vec::new();
        let Some(r) = self.congr_steps(f, args.to_vec(), &infos, &kinds, changes, Some(&mut insts))? else { return err("congruence: failed to synthesize a dependent instance") };
        goals.extend(insts);
        Ok((r, goals))
    }

    /// The type of parameter `k` of `f` given `args` for the earlier ones.
    fn simp_param_type(&mut self, f: Expr, args: &[Expr], k: usize) -> R<Expr> {
        Ok(self.simp_param(f, args, k)?.1)
    }

    /// The binder name and type of parameter `k` of `f` given `args` for the earlier ones.
    fn simp_param(&mut self, f: Expr, args: &[Expr], k: usize) -> R<(Name, Expr)> {
        let mut t = self.m.infer(f)?;
        for &a in args.iter().take(k) {
            if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
                t = self.m.whnf(t);
            }
            let E::Pi(_, _, _, b) = self.m.st_ref().get(t) else { return err("simp: function expected") };
            t = self.m.st().instantiate1(b, a);
        }
        if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
            t = self.m.whnf(t);
        }
        let E::Pi(n, _, d, _) = self.m.st_ref().get(t) else { return err("simp: function expected") };
        Ok((n, d))
    }

    /// The proof argument `k` cast along `h : args[i] = b`: `@Eq.ndrec _ args[i] (fun x => T x) args[k] b h`,
    /// where `T x` is the type of parameter `k` with `args[i] := x` and `x` is named as parameter `i`
    /// (Lean's `mkCast` substitutes the congruence hypothesis's variable, which has that name).
    fn cast_dep_proof(&mut self, f: Expr, args: &[Expr], i: usize, k: usize, b: Expr, h: Expr) -> R<Expr> {
        let alpha = self.m.infer(args[i])?;
        let xn = self.simp_param(f, args, i)?.0;
        let saved = self.m.lctx();
        let motive = (|| {
            let xv = self.m.push_local(xn, alpha, None, BI::Default, false);
            let mut a = args.to_vec();
            a[i] = xv;
            let t = self.simp_param_type(f, &a, k)?;
            self.m.mk_lambda(&[xv], t)
        })();
        self.m.set_lctx(saved);
        let motive = motive?;
        let u2 = self.m.get_level(alpha)?;
        Ok(self.mk_const_app("Eq.ndrec", &[crate::level::LevelStore::ZERO, u2], &[alpha, args[i], motive, args[k], b, h]))
    }

    /// `fun x => f args[i := x]`.
    fn abstract_arg(&mut self, f: Expr, args: &[Expr], i: usize) -> R<Expr> {
        let ty = self.m.infer(args[i])?;
        let x = self.m.n("x");
        let saved = self.m.lctx();
        let xv = self.m.push_local(x, ty, None, BI::Default, false);
        let mut a = args.to_vec();
        a[i] = xv;
        let body = self.m.st().apps(f, &a);
        let r = self.m.mk_lambda(&[xv], body);
        self.m.set_lctx(saved);
        r
    }

    fn subsingleton_eq_at(&mut self, ty: Expr, a: Expr, b: Expr) -> R<Expr> {
        let u = self.m.get_level(ty)?;
        let sub = self.mk_const_app("Subsingleton", &[u], &[ty]);
        let Some(inst) = self.m.synth_instance(sub)? else { return err(format!("failed to synthesize {}", self.show(sub))) };
        Ok(self.mk_const_app("Subsingleton.elim", &[u], &[ty, inst, a, b]))
    }

    /// `f cur = f next` where `next` changes argument `i` (by `h : cur[i] = b`) and the `Decidable`
    /// instances and proofs `deps` that depend on it: `@Eq.ndrec _ a (fun x => ∀ ds, f cur = f cur[i := x, deps := ds])
    /// base b h next[deps]`, the base case equating the instances by `Subsingleton.elim` and the
    /// proofs by proof irrelevance.
    #[allow(clippy::too_many_arguments)]
    fn dep_inst_step(&mut self, f: Expr, cur: &[Expr], i: usize, b: Expr, h: Expr, deps: &[usize], kinds: &[Kind], next: &[Expr]) -> R<Expr> {
        let lhs = self.m.st().apps(f, cur);
        let alpha = self.m.infer(cur[i])?;
        let saved = self.m.lctx();
        let r = (|| {
            // The motive.
            let xn = self.m.n("x");
            let xv = self.m.push_local(xn, alpha, None, BI::Default, false);
            let mut a = cur.to_vec();
            a[i] = xv;
            let mut ds = Vec::new();
            for &k in deps {
                let d = self.simp_param_type(f, &a, k)?;
                let dn = self.m.n("inst");
                let dv = self.m.push_local(dn, d, None, BI::Inst, false);
                a[k] = dv;
                ds.push(dv);
            }
            let rhs = self.m.st().apps(f, &a);
            let eq = self.mk_eq(lhs, rhs)?;
            let body = self.m.mk_forall(&ds, eq)?;
            let motive = self.m.mk_lambda(&[xv], body)?;
            self.m.set_lctx(saved);
            // The base case at `x := cur[i]`.
            let mut a = cur.to_vec();
            let mut ds = Vec::new();
            for &k in deps {
                let d = self.simp_param_type(f, &a, k)?;
                let dn = self.m.n("inst");
                let dv = self.m.push_local(dn, d, None, BI::Inst, false);
                ds.push((k, dv));
            }
            let mut p: Option<Expr> = None;
            for &(k, dv) in &ds {
                if kinds[k] == Kind::Cast {
                    a[k] = dv;
                    continue;
                }
                let lam = self.abstract_arg(f, &a, k)?;
                // At the parameter's type, which the current instance has up to unfolding: a rewrite without a proof
                // leaves the instance as it was (Lean's congruence theorems bind both instances at that type).
                let d = self.m.infer(dv)?;
                let el = self.subsingleton_eq_at(d, a[k], dv)?;
                let step = self.mk_congr_arg(lam, el)?;
                p = Some(match p {
                    None => step,
                    Some(q) => self.mk_eq_trans(q, step)?,
                });
                a[k] = dv;
            }
            let base = match p {
                Some(p) => p,
                None => self.mk_refl(lhs)?,
            };
            let xs: Vec<Expr> = ds.iter().map(|&(_, dv)| dv).collect();
            let base = self.m.mk_lambda(&xs, base)?;
            self.m.set_lctx(saved);
            let u2 = self.m.get_level(alpha)?;
            let rec = self.mk_const_app("Eq.ndrec", &[crate::level::LevelStore::ZERO, u2], &[alpha, cur[i], motive, base, b, h]);
            let new_insts: Vec<Expr> = deps.iter().map(|&k| next[k]).collect();
            Ok(self.m.st().apps(rec, &new_insts))
        })();
        self.m.set_lctx(saved);
        r
    }

    fn simp_lambda(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut xs = Vec::new();
            let mut b = e;
            while let E::Lam(x, bi, d, body) = self.m.st_ref().get(b) {
                let d = self.m.st().instantiate_rev(d, &xs);
                let d = self.dsimp(ctx, d)?;
                let xv = self.m.push_local(x, d, None, bi, false);
                xs.push(xv);
                b = body;
            }
            let body = self.m.st().instantiate_rev(b, &xs);
            let r = self.with_new_lemmas(ctx, &xs, |me, ctx| me.simp(ctx, body))?;
            let e_new = self.m.mk_lambda(&xs, r.expr)?;
            let proof = match r.proof {
                None => None,
                Some(h) => {
                    let mut p = h;
                    for &x in xs.iter().rev() {
                        let lam = self.m.mk_lambda(&[x], p)?;
                        p = self.mk_funext(lam)?;
                    }
                    Some(p)
                }
            };
            Ok(SRes { expr: e_new, proof })
        })();
        self.m.set_lctx(saved);
        r
    }

    /// Lean's `simpLet`: a `have` telescope simplified by `simp_have_telescope`; a `let` made a `have` where its
    /// body does not depend on its value (`letToHave`), else only `dsimp`ed.
    fn simp_let(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        if let E::Let(_, _, _, _, true) = self.m.st_ref().get(e) {
            return self.simp_have_telescope(ctx, e);
        }
        let e2 = self.let_to_have(e)?;
        if let E::Let(_, _, _, _, true) = self.m.st_ref().get(e2) {
            return self.simp_have_telescope(ctx, e2);
        }
        Ok(SRes { expr: self.dsimp(ctx, e2)?, proof: None })
    }

    /// Lean's `simpHaveTelescope`: the values of the `have`s of `e` simplified (only `dsimp`ed for those the body's
    /// type mentions), then the body; unused `have`s dropped in the same pass when unused `let`s are zeta-reduced.
    /// The proof is in Lean's `(fun x => b) v` form, with type hints back to the `have` form.
    fn simp_have_telescope(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        let saved = self.m.lctx();
        let r = (|| {
            let mut xs: Vec<Expr> = Vec::new();
            let mut decls: Vec<(Name, Expr, Expr, crate::level::Level)> = Vec::new();
            let mut cur = e;
            while let E::Let(n, t, v, b, true) = self.m.st_ref().get(cur) {
                let t = self.m.st().instantiate_rev(t, &xs);
                let v = self.m.st().instantiate_rev(v, &xs);
                let lvl = self.m.get_level(t)?;
                decls.push((n, t, v, lvl));
                xs.push(self.m.push_local(n, t, Some(v), BI::Default, true));
                cur = b;
            }
            let body = self.m.st().instantiate_rev(cur, &xs);
            let body_ty = self.m.infer(body)?;
            let u = self.m.get_level(body_ty)?;
            let fixed: Vec<bool> = xs.iter().map(|&x| self.has_fvar_occ(body_ty, x)).collect();
            // `zetaUnused` (off in the neutral configuration) eliminates transitively unused `have`s in one pass.
            let mut used = vec![true; xs.len()];
            if !ctx.cfg.neutral {
                used = xs.iter().map(|&x| self.has_fvar_occ(body, x)).collect();
                for i in (0..xs.len()).rev() {
                    if used[i] {
                        let (_, t, v, _) = decls[i];
                        for j in 0..i {
                            if self.has_fvar_occ(t, xs[j]) || self.has_fvar_occ(v, xs[j]) {
                                used[j] = true;
                            }
                        }
                    }
                }
            }
            let r = self.simp_have_aux(ctx, &xs, &decls, &fixed, &used, body, body_ty, u, 0)?;
            if !r.modified {
                return Ok(SRes::same(e));
            }
            let eq_init = self.mk_const_app("Eq", &[u], &[r.ty, r.init, r.expr]);
            let zero = crate::level::LevelStore::ZERO;
            let inner = self.mk_const_app("id", &[zero], &[eq_init, r.proof]);
            let eq_res = self.mk_const_app("Eq", &[u], &[r.ty, e, r.result]);
            let proof = self.mk_const_app("id", &[zero], &[eq_res, inner]);
            Ok(SRes { expr: r.result, proof: Some(proof) })
        })();
        self.m.set_lctx(saved);
        r
    }

    fn has_fvar_occ(&mut self, e: Expr, x: Expr) -> bool {
        let id = self.m.fvar_id(x);
        self.depends_on(e, id)
    }

    /// `simpHaveTelescopeAux` from `have` `i` on: terms over the locals of the earlier `have`s.
    #[allow(clippy::too_many_arguments)]
    fn simp_have_aux(
        &mut self,
        ctx: &mut SimpCtx,
        xs: &[Expr],
        decls: &[(Name, Expr, Expr, crate::level::Level)],
        fixed: &[bool],
        used: &[bool],
        body: Expr,
        body_ty: Expr,
        u: crate::level::Level,
        i: usize,
    ) -> R<HaveRes> {
        if i == xs.len() {
            let r = self.simp(ctx, body)?;
            if self.eqv(ctx, r.expr, body) {
                let proof = self.mk_const_app("Eq.refl", &[u], &[body_ty, body]);
                return Ok(HaveRes { expr: body, ty: body_ty, init: body, result: body, proof, modified: false });
            }
            let proof = match r.proof {
                Some(p) => p,
                None => self.mk_const_app("Eq.refl", &[u], &[body_ty, r.expr]),
            };
            return Ok(HaveRes { expr: r.expr, ty: body_ty, init: body, result: r.expr, proof, modified: true });
        }
        let x = xs[i];
        let (n, t, v, lt) = decls[i];
        let lam = |me: &mut Self, b: Expr| {
            let id = me.m.fvar_id(x);
            let b = me.m.st().abstract_fvars(b, &[id]);
            me.m.st().lam(n, BI::Default, t, b)
        };
        let have = |me: &mut Self, v: Expr, b: Expr| {
            let id = me.m.fvar_id(x);
            let b = me.m.st().abstract_fvars(b, &[id]);
            me.m.st().mk(E::Let(n, t, v, b, true))
        };
        let us = [lt, u];
        if !used[i] {
            let rb = self.simp_have_aux(ctx, xs, decls, fixed, used, body, body_ty, u, i + 1)?;
            let init_l = lam(self, rb.init);
            let init = self.m.st().app(init_l, v);
            let proof = if rb.modified {
                let pl = lam(self, rb.proof);
                self.mk_const_app("have_unused_dep'", &us, &[t, rb.ty, v, init_l, rb.expr, pl])
            } else {
                let refl = self.mk_const_app("Eq.refl", &[u], &[rb.ty, rb.expr]);
                self.mk_const_app("have_unused'", &us, &[t, rb.ty, v, rb.expr, rb.expr, refl])
            };
            return Ok(HaveRes { expr: rb.expr, ty: rb.ty, init, result: rb.result, proof, modified: true });
        }
        if fixed[i] {
            let v2 = self.dsimp(ctx, v)?;
            let rb = self.with_new_lemmas(ctx, &[x], |me, ctx| me.simp_have_aux(ctx, xs, decls, fixed, used, body, body_ty, u, i + 1))?;
            let (el, tl, il) = (lam(self, rb.expr), lam(self, rb.ty), lam(self, rb.init));
            let expr = self.m.st().app(el, v2);
            let ty = self.m.st().app(tl, v2);
            let init = self.m.st().app(il, v);
            let result = have(self, v2, rb.result);
            if rb.modified {
                let pl = lam(self, rb.proof);
                let proof = self.mk_const_app("have_body_congr_dep'", &us, &[t, tl, v2, il, el, pl]);
                return Ok(HaveRes { expr, ty, init, result, proof, modified: true });
            }
            let proof = self.mk_const_app("Eq.refl", &[u], &[ty, expr]);
            return Ok(HaveRes { expr, ty, init, result, proof, modified: v2 != v });
        }
        let rv = self.simp(ctx, v)?;
        let val_modified = rv.expr != v;
        let v2 = rv.expr;
        let vproof = match rv.proof {
            Some(p) => p,
            None => self.mk_const_app("Eq.refl", &[lt], &[t, v2]),
        };
        let rb = self.with_new_lemmas(ctx, &[x], |me, ctx| me.simp_have_aux(ctx, xs, decls, fixed, used, body, body_ty, u, i + 1))?;
        let (el, il) = (lam(self, rb.expr), lam(self, rb.init));
        let expr = self.m.st().app(el, v2);
        let ty = rb.ty;
        let init = self.m.st().app(il, v);
        let result = have(self, v2, rb.result);
        let (proof, modified) = match (val_modified, rb.modified) {
            (false, false) => (self.mk_const_app("Eq.refl", &[u], &[ty, expr]), false),
            (true, false) => (self.mk_const_app("have_val_congr'", &us, &[t, ty, v, v2, il, vproof]), true),
            (false, true) => {
                let pl = lam(self, rb.proof);
                (self.mk_const_app("have_body_congr'", &us, &[t, ty, v, il, el, pl]), true)
            }
            (true, true) => {
                let pl = lam(self, rb.proof);
                (self.mk_const_app("have_congr'", &us, &[t, ty, v, v2, il, el, vproof, pl]), true)
            }
        };
        Ok(HaveRes { expr, ty, init, result, proof, modified })
    }

    /// Lean's `withNewLemmas`: under `contextual`, `f` with the proofs among `xs` added as local
    /// theorems and a fresh cache, both restored after; otherwise a fresh cache when the discharger is not
    /// well behaved (a tactic, which may use the new variables: Lean's `wellBehavedDischarge := false`).
    fn with_new_lemmas<T>(&mut self, ctx: &mut SimpCtx, xs: &[Expr], f: impl FnOnce(&mut Self, &mut SimpCtx) -> R<T>) -> R<T> {
        if !ctx.cfg.contextual {
            if ctx.disch.is_none() {
                return f(self, ctx);
            }
            let cache = std::mem::take(&mut ctx.cache);
            let dsimp_cache = std::mem::take(&mut ctx.dsimp_cache);
            let out = f(self, ctx);
            ctx.cache = cache;
            ctx.dsimp_cache = dsimp_cache;
            return out;
        }
        let start = ctx.local.len();
        let cache = std::mem::take(&mut ctx.cache);
        let dsimp_cache = std::mem::take(&mut ctx.dsimp_cache);
        let mut r = Ok(());
        for &x in xs {
            if self.m.is_proof(x) {
                let origin = super::simp_stats::Origin::Fvar(self.m.fvar_id(x));
                r = self.add_hyp_thm_as(ctx, x, false, false, origin, DEFAULT_PRIO);
                if r.is_err() {
                    break;
                }
            }
        }
        let out = r.and_then(|()| f(self, ctx));
        for i in (start..ctx.local.len()).rev() {
            let keys = ctx.local[i].keys.clone();
            ctx.local_post.pop(&keys, i as u32);
        }
        ctx.local.truncate(start);
        ctx.cache = cache;
        ctx.dsimp_cache = dsimp_cache;
        out
    }

    /// Lean's `simpArrow` under `contextual`: `q` simplified with `h : p'` as a local theorem, by
    /// `implies_congr_ctx`, or `implies_dep_congr_ctx` when the result mentions `h`.
    fn simp_arrow_ctx(&mut self, ctx: &mut SimpCtx, x: Name, p: Expr, q: Expr, rp: SRes) -> R<SRes> {
        let saved = self.m.lctx();
        let r = (|| {
            let h = self.m.push_local(x, rp.expr, None, BI::Default, false);
            let rq = self.with_new_lemmas(ctx, &[h], |me, ctx| me.simp(ctx, q))?;
            let u = self.m.get_level(p)?;
            let v = self.m.get_level(q)?;
            let Some(hq) = rq.proof else {
                let e_new = self.m.st().pi(x, BI::Default, rp.expr, rq.expr);
                if rp.proof.is_none() {
                    return Ok(SRes { expr: e_new, proof: None });
                }
                let hp = self.get_proof(rp)?;
                let hq = self.get_proof(rq)?;
                let proof = self.mk_const_app("implies_congr", &[u, v], &[p, rp.expr, q, rq.expr, hp, hq]);
                return Ok(SRes { expr: e_new, proof: Some(proof) });
            };
            let hp = self.get_proof(rp)?;
            let hq = self.m.mk_lambda(&[h], hq)?;
            let hid = self.m.fvar_id(h);
            if self.depends_on(rq.expr, hid) {
                let e_new = self.m.mk_forall(&[h], rq.expr)?;
                let q2 = self.m.mk_lambda(&[h], rq.expr)?;
                let proof = self.mk_const_app("implies_dep_congr_ctx", &[], &[p, rp.expr, q, hp, q2, hq]);
                Ok(SRes { expr: e_new, proof: Some(proof) })
            } else {
                let e_new = self.m.st().pi(x, BI::Default, rp.expr, rq.expr);
                let proof = self.mk_const_app("implies_congr_ctx", &[], &[p, rp.expr, q, rq.expr, hp, hq]);
                Ok(SRes { expr: e_new, proof: Some(proof) })
            }
        })();
        self.m.set_lctx(saved);
        r
    }

    /// `funext (fun x => h)` for `h : f x = g x` (`mkFunExt`, which is `mkAppM`: `β`, `f` and `g` are assigned by
    /// unifying with `funext`'s `∀ x, f x = g x`, as functions of its binder `x`).
    fn mk_funext(&mut self, lam: Expr) -> R<Expr> {
        let E::Lam(x, bi, d, hb) = self.m.st_ref().get(lam) else { return err("funext: lambda expected") };
        let saved = self.m.lctx();
        let xv = self.m.push_local(x, d, None, bi, false);
        let h = self.m.st().instantiate1(hb, xv);
        let ht = self.m.infer(h)?;
        let Some((bt, fx, gx, _)) = self.eq_parts(ht) else { return err("funext: equality expected") };
        let lemma_x = self.m.n("x");
        let motive = |me: &mut Self, e: Expr| -> R<Expr> {
            let l = me.m.mk_lambda(&[xv], e)?;
            let E::Lam(_, _, t, b) = me.m.st_ref().get(l) else { unreachable!("a lambda") };
            Ok(me.m.st().lam(lemma_x, BI::Default, t, b))
        };
        let f = motive(self, fx)?;
        let g = motive(self, gx)?;
        let beta = motive(self, bt)?;
        self.m.set_lctx(saved);
        let u = self.m.get_level(d)?;
        let saved = self.m.lctx();
        let xv = self.m.push_local(x, d, None, bi, false);
        let bb = match self.m.st_ref().get(beta) {
            E::Lam(_, _, _, b) => b,
            _ => beta,
        };
        let btx = self.m.st().instantiate1(bb, xv);
        let v = self.m.get_level(btx)?;
        self.m.set_lctx(saved);
        Ok(self.mk_const_app("funext", &[u, v], &[d, beta, f, g, lam]))
    }

    fn simp_forall(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<SRes> {
        let E::Pi(x, bi, d, b) = self.m.st_ref().get(e) else { unreachable!() };
        if self.m.st_ref().ex.lbr(b) == 0 {
            // `p → q`.
            let rp = self.simp(ctx, d)?;
            if ctx.cfg.contextual && self.m.is_prop(d) && self.m.is_prop(b) {
                return self.simp_arrow_ctx(ctx, x, d, b, rp);
            }
            let rq = self.simp(ctx, b)?;
            let e_new = self.m.st().pi(x, bi, rp.expr, rq.expr);
            if rp.proof.is_none() && rq.proof.is_none() {
                return Ok(SRes { expr: e_new, proof: None });
            }
            let hp = self.get_proof(rp)?;
            let hq = self.get_proof(rq)?;
            let (p1, p2, q1, q2) = (d, rp.expr, b, rq.expr);
            let u = self.m.get_level(p1)?;
            let v = self.m.get_level(q1)?;
            let proof = self.mk_const_app("implies_congr", &[u, v], &[p1, p2, q1, q2, hp, hq]);
            return Ok(SRes { expr: e_new, proof: Some(proof) });
        }
        if !self.m.is_prop(e) {
            return Ok(SRes { expr: self.dsimp(ctx, e)?, proof: None });
        }
        // A proposition's domain that simplifies: `forall_prop_domain_congr`, the body taking the new binder through
        // `h₁.substr`.
        if self.m.is_prop(d) {
            let rd = self.simp(ctx, d)?;
            if let Some(h1) = rd.proof {
                let (p1, p2) = (d, rd.expr);
                let q1 = self.m.st().lam(x, bi, p1, b);
                let saved = self.m.lctx();
                let r = (|| {
                    let a = self.m.push_local(x, p2, None, bi, false);
                    let prop = self.m.st().prop();
                    let one = self.m.st().lv.one();
                    let v = self.m.st().bvar(0);
                    let xn = self.m.n("x");
                    let motive = self.m.st().lam(xn, BI::Default, prop, v);
                    let substr = self.mk_const_app("Eq.substr", &[one], &[prop, motive, p2, p1, h1, a]);
                    let q = self.m.st().instantiate1(b, substr);
                    let rb = self.with_new_lemmas(ctx, &[a], |me, ctx| me.simp(ctx, q))?;
                    let rb_expr = rb.expr;
                    let hb = self.get_proof(rb)?;
                    let h2 = self.m.mk_lambda(&[a], hb)?;
                    let q2 = self.m.mk_lambda(&[a], rb_expr)?;
                    let result = self.m.mk_forall(&[a], rb_expr)?;
                    let proof = self.mk_const_app("forall_prop_domain_congr", &[], &[p1, p2, q1, q2, h1, h2]);
                    Ok(SRes { expr: result, proof: Some(proof) })
                })();
                self.m.set_lctx(saved);
                return r;
            }
        }
        let d = self.dsimp(ctx, d)?;
        let saved = self.m.lctx();
        let r = (|| {
            let xv = self.m.push_local(x, d, None, bi, false);
            let body = self.m.st().instantiate1(b, xv);
            let rb = self.with_new_lemmas(ctx, &[xv], |me, ctx| me.simp(ctx, body))?;
            let e_new = self.m.mk_forall(&[xv], rb.expr)?;
            match rb.proof {
                None => Ok(SRes { expr: e_new, proof: None }),
                Some(h) => {
                    // `mkForallCongr` is `mkAppM`: `p` and `q` are assigned by unifying with `forall_congr`'s
                    // `∀ a, p a = q a`, as functions of its binder `a`.
                    let a = self.m.n("a");
                    let motive = |me: &mut Self, e: Expr| -> R<Expr> {
                        let l = me.m.mk_lambda(&[xv], e)?;
                        let E::Lam(_, _, t, b) = me.m.st_ref().get(l) else { unreachable!("a lambda") };
                        Ok(me.m.st().lam(a, BI::Default, t, b))
                    };
                    let ht = self.m.infer(h)?;
                    let ht = self.m.instantiate_mvars(ht);
                    let Some((_, lhs, rhs)) = self.match_eq(ht) else { return err("forall congruence: equality proof expected") };
                    let p = motive(self, lhs)?;
                    let q = motive(self, rhs)?;
                    let hl = self.m.mk_lambda(&[xv], h)?;
                    let u = self.m.get_level(d)?;
                    Ok(SRes { expr: e_new, proof: Some(self.mk_const_app("forall_congr", &[u], &[d, p, q, hl])) })
                }
            }
        })();
        self.m.set_lctx(saved);
        r
    }

    // Rewriting.

    /// `rewrite?` with the pre or post theorems of every set, then the local ones: the first that
    /// applies, by priority.
    pub(super) fn rewrite(&mut self, ctx: &mut SimpCtx, e: Expr, post: bool, rfl_only: bool) -> R<Option<SRes>> {
        // Lean's `simpTheorems` array: the first set and the arguments share one tree, the other
        // sets follow.
        let sets = ctx.sets.clone();
        for gi in 0..sets.len().max(1) {
            // (the set and theorem, or the local theorem; extra arguments; priority; keys)
            let mut cands: Vec<(Option<Name>, u32, u32, u32, Vec<crate::meta::discr::Key>)> = Vec::new();
            if let Some(&set) = sets.get(gi)
                && let Some(s) = self.m.info().simp_set(set)
            {
                let (trie, added, from) = (s.trie(post), s.added_trie(post).map(|t| t as *const Trie), s.added_from());
                let mut found = match trie {
                    Some(t) => self.with_simp_index(|me| me.m.dt_get_match_with_extra(&t, e))?,
                    None => Vec::new(),
                };
                let mapped = found.len();
                if let Some(t) = added {
                    // SAFETY: what the run added to the set is not modified while rewriting.
                    let more = self.with_simp_index(|me| me.m.dt_get_match_with_extra(unsafe { &*t }, e))?;
                    found.extend(more.into_iter().map(|(i, extra)| (from + i, extra)));
                }
                let merge = mapped > 0 && found.len() > mapped;
                let s = self.m.info().simp_set(set).expect("the set");
                for (i, extra) in found {
                    let t = s.thm(i);
                    if !self.m.visible_entry(t.module, t.origin) {
                        continue;
                    }
                    cands.push((Some(set), i, extra, t.prio, s.keys(i)));
                }
                if merge {
                    // The set's one tree in Lean: by extra arguments, then in the order of its depth-first traversal,
                    // the mapped entries before the run's at the same node.
                    cands.sort_by(|a, b| a.2.cmp(&b.2).then_with(|| crate::meta::discr::dfs_order(&a.4, &b.4)));
                }
            }
            if gi == 0 {
                let trie: *const Trie = if post { &ctx.local_post } else { &ctx.local_pre };
                // SAFETY: `ctx.local_*` are not modified while rewriting.
                let found = self.with_simp_index(|me| me.m.dt_get_match_with_extra(unsafe { &*trie }, e))?;
                if self.trace_simp && !found.is_empty() {
                    eprintln!("  local candidates {} for {}", found.len(), self.show(e));
                }
                let merge = !cands.is_empty() && !found.is_empty();
                for (i, extra) in found {
                    let l = &ctx.local[i as usize];
                    // `insertVal`: an argument with the proof of one of the set's theorems replaces that
                    // entry in place.
                    let same = cands.iter().position(|c| {
                        c.0.is_some_and(|set| matches!(l.proof, LocalProof::Const(p) if p == self.m.info().simp_set(set).expect("the set").thm(c.1).proof)) && c.2 == extra
                    });
                    let cand = (None, i, extra, l.prio, l.keys.clone());
                    match same {
                        Some(k) => cands[k] = cand,
                        None => cands.push(cand),
                    }
                }
                if merge {
                    // `getMatchWithExtra` on the shared tree: by extra arguments, then in the order
                    // of its depth-first traversal (wildcards first), the set's entries before the
                    // arguments at the same node.
                    cands.sort_by(|a, b| a.2.cmp(&b.2).then_with(|| crate::meta::discr::dfs_order(&a.4, &b.4)));
                }
            }
            cands.sort_by(|a, b| b.3.cmp(&a.3));
            for (set, i, extra, _, _) in cands {
                if let Some(set) = set {
                    let (origin, inv, proof, perm, rfl, scope, erased) = {
                        let t = self.m.info().simp_set(set).expect("the set").thm(i);
                        (t.origin, t.inv, t.proof, t.perm, t.rfl, t.scope, t.erased)
                    };
                    let rfl = self.rfl_or_backward(rfl, LocalProof::Const(proof));
                    if erased || ctx.erased.contains(&origin) || ctx.erased_dir.contains(&(origin, inv)) || (rfl_only && !rfl) {
                        continue;
                    }
                    if let Some(ns) = scope
                        && !self.scope.active.contains(&ns)
                    {
                        continue;
                    }
                    if self.m.find(proof).is_none() {
                        continue;
                    }
                    let key = (proof, extra, e);
                    let mvar_free = !ctx.cfg.neutral && ctx.cfg.iota && !ctx.cfg.zeta_delta && ctx.unfold_fvars.is_empty() && !self.m.st_ref().ex.has_any_mvar(e);
                    self.sync_simp_reducibility();
                    if mvar_free && self.simp_unify_failed.contains(&key) {
                        continue;
                    }
                    self.simp_last_unify_failed = false;
                    let o = super::simp_stats::Origin::Decl { name: origin, post, inv };
                    self.record_tried_simp_theorem(ctx, &o);
                    if let Some(r) = self.try_theorem(ctx, e, LocalProof::Const(proof), perm, rfl, extra)? {
                        self.record_simp_theorem(ctx, o);
                        return Ok(Some(r));
                    }
                    if mvar_free && self.simp_last_unify_failed {
                        self.simp_unify_failed.insert(key);
                    }
                } else {
                    let (proof, perm, rfl, origin) = {
                        let t = &ctx.local[i as usize];
                        (t.proof, t.perm, t.rfl, t.origin.clone())
                    };
                    let rfl = self.rfl_or_backward(rfl, proof);
                    if rfl_only && !rfl || self.origin_erased(ctx, &origin) {
                        continue;
                    }
                    self.record_tried_simp_theorem(ctx, &origin);
                    if let Some(r) = self.try_theorem(ctx, e, proof, perm, rfl, extra)? {
                        self.record_simp_theorem(ctx, origin);
                        return Ok(Some(r));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Lean's `SimpTheorems.isErased`: an erased declaration (an equation theorem with its definition), hypothesis
    /// or other origin.
    fn origin_erased(&self, ctx: &SimpCtx, o: &super::simp_stats::Origin) -> bool {
        use super::simp_stats::Origin;
        match *o {
            Origin::Decl { name, .. } => ctx.erased.contains(&name) || self.is_eqn_thm(name).is_some_and(|d| ctx.erased.contains(&d)),
            Origin::Fvar(x) => ctx.erased_fvars.contains(&x),
            Origin::Stx { id, .. } | Origin::Other(id) => ctx.erased.contains(&id),
        }
    }

    /// `thm.rfl || (backward.defeqAttrib.useBackward && thm.backwardRfl)`, which decides both whether `dsimp` may
    /// use a theorem and whether its proof is left implicit (`useImplicitDefEqProof`); a theorem with a constant
    /// proof is `backwardRfl` when that constant has the `backward_defeq` tag (`isBackwardRflProof`).
    fn rfl_or_backward(&self, rfl: bool, proof: LocalProof) -> bool {
        rfl || (self.m.opts().defeq_use_backward && matches!(proof, LocalProof::Const(n) if self.m.info().backward_defeq.contains(&n)))
    }

    /// Lean's `tryTheoremWithExtraArgs?`: unify the theorem's left side with `e` (less `extra`
    /// trailing arguments) at reducible transparency, synthesize and discharge its hypotheses.
    fn try_theorem(&mut self, ctx: &mut SimpCtx, e: Expr, proof: LocalProof, perm: bool, rfl: bool, extra: u32) -> R<Option<SRes>> {
        let (f, args) = self.m.st_ref().app_args(e);
        let k = args.len() - extra as usize;
        let core = self.m.st().apps(f, &args[..k]);
        let extra_args: Vec<Expr> = args[k..].to_vec();
        let result = self.with_new_mctx_depth(|me| {
            let val = me.local_proof(proof)?;
            me.try_theorem_core(ctx, core, val, perm, rfl)
        })?;
        let Some(mut r) = result else { return Ok(None) };
        for a in extra_args {
            r = self.congr_fun_res(r, a)?;
        }
        Ok(Some(r))
    }

    /// `withSimpMetaConfig` at the simplifier's matching points. Synthesis and dischargers
    /// outside the comparison use their enclosing configuration.
    fn simp_def_eq(&mut self, cfg: &SimpCfg, lhs: Expr, rhs: Expr) -> R<bool> {
        let old = *self.m.cfg_mut();
        let c = self.m.cfg_mut();
        c.no_beta = cfg.neutral;
        c.no_iota = !cfg.iota;
        c.no_zeta = cfg.neutral;
        c.no_zeta_have = false;
        c.no_zeta_unused = !cfg.zeta_unused;
        c.proj_none = cfg.neutral;
        c.proj_i = false;
        c.proj_yes = false;
        let result = self.m.with_transparency(T::Reducible, |m| m.is_def_eq(lhs, rhs));
        *self.m.cfg_mut() = old;
        result
    }

    fn try_theorem_core(&mut self, ctx: &mut SimpCtx, e: Expr, val: Expr, perm: bool, rfl: bool) -> R<Option<SRes>> {
        // A constant at fresh universe levels over an inductive conclusion: its type's levels and binders are
        // substituted together.
        let raw = match self.m.st_ref().get(val) {
            E::Const(c, us) => self.m.find(c).filter(|ci| !ci.lparams.is_empty()).map(|ci| (ci.ty, ci.lparams.clone(), us)),
            _ => None,
        };
        let raw = raw.and_then(|(t, ps, us)| self.binders_over_inductive(t).map(|n| (t, ps, us, n)));
        let (ms, _, ty) = match raw {
            Some((t, ps, us, n)) => {
                let us: Vec<Level> = self.m.st_ref().lv.list_get(us).to_vec();
                self.meta_telescope_lparams(t, n, &ps, &us)
            }
            None => {
                let ty = self.m.infer(val)?;
                let ty = self.m.instantiate_mvars(ty);
                let n = self.expected_num_args(ty).0;
                self.meta_telescope(ty, n)
            }
        };
        let ty = self.m.instantiate_mvars(ty);
        let ty = self.m.whnf(ty);
        let Some((_, lhs, rhs0, _)) = self.eq_parts(ty) else { return Ok(None) };
        let ok = self.simp_def_eq(&ctx.cfg, lhs, e)?;
        if self.trace_simp {
            eprintln!("  try {} =?= {} : {}", self.show(lhs), self.show(e), ok);
        }
        if !ok {
            self.simp_last_unify_failed = true;
            return Ok(None);
        }
        let args_ok = self.synthesize_args(ctx, &ms)?;
        // Discharging may have run simp again, which sets the flag for its own theorems.
        self.simp_last_unify_failed = false;
        if !args_ok {
            return Ok(None);
        }
        let rhs = self.m.instantiate_mvars(rhs0);
        // `Simp.tryTheoremCore`: a theorem's `binderNameHint`s resolved in its instance.
        let hint = self.m.n("binderNameHint");
        let rhs = if self.mentions_any(ty, &[hint]) { self.resolve_binder_name_hint(rhs) } else { rhs };
        let e_i = self.m.instantiate_mvars(e);
        if e_i == rhs {
            return Ok(None);
        }
        if perm && !self.ac_lt(rhs, e)? {
            return Ok(None);
        }
        // `useImplicitDefEqProof`.
        let proof = if rfl && ctx.cfg.implicit_def_eq_proofs {
            None
        } else {
            let p = self.m.st().apps(val, &ms);
            let p = self.m.instantiate_mvars(p);
            if self.has_assignable_mvar(p) {
                return Ok(None);
            }
            Some(p)
        };
        if self.has_assignable_mvar(rhs) {
            return Ok(None);
        }
        Ok(Some(SRes { expr: rhs, proof }))
    }

    fn smallest_ill_typed(&mut self, p: Expr) -> Expr {
        let (f, args) = self.m.st_ref().app_args(p);
        for &a in &args {
            if self.m.st_ref().ex.lbr(a) == 0 && !self.m.is_type_correct(a) {
                return self.smallest_ill_typed(a);
            }
        }
        let _ = f;
        p
    }

    pub(super) fn local_proof(&mut self, p: LocalProof) -> R<Expr> {
        Ok(match p {
            LocalProof::Term(e, ps) => {
                let ps: Vec<Name> = self.m.st_ref().lv.list_get(ps).iter().map(|&p| match self.m.st_ref().lv.get(p) {
                    crate::level::LNode::Param(n) => n,
                    _ => unreachable!("a local theorem's universe parameters are parameters"),
                }).collect();
                if ps.is_empty() {
                    e
                } else {
                    let us: Vec<Level> = ps.iter().map(|_| self.m.new_lmvar()).collect();
                    self.m.st().instantiate_lparams(e, &ps, &us)
                }
            }
            LocalProof::Const(c) => self.const_fresh_levels(c),
            LocalProof::ConstPre(c, i, inv) => {
                let e = self.const_fresh_levels(c);
                let ps = self.preprocess(e, inv)?;
                ps[i as usize].0
            }
            LocalProof::Eqn1(c) => self.simple_eq_thm(c)?,
        })
    }

    /// Lean's `mkSimpleEqThm`: `f.eq_1 : ∀ xs, f xs = body`, proved by `rfl`, at fresh universe
    /// levels, as the type hint `@id (∀ xs, f xs = body) (fun xs => Eq.refl (f xs))`.
    fn simple_eq_thm(&mut self, c: Name) -> R<Expr> {
        let f = self.const_fresh_levels(c);
        let E::Const(_, us) = self.m.st_ref().get(f) else { unreachable!() };
        let Some(v) = self.m.instantiate_value(c, us) else { return err("simp: a definition without a value") };
        let saved = self.m.lctx();
        let r = (|| {
            let mut xs = Vec::new();
            let mut b = v;
            while let E::Lam(x, bi, d, body) = self.m.st_ref().get(b) {
                let d = self.m.st().instantiate_rev(d, &xs);
                xs.push(self.m.push_local(x, d, None, bi, false));
                b = body;
            }
            let body = self.m.st().instantiate_rev(b, &xs);
            let lhs = self.m.st().apps(f, &xs);
            let eq = self.mk_eq(lhs, body)?;
            let refl = self.mk_eq_refl(lhs)?;
            let ty = self.m.mk_forall(&xs, eq)?;
            let pf = self.m.mk_lambda(&xs, refl)?;
            Ok(self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[ty, pf]))
        })();
        self.m.set_lctx(saved);
        r
    }

    fn const_fresh_levels(&mut self, c: Name) -> Expr {
        let n = self.m.find(c).map_or(0, |ci| ci.lparams.len());
        let us: Vec<Level> = (0..n).map(|_| self.m.new_lmvar()).collect();
        self.m.st().cnst(c, &us)
    }

    /// Lean's `preprocess` of a simp lemma: the proofs of equations a proof `h` stands for, under
    /// its binders: an equation itself (reversed when `inv`), `p ↔ q` as `p = q`, `a ≠ b` and `¬p`
    /// as equations with `False`, a conjunction as its two parts, any other proposition `p` as
    /// `p = True`. Each proof is paired with the normalized statement used for the auxiliary lemma.
    pub(super) fn preprocess(&mut self, h: Expr, inv: bool) -> R<Vec<(Expr, Expr)>> {
        let saved = self.m.lctx();
        // At reducible transparency throughout (`withReducible` / `withSimpGlobalConfig`): `¬p` stays a negation,
        // under binders too.
        let t = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let r = (|| {
            let t = self.m.infer(h)?;
            let t = self.m.instantiate_mvars(t);
            let (xs, body) = self.m.forall_telescope_reducing(t);
            let hx = self.m.st().apps(h, &xs);
            let mut out = Vec::new();
            self.preprocess_go(hx, body, inv, &mut out)?;
            out.into_iter().map(|(p, t)| Ok((self.m.mk_lambda(&xs, p)?, self.m.mk_forall(&xs, t)?))).collect::<R<Vec<_>>>()
        })();
        self.m.set_transparency(t);
        self.m.set_lctx(saved);
        r
    }

    fn preprocess_go(&mut self, e: Expr, t: Expr, inv: bool, out: &mut Vec<(Expr, Expr)>) -> R<()> {
        let t = self.m.whnf_r(t);
        if matches!(self.m.st_ref().get(t), E::Pi(..)) {
            let saved = self.m.lctx();
            let (xs, body) = self.m.forall_telescope_reducing(t);
            let ex = self.m.st().apps(e, &xs);
            let mut inner = Vec::new();
            let r = self.preprocess_go(ex, body, inv, &mut inner);
            let r = r.and_then(|()| inner.into_iter().map(|(p, t)| Ok((self.m.mk_lambda(&xs, p)?, self.m.mk_forall(&xs, t)?))).collect::<R<Vec<_>>>());
            self.m.set_lctx(saved);
            out.extend(r?);
            return Ok(());
        }
        let (f, args) = self.m.st_ref().app_args(t);
        let name = self.m.st_ref().const_name(f).map(|c| self.m.st_ref().names.display(c)).unwrap_or_default();
        let p = match (name.as_str(), args.len()) {
            ("Eq", 3) => {
                if inv {
                    self.mk_eq_symm(e)?
                } else {
                    e
                }
            }
            ("Iff", 2) => {
                if inv {
                    let s = self.mk_const_app("Iff.symm", &[], &[args[0], args[1], e]);
                    self.mk_const_app("propext", &[], &[args[1], args[0], s])
                } else {
                    self.mk_const_app("propext", &[], &[args[0], args[1], e])
                }
            }
            _ if inv => return err("simp: invalid `←` modifier, the lemma is not an equation"),
            ("Ne", 3) => match self.bool_not_eq(args[1], args[2], e) {
                Some(p) => p,
                None => {
                    let eq = self.mk_eq(args[1], args[2])?;
                    self.mk_const_app("eq_false", &[], &[eq, e])
                }
            },
            ("Not", 1) => {
                let (f, xs) = self.m.st_ref().app_args(args[0]);
                let eq = self.m.st_ref().is_const_of(f, self.m.k().eq) && xs.len() == 3;
                match eq.then(|| self.bool_not_eq(xs[1], xs[2], e)).flatten() {
                    Some(p) => p,
                    None => self.mk_const_app("eq_false", &[], &[args[0], e]),
                }
            }
            ("And", 2) => {
                let and = self.m.n("And");
                let l = self.m.st().mk(E::Proj(and, 0, e));
                let r = self.m.st().mk(E::Proj(and, 1, e));
                self.preprocess_go(l, args[0], inv, out)?;
                return self.preprocess_go(r, args[1], inv, out);
            }
            _ => {
                if !self.m.is_prop(t) {
                    return Ok(());
                }
                self.mk_const_app("eq_true", &[], &[t, e])
            }
        };
        let ty = if name == "Eq" && !inv { t } else { self.m.infer(p)? };
        out.push((p, ty));
        Ok(())
    }

    /// `¬(b = true)` as `b = false` (`Bool.of_not_eq_true`), and `¬(b = false)` as `b = true`.
    fn bool_not_eq(&mut self, b: Expr, rhs: Expr, e: Expr) -> Option<Expr> {
        let (t, f) = (self.m.n("Bool.true"), self.m.n("Bool.false"));
        if self.m.st_ref().is_const_of(rhs, t) {
            Some(self.mk_const_app("Bool.of_not_eq_true", &[], &[b, e]))
        } else if self.m.st_ref().is_const_of(rhs, f) {
            Some(self.mk_const_app("Bool.of_not_eq_false", &[], &[b, e]))
        } else {
            None
        }
    }

    fn has_assignable_mvar(&mut self, e: Expr) -> bool {
        self.m.collect_mvars(e).iter().any(|&m| self.m.is_assignable(m))
    }

    /// Lean's `synthesizeArgs`: instances synthesized, propositions discharged.
    fn synthesize_args(&mut self, ctx: &mut SimpCtx, ms: &[Expr]) -> R<bool> {
        // With `tactic.skipAssignedInstances` (its default), an instance argument that unification assigned is
        // kept rather than synthesized again.
        for &x in ms {
            let ty = self.m.infer(x)?;
            let ty = self.m.instantiate_mvars(ty);
            let xi = self.m.instantiate_mvars(x);
            if matches!(self.m.st_ref().get(xi), E::MVar(_)) {
                if self.m.is_class(ty).is_some() && self.synth_arg(x, ty)? {
                    continue;
                }
                if self.m.is_prop(ty) && !self.discharge(ctx, x, ty)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
    fn synth_arg(&mut self, x: Expr, ty: Expr) -> R<bool> {
        match self.m.synth_instance(ty) {
            Ok(Some(v)) => self.m.with_transparency(T::Instances, |m| m.is_def_eq(x, v)),
            Ok(None) | Err(crate::meta::Ex::Stuck) => Ok(false),
            Err(e) => Err(e),
        }
    }

    /// Lean's `discharge?'` with the default discharger: simplify the hypothesis to `True`.
    fn discharge(&mut self, ctx: &mut SimpCtx, x: Expr, ty: Expr) -> R<bool> {
        match self.discharge_proof(ctx, ty)? {
            Some(p) => self.m.is_def_eq(x, p),
            None => Ok(false),
        }
    }

    /// The run's discharger (`Simp.Methods.discharge?`) on the hypothesis `ty`: a proof, found within the discharge
    /// depth with caches of its own.
    pub(crate) fn discharge_proof(&mut self, ctx: &mut SimpCtx, ty: Expr) -> R<Option<Expr>> {
        if ctx.discharge_depth >= ctx.cfg.max_discharge_depth {
            return Ok(None);
        }
        ctx.discharge_depth += 1;
        let cache = std::mem::take(&mut ctx.cache);
        let dsimp_cache = std::mem::take(&mut ctx.dsimp_cache);
        let r = self.discharge_default(ctx, ty);
        ctx.cache = cache;
        ctx.dsimp_cache = dsimp_cache;
        ctx.discharge_depth -= 1;
        r
    }
    fn discharge_default(&mut self, ctx: &mut SimpCtx, ty: Expr) -> R<Option<Expr>> {
        if let Some(h) = ctx.lean_disch.clone() {
            return self.lean_meta_discharge(&h, ctx, ty);
        }
        if let Some((hs, true_)) = ctx.split_disch.clone() {
            // `SplitIf.discharge?`: a hypothesis of the type, or `¬¬a` by one of type `a`; `True` for `split_ifs`.
            let prop = self.m.instantiate_mvars(ty);
            let (nf, na) = self.m.st_ref().app_args(prop);
            let not = self.m.n("Not");
            let not_not = (self.m.st_ref().const_name(nf) == Some(not) && na.len() == 1)
                .then(|| na[0])
                .and_then(|inner| {
                    let (f2, a2) = self.m.st_ref().app_args(inner);
                    (self.m.st_ref().const_name(f2) == Some(not) && a2.len() == 1).then(|| a2[0])
                });
            for &x in hs.iter().rev() {
                let xt = self.m.fdecl(x).ty;
                if self.m.is_def_eq(prop, xt)? {
                    return Ok(Some(self.m.st().fvar(x)));
                }
                if let Some(a) = not_not
                    && self.m.is_def_eq(a, xt)?
                {
                    let xe = self.m.st().fvar(x);
                    return Ok(Some(self.mk_const_app("not_not_intro", &[], &[a, xe])));
                }
            }
            if true_ && self.is_true(prop) {
                return Ok(Some(self.mk_const_app("True.intro", &[], &[])));
            }
            return Ok(None);
        }
        if let Some(tac) = ctx.disch.clone() {
            // Lean's `tacticToDischarge`: the tactic on a goal of the side condition.
            let g = self.m.new_mvar(ty, crate::meta::MKind::SyntheticOpaque);
            let mut gs = vec![self.mvar_id(g)];
            let lctx = self.m.lctx();
            let ok = self.backtracking(&mut gs, |me, gs| {
                me.eval_tactic(&tac, gs)?;
                me.prune(gs);
                if gs.is_empty() { Ok(()) } else { err("discharger: unsolved goals") }
            });
            self.m.set_lctx(lctx);
            // A proof that still has metavariables is no discharge.
            let proof = self.m.instantiate_mvars(g);
            return Ok((ok.is_ok() && !self.m.st_ref().has_mvar(proof)).then_some(proof));
        }
        if ctx.norm_cast == Some(NormCastStep::Up) {
            // `NormCast.prove`: a hypothesis of the type.
            return self.local_of_type(ty);
        }
        // `dischargeDefault?`: the hypothesis of an equation lemma that a case does not apply, by a local of its type
        // (`dischargeUsingAssumption?`) or by unifying its equations (`dischargeEqnThmHypothesis?`); else what simp
        // to `True` finds through `of_eq_true`.
        let e = self.cleanup_annotations(ty);
        if self.is_eqn_thm_hypothesis(e) {
            if let Some(h) = self.local_of_type(e)? {
                return Ok(Some(h));
            }
            if let Some(h) = self.discharge_eqn_thm_hypothesis(e)? {
                return Ok(Some(h));
            }
        }
        let r = self.simp(ctx, e)?;
        if let Some(proof) = self.discharge_rfl(&ctx.cfg, r.expr)? {
            let h = self.get_proof(r)?;
            return Ok(Some(self.mk_const_app("Eq.mpr", &[crate::level::LevelStore::ZERO], &[e, r.expr, h, proof])));
        }
        if self.is_true(r.expr) {
            let h = self.get_proof(r)?;
            return Ok(Some(self.mk_of_eq_true(h)?));
        }
        Ok(None)
    }

    /// Lean's `dischargeRfl`: the conclusion of a quantified premise can determine
    /// a higher-order parameter absent from the left-hand side of the simp lemma.
    fn discharge_rfl(&mut self, cfg: &SimpCfg, ty: Expr) -> R<Option<Expr>> {
        if !self.m.st_ref().has_mvar(ty) {
            return Ok(None);
        }
        let saved = self.m.lctx();
        let (xs, body) = self.m.forall_telescope(ty);
        let result = (|| {
            let st = self.m.st_ref();
            let (f, args) = st.app_args(body);
            let &[t, lhs, rhs] = args.as_slice() else { return Ok(None) };
            if !st.is_const_of(f, self.m.k().eq)
                || ![lhs, rhs].iter().any(|&a| matches!(st.get(st.app_fn(a)), E::MVar(_)))
            {
                return Ok(None);
            }
            if !self.simp_def_eq(cfg, lhs, rhs)? {
                return Ok(None);
            }
            let u = self.m.get_level(t)?;
            let refl = self.mk_const_app("rfl", &[u], &[t, lhs]);
            Ok(Some(self.m.mk_lambda(&xs, refl)?))
        })();
        self.m.set_lctx(saved);
        result
    }

    /// Lean's `dischargeEqnThmHypothesis?`: `∀ xs, eqs → False` proved by introducing its binders and solving each
    /// equation by `unifyEq?` until one closes the goal.
    fn discharge_eqn_thm_hypothesis(&mut self, e: Expr) -> R<Option<Expr>> {
        let mv = self.m.new_mvar(e, crate::meta::MKind::SyntheticOpaque);
        let saved = self.m.save();
        let lctx = self.m.lctx();
        let mut g = self.mvar_id(mv);
        let closed = loop {
            let Ok((xs, g2)) = self.intro_n(g, 1, &[], false, false) else { break false };
            let ty = self.m.fdecl(xs[0]).ty;
            let (f, args) = self.m.st_ref().app_args(ty);
            let is_eq = match self.m.st_ref().const_name(f) {
                Some(c) => (c == self.m.k().eq && args.len() == 3) || (self.m.st_ref().names.display(c) == "HEq" && args.len() == 4),
                None => false,
            };
            if !is_eq {
                g = g2;
                continue;
            }
            match self.unify_eq_pub(g2, xs[0]) {
                Ok(None) => break true,
                Ok(Some(g3)) => g = g3,
                Err(_) => break false,
            }
        };
        self.m.set_lctx(lctx);
        if !closed {
            self.m.restore(saved);
            return Ok(None);
        }
        Ok(Some(self.m.instantiate_mvars(mv)))
    }

    /// Lean's `acLt rhs e .reduceSimpleOnly`: an AC-compatible term order for permutation lemmas, each compared
    /// term first reduced by `DiscrTree.reduce` at reducible transparency without iota or projection reduction.
    pub(super) fn ac_lt(&mut self, a: Expr, b: Expr) -> R<bool> {
        let t = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let (proj_none, no_iota) = (self.m.cfg_mut().proj_none, self.m.cfg_mut().no_iota);
        self.m.cfg_mut().proj_none = true;
        self.m.cfg_mut().no_iota = true;
        let r = self.lpo_lt(a, b);
        self.m.cfg_mut().proj_none = proj_none;
        self.m.cfg_mut().no_iota = no_iota;
        self.m.set_transparency(t);
        Ok(r)
    }
    /// `ACLt.reduce` (`DiscrTree.reduce`): terms under binders stay as they are.
    fn ac_reduce(&mut self, e: Expr) -> Expr {
        if self.m.st_ref().ex.lbr(e) > 0 {
            return e;
        }
        let mut e = e;
        loop {
            let e1 = self.m.whnf_core(e);
            if let Some(e2) = self.m.unfold_definition(e1) {
                e = e2;
            } else if let Some(e2) = super::instances::eta_expanded_strict(self.m.st_ref(), e1) {
                e = e2;
            } else {
                return e1;
            }
        }
    }
    fn ctor_weight(&self, e: Expr) -> u8 {
        match self.m.st_ref().get(e) {
            E::BVar(_) => 0,
            E::FVar(_) => 1,
            E::MVar(_) => 2,
            E::Sort(_) => 3,
            E::Const(..) => 4,
            E::Nat(_) | E::BigNat(_) | E::Str(_) => 5,
            E::MData(..) => 6,
            E::Proj(..) => 7,
            E::App(..) => 8,
            E::Lam(..) => 9,
            E::Pi(..) => 10,
            E::Let(..) => 11,
        }
    }
    fn lpo_lt(&mut self, a: Expr, b: Expr) -> bool {
        if a == b {
            return false;
        }
        // Metadata is ignored.
        if let E::MData(_, x) = self.m.st_ref().get(a) {
            return self.lpo_lt(x, b);
        }
        if let E::MData(_, y) = self.m.st_ref().get(b) {
            return self.lpo_lt(a, y);
        }
        let (a, b) = (self.ac_reduce(a), self.ac_reduce(b));
        if !self.all_children_lt(b, a) {
            return true;
        }
        let (wa, wb) = (self.ctor_weight(a), self.ctor_weight(b));
        if wa > wb {
            return false;
        }
        if !self.all_children_lt(a, b) {
            return false;
        }
        if wa < wb {
            return true;
        }
        self.lex_same_ctor(a, b)
    }
    fn inst_params(&mut self, f: Expr, n: usize) -> Vec<bool> {
        if self.m.st_ref().ex.lbr(f) > 0 {
            return Vec::new();
        }
        self.m.fun_info(f, n).iter().map(|p| p.is_inst).collect()
    }
    fn all_children_lt(&mut self, a: Expr, b: Expr) -> bool {
        match self.m.st_ref().get(a) {
            E::Proj(_, _, x) => self.lpo_lt(x, b),
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(a);
                let infos = self.inst_params(f, args.len());
                for (i, &x) in args.iter().enumerate() {
                    if infos.get(i).copied().unwrap_or(false) {
                        continue;
                    }
                    if !self.lpo_lt(x, b) {
                        return false;
                    }
                }
                true
            }
            E::Lam(_, _, d, e) | E::Pi(_, _, d, e) => self.lpo_lt(d, b) && self.lpo_lt(e, b),
            E::Let(_, _, v, e, _) => self.lpo_lt(v, b) && self.lpo_lt(e, b),
            _ => true,
        }
    }
    fn lt_pair(&mut self, a1: Expr, a2: Expr, b1: Expr, b2: Expr) -> bool {
        if self.lpo_lt(a1, b1) {
            return true;
        }
        if self.lpo_lt(b1, a1) {
            return false;
        }
        self.lpo_lt(a2, b2)
    }
    fn lex_same_ctor(&mut self, a: Expr, b: Expr) -> bool {
        let st = self.m.st_ref();
        match (st.get(a), st.get(b)) {
            (E::BVar(i), E::BVar(j)) => i < j,
            (E::FVar(i), E::FVar(j)) => i < j,
            (E::MVar(i), E::MVar(j)) => i < j,
            (E::Sort(_), E::Sort(_)) => false,
            (E::Const(c, _), E::Const(d, _)) => crate::level::name_lt(&st.names, c, d),
            (E::Nat(x), E::Nat(y)) => x < y,
            (E::Nat(_) | E::BigNat(_), E::Str(_)) => true,
            (E::Proj(_, i, x), E::Proj(_, j, y)) => {
                if i != j {
                    i < j
                } else {
                    self.lpo_lt(x, y)
                }
            }
            (E::App(..), E::App(..)) => self.lt_app(a, b),
            (E::Lam(_, _, d1, e1), E::Lam(_, _, d2, e2)) | (E::Pi(_, _, d1, e1), E::Pi(_, _, d2, e2)) => self.lt_pair(d1, e1, d2, e2),
            (E::Let(_, _, v1, e1, _), E::Let(_, _, v2, e2, _)) => self.lt_pair(v1, e1, v2, e2),
            _ => false,
        }
    }
    fn lt_app(&mut self, a: Expr, b: Expr) -> bool {
        let (af, aa) = self.m.st_ref().app_args(a);
        let (bf, ba) = self.m.st_ref().app_args(b);
        if self.lpo_lt(af, bf) {
            return true;
        }
        if self.lpo_lt(bf, af) {
            return false;
        }
        if aa.len() != ba.len() {
            return aa.len() < ba.len();
        }
        let infos = self.inst_params(af, aa.len());
        for i in 0..aa.len() {
            if infos.get(i).copied().unwrap_or(false) {
                continue;
            }
            if self.lpo_lt(aa[i], ba[i]) {
                return true;
            }
            if self.lpo_lt(ba[i], aa[i]) {
                return false;
            }
        }
        false
    }

    // Definitional simplification.

    /// Lean's `dsimp` on a term: `rfl` lemmas and reductions, bottom-up, proofs and literals left
    /// alone.
    pub fn dsimp(&mut self, ctx: &mut SimpCtx, e: Expr) -> R<Expr> {
        if !ctx.cfg.dsimp {
            return Ok(e);
        }
        let set = if ctx.cfg.zeta_delta { Default::default() } else { ctx.unfold_fvars.clone() };
        let saved = self.m.enter_zeta_delta(ctx.cfg.zeta_delta, set);
        let t = self.m.transparency();
        self.m.set_transparency(T::Reducible);
        let mut cache = std::mem::take(&mut ctx.dsimp_cache);
        let r = self.dsimp_go(ctx, e, 0, &mut cache);
        ctx.dsimp_cache = cache;
        self.m.set_transparency(t);
        self.m.exit_zeta_delta(saved);
        r
    }
    /// Cached by term (`Meta.transformWithCache`): binders add fresh variables, so their open bodies have
    /// distinct keys even when the transformation cache is shared by successive `dsimp` calls.
    fn dsimp_go(&mut self, ctx: &mut SimpCtx, e: Expr, depth: u32, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if let Some(&r) = cache.get(&e) {
            return Ok(r);
        }
        let r = self.dsimp_visit(ctx, e, depth, cache)?;
        cache.insert(e, r);
        Ok(r)
    }
    fn dsimp_visit(&mut self, ctx: &mut SimpCtx, e: Expr, depth: u32, cache: &mut FxHashMap<Expr, Expr>) -> R<Expr> {
        if depth > 512 || !self.m.tick() {
            return err("dsimp: maximum recursion depth");
        }
        if self.is_of_nat_lit(e) || self.m.is_proof(e) {
            return Ok(e);
        }
        // pre (`dpreDefault`): `rfl` lemmas marked `↓`, then the pre `dsimproc`s.
        if let Some(r) = self.rewrite(ctx, e, false, true)? {
            return self.dsimp_go(ctx, r.expr, depth + 1, cache);
        }
        let e = match self.lean_dsimproc(ctx, e, false)? {
            Some(Step::Done(r)) => return Ok(r.expr),
            Some(Step::Visit(r)) => return self.dsimp_go(ctx, r.expr, depth + 1, cache),
            Some(Step::Continue(Some(r))) => r.expr,
            Some(Step::Continue(None)) | None => e,
        };
        let e = if ctx.wf_param && let Some(x) = self.wf_param_pre(e)? { x } else { e };
        let e1 = match self.m.st_ref().get(e) {
            E::App(..) => {
                let (f, args) = self.m.st_ref().app_args(e);
                let infos = if ctx.cfg.instances { Vec::new() } else { self.inst_params(f, args.len()) };
                let f2 = self.dsimp_go(ctx, f, depth + 1, cache)?;
                let mut a2 = Vec::with_capacity(args.len());
                for (i, &a) in args.iter().enumerate() {
                    if infos.get(i).copied().unwrap_or(false) {
                        a2.push(a);
                    } else {
                        a2.push(self.dsimp_go(ctx, a, depth + 1, cache)?);
                    }
                }
                self.m.st().apps(f2, &a2)
            }
            E::Lam(..) | E::Pi(..) => {
                let saved = self.m.lctx();
                let r = (|| {
                    let lam = matches!(self.m.st_ref().get(e), E::Lam(..));
                    let mut xs = Vec::new();
                    let mut b = e;
                    loop {
                        let (x, bi, d, body) = match self.m.st_ref().get(b) {
                            E::Lam(x, bi, d, body) if lam => (x, bi, d, body),
                            E::Pi(x, bi, d, body) if !lam => (x, bi, d, body),
                            _ => break,
                        };
                        let d = self.m.st().instantiate_rev(d, &xs);
                        let d = self.dsimp_go(ctx, d, depth + 1, cache)?;
                        xs.push(self.m.push_local(x, d, None, bi, false));
                        b = body;
                    }
                    let body = self.m.st().instantiate_rev(b, &xs);
                    let body = self.dsimp_go(ctx, body, depth + 1, cache)?;
                    if lam { self.m.mk_lambda(&xs, body) } else { self.m.mk_forall(&xs, body) }
                })();
                self.m.set_lctx(saved);
                r?
            }
            // `Meta.transform`'s `let`: its type, value and body visited (the body with the variable as a `let`),
            // rebuilt keeping it only if used (`usedLetOnly`); `zeta` in `post` then substitutes the visited value.
            E::Let(n, t, v, b, nd) => {
                let saved = self.m.lctx();
                let r = (|| {
                    let t2 = self.dsimp_go(ctx, t, depth + 1, cache)?;
                    let v2 = self.dsimp_go(ctx, v, depth + 1, cache)?;
                    let x = self.m.push_local(n, t2, Some(v2), BI::Default, nd);
                    let body = self.m.st().instantiate1(b, x);
                    let body = self.dsimp_go(ctx, body, depth + 1, cache)?;
                    let id = self.m.fvar_id(x);
                    self.m.mk_let_fvars(&[id], body, !ctx.cfg.neutral)
                })();
                self.m.set_lctx(saved);
                r?
            }
            E::Proj(sn, i, x) => {
                let x2 = self.dsimp_go(ctx, x, depth + 1, cache)?;
                if x2 == x { e } else { self.m.st().mk(E::Proj(sn, i, x2)) }
            }
            E::MData(kv, x) => {
                let x2 = self.dsimp_go(ctx, x, depth + 1, cache)?;
                if x2 == x { e } else { self.m.st().mdata(kv, x2) }
            }
            // `reduceFVar`: a `let` variable given as an argument.
            E::FVar(x) if ctx.unfold_fvars.contains(&x) => {
                if !ctx.cfg.zeta_delta {
                    self.record_simp_theorem(ctx, super::simp_stats::Origin::Fvar(x));
                }
                let d = self.m.fdecl(x);
                match d.val {
                    Some(v) if !d.nondep => return self.dsimp_go(ctx, v, depth + 1, cache),
                    _ => e,
                }
            }
            _ => e,
        };
        // post: `rfl` lemmas, the literal `dsimprocs` (a `done` step), then reduction.
        if let Some(r) = self.rewrite(ctx, e1, true, true)? {
            return self.dsimp_go(ctx, r.expr, depth + 1, cache);
        }
        if let Some(v) = self.lit_dsimproc(ctx, e1) {
            return Ok(v);
        }
        if let Some(v) = self.reduce_ctor_idx(ctx, e1) {
            return Ok(v);
        }
        let e1 = match if ctx.wf_param { self.wf_param_post(e1)? } else { None } {
            Some((x, true)) => return Ok(x),
            Some((x, false)) => x,
            None => e1,
        };
        let e1 = match self.lean_dsimproc(ctx, e1, true)? {
            Some(Step::Done(r)) => return Ok(r.expr),
            Some(Step::Visit(r)) => return self.dsimp_go(ctx, r.expr, depth + 1, cache),
            Some(Step::Continue(Some(r))) => r.expr,
            _ => e1,
        };
        let e2 = self.reduce_step(ctx, e1)?;
        if e2 != e1 {
            return self.dsimp_go(ctx, e2, depth + 1, cache);
        }
        Ok(e1)
    }

    // Simprocs.

    /// Whether the native simproc `n` (`reduceIte`, `reduceDIte` or `reduceCtorEq`) runs in this phase: as an entry
    /// of the run's simproc sets or arguments has it (`Simprocs.addCore` puts an entry in the `pre` or `post` tree by
    /// its `post` flag), else at its builtin phase.
    fn native_on(&self, ctx: &SimpCtx, n: &str, post: bool) -> bool {
        let names = &self.m.st_ref().names;
        let mut entries = ctx.native_phases.iter().filter(|&&(x, _)| names.display(x) == n).peekable();
        let phase = if entries.peek().is_some() { entries.any(|&(_, p)| p == post) } else { post == (n == "reduceCtorEq") };
        phase && self.simproc_on(ctx, n)
    }

    pub(super) fn simproc_on(&self, ctx: &SimpCtx, n: &str) -> bool {
        let names = &self.m.st_ref().names;
        (ctx.simprocs || ctx.listed_simprocs.iter().any(|&x| names.display(x) == n))
            && ctx.simproc_only.is_none_or(|o| o == n)
            && !ctx.erased_simprocs.iter().any(|&x| names.display(x) == n)
    }

    /// The Lean simprocs of `ctx` whose keys match `e` or a prefix of it, in discrimination tree order, up to the
    /// first that applies (Lean's `simprocCore`); one matching a prefix runs on it, and the result takes the
    /// remaining arguments again (`SimprocEntry.try`, `Step.addExtraArgs`).
    fn lean_simproc(&mut self, ctx: &mut SimpCtx, e: Expr, post: bool) -> R<Option<Step>> {
        if ctx.lean_simprocs.is_empty() {
            return Ok(None);
        }
        let found = self.with_simp_index(|me| me.m.dt_get_match_with_extra(if post { &ctx.lean_simproc_post } else { &ctx.lean_simproc_pre }, e))?;
        for (i, extra) in found {
            let h = ctx.lean_simprocs[i as usize].clone();
            let (p, rest) = self.peel(e, extra);
            let s = self.lean_meta_simproc(&h, ctx, p)?;
            let add = |me: &mut Self, r: SRes| -> R<SRes> { rest.iter().try_fold(r, |r, &a| me.congr_fun_res(r, a)) };
            if !matches!(s, Step::Continue(None)) {
                self.record_simp_theorem(ctx, super::simp_stats::Origin::Decl { name: h.name, post, inv: false });
            }
            match s {
                Step::Continue(None) => {}
                Step::Done(r) => return Ok(Some(Step::Done(add(self, r)?))),
                Step::Visit(r) => return Ok(Some(Step::Visit(add(self, r)?))),
                Step::Continue(Some(r)) => return Ok(Some(Step::Continue(Some(add(self, r)?)))),
            }
        }
        Ok(None)
    }

    /// `e` without its last `extra` arguments, and those arguments.
    fn peel(&mut self, e: Expr, extra: u32) -> (Expr, Vec<Expr>) {
        let (f, args) = self.m.st_ref().app_args(e);
        let k = args.len() - extra as usize;
        let p = self.m.st().apps(f, &args[..k]);
        (p, args[k..].to_vec())
    }

    /// The Lean `dsimproc`s of `ctx` (post or pre) whose keys match `e` or a prefix of it, up to the first that applies
    /// (Lean's `dsimprocCore`), the remaining arguments applied again.
    fn lean_dsimproc(&mut self, ctx: &mut SimpCtx, e: Expr, post: bool) -> R<Option<Step>> {
        if ctx.lean_simprocs.is_empty() {
            return Ok(None);
        }
        let found = self.with_simp_index(|me| me.m.dt_get_match_with_extra(if post { &ctx.lean_simproc_post } else { &ctx.lean_simproc_pre }, e))?;
        for (i, extra) in found {
            let h = ctx.lean_simprocs[i as usize].clone();
            if !h.dsimp {
                continue;
            }
            let (p, rest) = self.peel(e, extra);
            let add = |me: &mut Self, r: SRes| SRes::same(me.m.st().apps(r.expr, &rest));
            let s = self.lean_meta_dsimproc(&h, ctx, p)?;
            if !matches!(s, Step::Continue(None)) {
                self.record_simp_theorem(ctx, super::simp_stats::Origin::Decl { name: h.name, post, inv: false });
            }
            match s {
                Step::Continue(None) => {}
                Step::Done(r) => return Ok(Some(Step::Done(add(self, r)))),
                Step::Visit(r) => return Ok(Some(Step::Visit(add(self, r)))),
                Step::Continue(Some(r)) => return Ok(Some(Step::Continue(Some(add(self, r))))),
            }
        }
        Ok(None)
    }

    /// The default simprocs leap-elab implements, by Lean's names.
    fn simproc(&mut self, ctx: &mut SimpCtx, e: Expr, post: bool) -> R<Option<Step>> {
        let (f, args) = self.m.st_ref().app_args(e);
        let Some(c) = self.m.st_ref().const_name(f) else { return Ok(None) };
        let (ite, dite) = (self.m.k().ite, self.m.k().dite);
        {
            // `reduceIte`, `reduceDIte`: a condition that simplifies to `True` or `False`; on an application with
            // further arguments, the `ite` prefix, the result taking them again (`Step.addExtraArgs`).
            if (c == ite && args.len() >= 5 && self.native_on(ctx, "reduceIte", post)) || (c == dite && args.len() >= 5 && self.native_on(ctx, "reduceDIte", post)) {
                let cond = args[1];
                let rc = self.simp(ctx, cond)?;
                let is_true = self.is_true(rc.expr);
                let is_false = self.is_false(rc.expr);
                if !is_true && !is_false {
                    return Ok(None);
                }
                let us = match self.m.st_ref().get(f) {
                    E::Const(_, us) => self.m.st_ref().lv.list_get(us).to_vec(),
                    _ => unreachable!(),
                };
                let h = self.get_proof(rc)?;
                let (alpha, inst, t, el) = (args[0], args[2], args[3], args[4]);
                let (res, lemma) = if c == ite {
                    if is_true { (t, "ite_eq_left_of_eq_true") } else { (el, "ite_eq_right_of_eq_false") }
                } else {
                    // `dite c t e` is `t h` or `e h`, with `h` from `of_eq_true`/`of_eq_false`.
                    let hp = if is_true { self.mk_const_app("of_eq_true", &[], &[cond, h]) } else { self.mk_const_app("of_eq_false", &[], &[cond, h]) };
                    let br = if is_true { t } else { el };
                    let r = self.m.st().app(br, hp);
                    let r = self.m.st().head_beta(r);
                    (r, if is_true { "dite_eq_left_of_eq_true" } else { "dite_eq_right_of_eq_false" })
                };
                let proof = self.mk_const_app(lemma, &us, &[alpha, cond, inst, t, el, h]);
                let r = args[5..].iter().try_fold(SRes { expr: res, proof: Some(proof) }, |r, &a| self.congr_fun_res(r, a))?;
                return Ok(Some(Step::Visit(r)));
            }
        }
        if !post {
            if c == self.m.k().eq && args.len() == 3 && self.native_on(ctx, "reduceCtorEq", false)
                && let Some(r) = self.reduce_ctor_eq(e, args[1], args[2])?
            {
                return Ok(Some(Step::Done(r)));
            }
            return Ok(None);
        }
        // The `Nat` and `Int` literal simprocs.
        if let Some(v) = self.lit_dsimproc(ctx, e) {
            return Ok(Some(Step::Done(SRes { expr: v, proof: None })));
        }
        if let Some(r) = self.lit_simproc(ctx, e)? {
            return Ok(Some(Step::Done(r)));
        }
        // `USize.reduceToNat`: `USize.toNat n` is `n` for a literal `n < 2^32`.
        if c == self.m.n("USize.toNat") && args.len() == 1 && self.simproc_on(ctx, "USize.reduceToNat")
            && let Some(n) = self.of_nat_value(args[0], "USize")
            && n < 1 << 32
        {
            let r = self.mk_nat_lit_expr(n);
            let nat = self.m.n("Nat");
            let nat = self.m.st().cnst(nat, &[]);
            let inst = self.mk_const_app("instLTNat", &[], &[]);
            let bound = self.mk_nat_lit_expr(1 << 32);
            let lt = self.mk_const_app("LT.lt", &[crate::level::LevelStore::ZERO], &[nat, inst, r, bound]);
            let h = self.decide_proof(lt)?;
            let proof = self.mk_const_app("USize.toNat_ofNat_of_lt_32", &[], &[r, h]);
            return Ok(Some(Step::Done(SRes { expr: r, proof: Some(proof) })));
        }
        // `reduceCtorEq`: an equation between applications of different constructors is `False`.
        if c == self.m.k().eq && args.len() == 3 && self.native_on(ctx, "reduceCtorEq", true)
            && let Some(r) = self.reduce_ctor_eq(e, args[1], args[2])?
        {
            return Ok(Some(Step::Done(r)));
        }
        if let Some(v) = self.reduce_ctor_idx(ctx, e) {
            return Ok(Some(Step::Done(SRes::same(v))));
        }
        // `reduceBEq`, `reduceOrd`: by an instance's `@[method_specs]` theorems.
        if args.len() == 4 && c == self.m.n("BEq.beq") && self.simproc_listed(ctx, "reduceBEq") {
            return self.reduce_method(ctx, e, "beq");
        }
        if args.len() == 4 && c == self.m.n("Ord.compare") && self.simproc_listed(ctx, "reduceOrd") {
            return self.reduce_method(ctx, e, "compare");
        }
        Ok(None)
    }

    /// Whether the simproc `n`, not a default one, is given as an argument and not erased.
    fn simproc_listed(&self, ctx: &SimpCtx, n: &str) -> bool {
        let names = &self.m.st_ref().names;
        ctx.listed_simprocs.iter().any(|&x| names.display(x) == n) && ctx.simproc_only.is_none_or(|o| o == n)
            && !ctx.erased_simprocs.iter().any(|&x| names.display(x) == n)
    }

    /// `reduceCtorIdx`: `T.ctorIdx ps is (T.c …)` is the constructor index of `T.c`.
    fn reduce_ctor_idx(&mut self, ctx: &SimpCtx, e: Expr) -> Option<Expr> {
        if !self.simproc_listed(ctx, "reduceCtorIdx") {
            return None;
        }
        let (f, args) = self.m.st_ref().app_args(e);
        let c = self.m.st_ref().const_name(f)?;
        if self.m.st_ref().names.last_str(c) != Some("ctorIdx") {
            return None;
        }
        let ind = self.m.st_ref().names.prefix(c);
        let Some(crate::env::Kind::Induct { nparams, nindices, .. }) = self.m.find(ind).map(|i| &i.kind) else { return None };
        if args.len() != (nparams + nindices + 1) as usize {
            return None;
        }
        let ctor = self.m.is_constructor_app(*args.last()?)?;
        let Some(crate::env::Kind::Ctor { cidx, .. }) = self.m.find(ctor).map(|i| &i.kind) else { return None };
        let cidx = *cidx;
        Some(self.m.st().nat_lit(cidx as u64))
    }

    /// `Simp.tryTheorem? e thm` of the theorem `proof` stands for.
    pub(super) fn try_theorem_pub(&mut self, ctx: &mut SimpCtx, e: Expr, proof: LocalProof, perm: bool) -> R<Option<SRes>> {
        self.try_theorem(ctx, e, proof, perm, false, 0)
    }

    /// `a = b ↦ False` by `eq_false' (fun h => noConfusion h)` when `a` and `b` are, at instances
    /// transparency, applications of different constructors.
    fn reduce_ctor_eq(&mut self, e: Expr, a: Expr, b: Expr) -> R<Option<SRes>> {
        // `withReducibleAndInstances`, each side by `constructorApp'?`.
        let old = self.m.transparency();
        self.m.set_transparency(T::Instances);
        let (ac, bc) = (self.ctor_args(a), self.ctor_args(b));
        self.m.set_transparency(old);
        let (Some((ac, _)), Some((bc, _))) = (ac, bc) else { return Ok(None) };
        if ac == bc {
            return Ok(None);
        }
        let fls = self.mk_const_app("False", &[], &[]);
        let saved = self.m.lctx();
        let hn = self.m.n("h");
        let h = self.m.push_local(hn, e, None, BI::Default, false);
        // `withDefault <| mkEqFalse' (… mkNoConfusion …)`.
        let old = self.m.transparency();
        self.m.set_transparency(T::Default);
        let lam = self.mk_no_confusion(fls, h).and_then(|val| self.m.mk_lambda(&[h], val));
        self.m.set_transparency(old);
        self.m.set_lctx(saved);
        let proof = self.mk_const_app("eq_false'", &[], &[e, lam?]);
        // Lean's names drawn for it: `h`'s `FVarId` and `mkAppM`'s metavariable for `eq_false'`'s `{p}`.
        self.m.draw_lean_fresh(2);
        Ok(Some(SRes { expr: fls, proof: Some(proof) }))
    }

    // Front end.

    /// Lean's `simpTarget`/`simpGoal` on the main goal's target: the goal is closed when it becomes
    /// `True`, replaced otherwise.
    pub fn simp_target(&mut self, ctx: &mut SimpCtx, g: u32) -> R<Option<u32>> {
        let d = self.m.mdecl(g);
        let (t, lctx) = (d.ty, d.lctx);
        self.m.set_lctx(lctx);
        let t = self.m.instantiate_mvars(t);
        let r = self.simp_main(ctx, t)?;
        // `simpTargetCore`: a target simplified to `True` closes the goal, changed or not.
        if ctx.may_close_goal && self.is_true(r.expr) {
            let v = match r.proof {
                Some(h) => self.mk_of_eq_true(h)?,
                None => self.mk_const_app("True.intro", &[], &[]),
            };
            self.m.assign(g, v);
            return Ok(None);
        }
        // `applySimpResultToTarget`: an unchanged target without a proof leaves the goal as it is.
        if self.eqv(ctx, r.expr, t) && r.proof.is_none() {
            return Ok(Some(g));
        }
        let ng = self.new_goal_of(g, r.expr);
        let u = self.m.get_level(t)?;
        let v = match r.proof {
            // `replaceTargetDefEq`: the new goal under `mkExpectedTypeHint` for the old target.
            None => self.mk_const_app("id", &[u], &[t, ng]),
            Some(h) => self.eq_mpr_hinted(t, r.expr, h, ng)?,
        };
        self.m.assign(g, v);
        Ok(Some(self.mvar_id(ng)))
    }
}

// The `simp` family of tactics.
impl<C: Core> Elab<C> {
    /// Lean's `mkSimpContext` and `elabSimpArgs`: the simp sets (`@[simp]` unless `only`, which
    /// starts from `eq_self` and `iff_self`) and the arguments: lemmas (`←` reversed), definitions to
    /// unfold, simp sets, hypotheses (`*`), erasures (`-x`).
    /// Lean's `elabSimpConfig`: the `optConfig` items `+x`, `-x`, `(x := v)` and `(config := { … })` set on the
    /// default configuration. A field the native simp does not implement is accepted at its default value only.
    pub(super) fn simp_config(&mut self, opt: &Syntax) -> R<SimpCfg> {
        self.simp_config_from(opt, SimpCfg::default())
    }

    /// The configuration items `opt` over `cfg`.
    fn simp_config_from(&mut self, opt: &Syntax, mut cfg: SimpCfg) -> R<SimpCfg> {
        for item in opt.arg(0).args() {
            let it = item.arg(0);
            let k = it.kind();
            let (field, val) = if k == self.k.pos_config_item {
                (it.arg(1), Syntax::ident(self.m.n("true")))
            } else if k == self.k.neg_config_item {
                (it.arg(1), Syntax::ident(self.m.n("false")))
            } else if k == self.k.val_config_item {
                (it.arg(1), it.arg(3))
            } else {
                return err("simp: unsupported configuration item");
            };
            let name = field.ident_name().map(|n| {
                let n = self.m.st().names.erase_macro_scopes(n);
                self.m.st_ref().names.display(n)
            }).unwrap_or_default();
            if name == "config" {
                if val.kind() != self.k.struct_inst {
                    return err("simp: `config :=` must be a structure instance");
                }
                // `structInstFields`: each `structInstField` is `lval (binders type structInstFieldDef)`, the
                // definition `:= private? value`.
                for f in val.arg(2).arg(0).args() {
                    if f.kind() != self.k.struct_inst_field {
                        continue;
                    }
                    let fname = f.arg(0).arg(0).ident_name().map(|n| {
                        let n = self.m.st().names.erase_macro_scopes(n);
                        self.m.st_ref().names.display(n)
                    }).unwrap_or_default();
                    let def = f.arg(1).arg(2);
                    if def.kind() != self.k.struct_inst_field_def {
                        return err("simp: unsupported configuration field syntax");
                    }
                    let fv = def.arg(2);
                    self.set_simp_field(&mut cfg, &fname, &fv)?;
                }
            } else {
                self.set_simp_field(&mut cfg, &name, &val)?;
            }
        }
        cfg.instances |= self.scope_option("backward.dsimp.instances").as_deref() == Some("true");
        Ok(cfg)
    }

    fn set_simp_field(&mut self, cfg: &mut SimpCfg, name: &str, val: &Syntax) -> R<()> {
        let b = |me: &mut Self| match val.ident_name().map(|n| {
            let n = me.m.st().names.erase_macro_scopes(n);
            me.m.st_ref().names.display(n)
        }).as_deref() {
            Some("true" | "Bool.true") => Ok(true),
            Some("false" | "Bool.false") => Ok(false),
            _ => err(format!("simp: `{name}` expects `true` or `false`")),
        };
        let n = |_: &Self| -> R<u32> {
            let lit = val.arg(0);
            let s = lit.atom_val().or(val.atom_val()).unwrap_or("").to_string();
            s.parse().map_err(|_| crate::meta::Ex::Error(format!("simp: `{name}` expects a numeral").into()))
        };
        match name {
            "maxSteps" => cfg.max_steps = n(self)?,
            "maxDischargeDepth" => cfg.max_discharge_depth = n(self)?,
            "singlePass" => cfg.single_pass = b(self)?,
            "contextual" => cfg.contextual = b(self)?,
            "dsimp" => cfg.dsimp = b(self)?,
            "instances" => cfg.instances = b(self)?,
            "failIfUnchanged" => cfg.fail_if_unchanged = b(self)?,
            "zetaDelta" => cfg.zeta_delta = b(self)?,
            "unfoldPartialApp" => cfg.unfold_partial_app = b(self)?,
            "autoUnfold" => cfg.auto_unfold = b(self)?,
            "decide" => cfg.decide = b(self)?,
            "arith" => cfg.arith = b(self)?,
            "iota" => cfg.iota = b(self)?,
            "implicitDefEqProofs" => cfg.implicit_def_eq_proofs = b(self)?,
            "congrConsts" => cfg.congr_consts = b(self)?,
            _ => return self.simp_field_at_default(name, val),
        }
        Ok(())
    }

    /// A field of Lean's `Simp.Config` or `DSimp.Config` the native simp has no counterpart for: accepted at the
    /// structure's default value (`field._default`), unsupported at another; a name neither structure has is an
    /// unknown field.
    fn simp_field_at_default(&mut self, name: &str, val: &Syntax) -> R<()> {
        // An identifier, or the constructor name of a dot identifier `.c`.
        let given = val.ident_name().or_else(|| (val.nargs() == 2 && val.arg(0).atom_val() == Some(".")).then(|| val.arg(1).ident_name()).flatten()).map(|n| {
            let n = self.m.st().names.erase_macro_scopes(n);
            self.m.st_ref().names.last_str(n).unwrap_or_default().to_string()
        });
        for st in ["Lean.Meta.Simp.Config", "Lean.Meta.DSimp.Config"] {
            let proj = self.m.n(&format!("{st}.{name}"));
            if self.m.find(proj).is_none() {
                continue;
            }
            let dflt = self.m.n(&format!("{st}.{name}._default"));
            // The default's value is the field's value under `id` (`id Bool Bool.false`).
            let default = match self.m.find(dflt).map(|c| c.kind.clone()) {
                Some(crate::env::Kind::Def { mut value, .. }) => {
                    loop {
                        let (f, args) = self.m.st_ref().app_args(value);
                        match self.m.st_ref().const_name(f) {
                            Some(c) if args.len() == 2 && self.m.st_ref().names.display(c) == "id" => value = args[1],
                            _ => break,
                        }
                    }
                    self.m.st_ref().const_name(value).and_then(|c| self.m.st_ref().names.last_str(c).map(|s| s.to_string()))
                }
                _ => None,
            };
            if given.is_some() && given == default {
                return Ok(());
            }
            return err(match given.as_deref() {
                Some("true") => format!("simp: `+{name}` is not supported"),
                Some("false") => format!("simp: `-{name}` is not supported"),
                _ => format!("simp: configuration field `{name}` is not supported at this value"),
            });
        }
        err(format!("simp: unknown configuration field `{name}`"))
    }

    pub(super) fn simp_ctx(&mut self, only: bool, config: &Syntax, args: &Syntax, goal: u32, dsimp: bool) -> R<SimpCtx> {
        let cfg = self.simp_config(config)?;
        self.simp_ctx_with(cfg, only, args, goal, dsimp)
    }

    /// `SimpTheorems.eraseCore` removes the definition's registered equations with its unfolding.
    pub(super) fn erase_simp_decl(&self, ctx: &mut SimpCtx, name: Name, base: Option<Name>) {
        ctx.erased.insert(name);
        ctx.unfold.remove(&name);
        if let Some((eqns, _)) = base.and_then(|s| self.m.info().simp_set(s)?.unfold_thms(name)) {
            ctx.erased.extend(eqns.iter().copied());
        }
    }

    /// `simp_ctx` with the configuration `cfg`.
    fn simp_ctx_with(&mut self, cfg: SimpCfg, only: bool, args: &Syntax, goal: u32, dsimp: bool) -> R<SimpCtx> {
        let base = (!only).then(|| self.m.n("simp"));
        let mut ctx = SimpCtx::new(base.into_iter().collect(), cfg);
        ctx.simprocs = !only && self.m.opts().simprocs;
        for set in ctx.sets.clone() {
            self.add_set_unfolds(&mut ctx, set);
        }
        if only {
            for n in ["eq_self", "iff_self"] {
                let c = self.m.n(n);
                self.add_local_thm(&mut ctx, c, false, false, DEFAULT_PRIO)?;
            }
        }
        for &n in &self.scope.erased_simp {
            self.erase_simp_decl(&mut ctx, n, base);
            ctx.erased_simprocs.insert(n);
        }
        // The Lean simprocs of the call (`mkSimpContext`, `elabSimpArgs`): the simp sets and simprocs among the
        // arguments.
        let (mut lean_sets, mut lean_listed) = (Vec::new(), Vec::new());
        if args.nargs() == 0 {
            self.lean_meta_simprocs(&mut ctx, only, &lean_sets, &lean_listed)?;
            return Ok(ctx);
        }
        let items: Vec<Syntax> = args.arg(1).args().iter().filter(|a| a.atom_val().is_none()).cloned().collect();
        let k_lemma = self.m.n("Lean.Parser.Tactic.simpLemma");
        let k_erase = self.m.n("Lean.Parser.Tactic.simpErase");
        let k_star = self.m.n("Lean.Parser.Tactic.simpStar");
        // `toZetaDeltaSet`: the let-variables given as plain arguments, which the arguments' theorems are indexed
        // through (`withTrackingZetaDeltaSet`).
        for it in &items {
            if it.kind() == k_lemma && it.arg(0).nargs() == 0 && it.arg(1).nargs() == 0
                && let Some(n) = it.arg(2).ident_name()
                && let Some((x, fs)) = self.resolve_local(n)
                && fs.is_empty()
            {
                let id = self.m.fvar_id(x);
                if self.m.fdecl(id).val.is_some() {
                    ctx.index_zeta_set.insert(id);
                }
            }
        }
        for it in items {
            let k = it.kind();
            if k == k_star {
                for x in self.local_hyps() {
                    let ty = self.m.fdecl(x).ty;
                    if self.m.is_prop(ty) {
                        let h = self.m.st().fvar(x);
                        self.add_hyp_thm(&mut ctx, h, false, false)?;
                    }
                }
                continue;
            }
            if k == k_erase {
                let id = it.arg(1);
                let n = id.ident_name().unwrap_or(Name::ANON);
                // `isLocalIdent?`: a hypothesis, erased as `.fvar` before its theorem is added.
                if let Some((x, fs)) = self.resolve_local(n)
                    && fs.is_empty()
                {
                    let x = self.m.fvar_id(x);
                    ctx.erased_fvars.insert(x);
                    continue;
                }
                match self.resolve_name(n, id.pre(), &[]) {
                    Ok(cs) if cs.len() == 1 => {
                        if let E::Const(c, _) = self.m.st_ref().get(cs[0].0) {
                            // A theorem, a declaration to unfold or a simproc.
                            self.erase_simp_decl(&mut ctx, c, base);
                            ctx.erased_simprocs.insert(c);
                        }
                    }
                    _ => {
                        // A builtin simproc.
                        ctx.erased_simprocs.insert(n);
                    }
                }
                continue;
            }
            if k != k_lemma {
                return err("simp: unsupported argument");
            }
            // Post unless `↓` (Lean's `simpPre`, a node holding the atom).
            let post = !it.arg(0).has_atom("↓");
            let inv = it.arg(1).nargs() > 0;
            let term = it.arg(2);
            if let Some(n) = term.ident_name() {
                if let Some((x, fs)) = self.resolve_local(n)
                    && fs.is_empty()
                {
                    let id = self.m.fvar_id(x);
                    let (ty, val) = {
                        let d = self.m.fdecl(id);
                        (d.ty, d.val)
                    };
                    if self.m.is_prop(ty) {
                        // Lean's origin `.stx (← mkFreshId) arg`, not `.fvar`: simplifying the hypothesis itself
                        // does not erase it (`simpGoal` erases `.fvar` origins, those of `[*]`).
                        let stx_origin = self.m.n("_simp_arg");
                        let id = self.m.st().names.num(stx_origin, ctx.local.len() as u64);
                        let origin = super::simp_stats::Origin::Stx { id, stx: it.clone() };
                        self.add_hyp_thm_as(&mut ctx, x, inv, !post, origin, DEFAULT_PRIO)?;
                    } else if val.is_some() && !inv {
                        ctx.unfold_fvars.insert(id);
                    } else {
                        return err("simp: the argument is not a proposition or let-declaration");
                    }
                    continue;
                }
                // A simp set by its attribute name (`getSimpExtension?`, `Simp.getSimprocExtension?`): its theorems, which
                // the native index has when the set has any, and its simprocs.
                let n_plain = self.m.st_ref().names.erase_macro_scopes(n);
                let indexed = self.m.info().simp_set(n_plain).is_some();
                if indexed || self.lean_meta_simp_ext_registered(n_plain)? {
                    if indexed {
                        ctx.sets.push(n_plain);
                        self.add_set_unfolds(&mut ctx, n_plain);
                    }
                    lean_sets.push(n_plain);
                    continue;
                }
                // Lean's `resolveSimpIdTheorem?`: a constant that is a simproc, else a builtin
                // simproc by the name.
                let cs = self.resolve_name(n, term.pre(), &[]).ok();
                let c = cs.filter(|cs| cs.len() == 1 && cs[0].1.is_empty()).and_then(|cs| self.m.st_ref().const_name(cs[0].0));
                let builtin = |me: &Self, c: Name| super::method_specs::BUILTIN_SIMPROC_DECLS.contains(&me.m.st_ref().names.display(c).to_string().as_str());
                let simproc = match c {
                    Some(c) => (self.is_simproc(c) || builtin(self, c) || self.lean_meta_is_simproc(c)?).then_some(c),
                    None => (self.is_simproc(n_plain) || builtin(self, n_plain) || self.lean_meta_is_simproc(n_plain)?).then_some(n_plain),
                };
                if let Some(sp) = simproc {
                    ctx.listed_simprocs.insert(sp);
                    ctx.native_phases.insert((sp, post));
                    lean_listed.push((sp, post));
                    continue;
                }
                if let Some(c) = c
                    && self.add_simp_const_arg(&mut ctx, c, inv, post, dsimp)?
                {
                    continue;
                }
            }
            if let Some(c) = self.cdot_function_alias(&term)
                && self.add_simp_const_arg(&mut ctx, c, inv, post, dsimp)?
            {
                continue;
            }
            // A term: a proof of an equation or proposition, its tactic blocks run (Lean's
            // `elabSimpTheorem`, `synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)`).
            let e = self.with_synthesize_stuck_tc(super::Postpone::No, true, |el| el.elab_term(&term, None, true, true))?;
            let e = self.m.instantiate_mvars(e);
            let (e, ps) = self.abstract_term_mvars(e)?;
            // Origin `.stx (← mkFreshId) arg`.
            let stx_origin = self.m.n("_simp_arg");
            let id = self.m.st().names.num(stx_origin, ctx.local.len() as u64);
            self.add_term_thm(&mut ctx, e, ps, inv, !post, super::simp_stats::Origin::Stx { id, stx: it.clone() }, DEFAULT_PRIO)?;
        }
        let _ = goal;
        self.lean_meta_simprocs(&mut ctx, only || !self.m.opts().simprocs, &lean_sets, &lean_listed)?;
        Ok(ctx)
    }

    /// A constant simp argument (Lean's `.expr (const c)` from `resolveSimpIdTheorem?`): a definition's equation
    /// lemmas or its unfolding (`dsimp`'s only the unfolding), else the constant as a theorem; whether it was taken.
    fn add_simp_const_arg(&mut self, ctx: &mut SimpCtx, c: Name, inv: bool, post: bool, dsimp: bool) -> R<bool> {
        // A constant whose type is a proposition is a theorem, a definition's too (`elabDeclToUnfoldOrTheorem`).
        if let Some(ty) = self.m.find(c).map(|ci| ci.ty)
            && self.m.is_prop(ty)
        {
            self.add_local_thm(ctx, c, inv, !post, DEFAULT_PRIO)?;
            return Ok(true);
        }
        match self.m.find(c).map(|ci| ci.kind.clone()) {
            Some(crate::env::Kind::Def { .. }) if dsimp && !inv => {
                ctx.unfold.insert(c);
                return Ok(true);
            }
            Some(crate::env::Kind::Def { .. }) => {
                // Lean's `mkSimpEntryOfDeclToUnfold`: the equation lemmas of a definition
                // by pattern matching or recursion (unfolded too with smart unfolding),
                // else unfolding.
                let in_sets = self.m.info().eqns.get(&c).cloned()
                    .or_else(|| self.m.info().simp_sets_all().find_map(|s| s.unfold_thms(c).filter(|&(_, m)| self.m.visible_entry(m, c)).map(|(ns, _)| ns.to_vec())));
                // `getEqnsFor?` unless `Simp.ignoreEquations` (a projection or reducible): it
                // realizes the equation lemmas, used here for a recursive definition.
                let ignore = self.m.info().projections.contains_key(&c) || self.m.info().red(c) == crate::info::Red::Reducible;
                let realized = if in_sets.is_none() && !ignore { self.eqns_for(c)? } else { None };
                let eqns = in_sets.or(realized);
                // `getEqnsFor?` registers the equations it returns.
                if let Some(thms) = &eqns {
                    self.register_eqn_thms(c, thms);
                }
                match eqns {
                    Some(thms) if !inv => {
                        ctx.erased.remove(&c);
                        // More specific equations first, all below the default priority (as unfolding comes after
                        // rewriting); past 100 equations, priority 1 but for the last.
                        let n = thms.len();
                        for (i, t) in thms.into_iter().enumerate() {
                            let prio = if n > 100 { if i + 1 == n { 0 } else { 1 } } else { 100 - i as u32 };
                            self.add_local_thm(ctx, t, false, !post, prio)?;
                        }
                        // `unfoldEvenWithEqns`: a definition with smart unfolding, or a non-recursive one, is unfolded
                        // too, where its equation theorems do not apply.
                        let sunfold = self.m.st().names.str(c, "_sunfold");
                        if self.m.find(sunfold).is_some() || !self.is_recursive_definition(c) {
                            ctx.unfold.insert(c);
                        }
                    }
                    _ => {
                        ctx.unfold.insert(c);
                        // Lean also rewrites with `f.eq_1`, which matters where unfolding
                        // does not apply: at an irreducible definition.
                        if !inv && self.m.info().red(c) == crate::info::Red::Irreducible && !self.m.info().matchers.contains_key(&c) {
                            self.add_eqn1_thm(ctx, c, !post)?;
                        }
                    }
                }
                return Ok(true);
            }
            Some(_) => {
                self.add_local_thm(ctx, c, inv, !post, DEFAULT_PRIO)?;
                return Ok(true);
            }
            _ => {}
        }
        Ok(false)
    }

    /// Lean's `elabCDotFunctionAlias?`: for a `·` function, expanded to `fun xs => f args`, the constant `f` when the
    /// arguments are the binders in some order (or `f`'s operands of `binop%`, `binrel%` and their kin, `unop%`).
    fn cdot_function_alias(&mut self, stx: &Syntax) -> Option<Name> {
        // `expandCDotArg?`, then `expandMacros`.
        let f = if stx.kind() == self.k.paren {
            let info = self.hygiene_info_of(&stx.arg(0));
            self.expand_cdot(&stx.arg(1), info)
        } else {
            self.expand_cdot(stx, None)
        };
        let Ok(Some(f)) = f else { return None };
        let stx = &self.expand_term_macros(&f).ok()?;
        if stx.kind() != self.k.fun_ || stx.arg(1).kind() != self.k.basic_fun {
            return None;
        }
        let bf = stx.arg(1);
        let binders: Vec<Name> = bf.arg(0).args().iter().filter_map(|b| b.ident_name()).collect();
        if binders.len() != bf.arg(0).nargs() || bf.arg(1).nargs() > 0 {
            return None;
        }
        let body = bf.arg(3);
        let k = body.kind();
        let kk = &self.k;
        let (f, args): (Syntax, Vec<Syntax>) = if k == kk.app {
            (body.arg(0), body.arg(1).args().to_vec())
        } else if [kk.binop, kk.binop_lazy, kk.binrel, kk.binrel_no_prop].contains(&k) || ["Lean.Parser.Term.leftact", "Lean.Parser.Term.rightact"].contains(&self.m.st_ref().names.display(k).as_str()) {
            (body.arg(1), vec![body.arg(2), body.arg(3)])
        } else if k == kk.unop {
            (body.arg(1), vec![body.arg(2)])
        } else {
            return None;
        };
        let arg_names: Vec<Name> = args.iter().filter_map(|a| a.ident_name()).collect();
        if arg_names.len() != args.len() || arg_names.len() != binders.len() || !binders.iter().all(|b| arg_names.contains(b)) {
            return None;
        }
        let n = f.ident_name()?;
        let cs = self.resolve_name(n, f.pre(), &[]).ok()?;
        match cs.as_slice() {
            [(e, fs)] if fs.is_empty() => self.m.st_ref().const_name(*e),
            _ => None,
        }
    }

    /// A simp set's declarations to unfold (Lean's `SimpTheorems.toUnfold`, `@[simp]` on a
    /// definition), those of inactive scopes left out.
    /// The declarations simp set `set` unfolds (its `toUnfold`), in `ctx` as well.
    pub(crate) fn add_set_unfolds(&mut self, ctx: &mut SimpCtx, set: Name) {
        let Some(s) = self.m.info().simp_set(set) else { return };
        let ns: Vec<Name> = s.unfold().filter(|&(n, scope, m)| scope.is_none_or(|ns| self.scope.active.contains(&ns)) && self.m.visible_entry(m, n)).map(|(n, _, _)| n).collect();
        ctx.unfold.extend(ns);
    }

    pub(super) fn add_local_thm_pub(&mut self, ctx: &mut SimpCtx, c: Name) -> R<()> {
        self.add_local_thm(ctx, c, false, false, DEFAULT_PRIO)
    }

    /// `add_local_thm` of each declaration of `decls` (name, `←`, post, priority), as its own origin. Into a context
    /// without local theorems, the resulting index is cached by `decls` (Lean code's simp calls give the same
    /// additions to a base set call after call) while the constants' theorems it was made of stay in
    /// `simp_const_thms` and the auxiliary lemmas of their preprocessed forms are still the ones `mkAuxLemma` gives
    /// (the module's, in the same private or public context).
    pub(crate) fn add_local_thms(&mut self, ctx: &mut SimpCtx, decls: &[(Name, bool, bool, u32)]) -> R<()> {
        self.sync_simp_reducibility();
        let fresh = ctx.local.is_empty();
        let private = !(self.module_file && self.exporting());
        let current = self.current_found();
        if fresh
            && let Some(b) = self.simp_local_blocks.get(decls)
            && b.private == private
            && decls.iter().zip(&b.consts).all(|(&(c, inv, _, _), t)| {
                self.simp_const_thms.get(&(c, inv)).is_some_and(|(t2, found)| std::rc::Rc::ptr_eq(t, t2) && self.const_thms_readable(found, &current))
                    || self.simp_const_thms_decl.get(&(c, inv)).is_some_and(|t2| std::rc::Rc::ptr_eq(t, t2))
            })
            && b.aux.iter().all(|&n| self.module_aux_lemmas.iter().any(|l| l.name == n) && self.m.find(n).is_some())
        {
            for &(c, inv, _, _) in decls {
                ctx.erased_dir.insert((c, !inv));
                ctx.erased.remove(&c);
            }
            ctx.local = b.local.clone();
            ctx.local_pre = b.pre.clone();
            ctx.local_post = b.post.clone();
            return Ok(());
        }
        for &(c, inv, post, prio) in decls {
            self.add_local_thm(ctx, c, inv, !post, prio)?;
        }
        if !fresh {
            return Ok(());
        }
        let mut consts = Vec::with_capacity(decls.len());
        for &(c, inv, _, _) in decls {
            match self.simp_const_thms.get(&(c, inv)).map(|(t, _)| t).or_else(|| self.simp_const_thms_decl.get(&(c, inv))) {
                Some(t) => consts.push(t.clone()),
                None => return Ok(()),
            }
        }
        let names: FxHashSet<Name> = decls.iter().map(|d| d.0).collect();
        let aux: Vec<Name> = ctx.local.iter().filter_map(|l| match l.proof {
            LocalProof::Const(n) if !names.contains(&n) => Some(n),
            _ => None,
        }).collect();
        if self.simp_local_blocks.len() >= 256 {
            self.simp_local_blocks.clear();
        }
        let block = LocalBlock { consts, aux, private, local: ctx.local.clone(), pre: ctx.local_pre.clone(), post: ctx.local_post.clone() };
        self.simp_local_blocks.insert(decls.to_vec(), block);
        Ok(())
    }

    /// The theorems of constant `c` (in direction `inv`) this declaration may read: shared ones, or its own.
    fn cached_const_thms(&mut self, c: Name, inv: bool) -> Option<std::rc::Rc<Vec<ConstThm>>> {
        self.sync_simp_reducibility();
        let current = self.current_found();
        match self.simp_const_thms.get(&(c, inv)) {
            Some((t, found)) if self.const_thms_readable(found, &current) => Some(t.clone()),
            _ => self.simp_const_thms_decl.get(&(c, inv)).cloned(),
        }
    }

    /// The record a result computed now would be shared under (`None` when this declaration looked up the hidden
    /// target outside one).
    fn current_found(&mut self) -> Option<crate::meta::Found> {
        let mark = self.m.shared_begin();
        self.m.shared_end(mark)
    }

    /// Whether a constant's theorems shared under `found` may be used: the ones this declaration made (`current`),
    /// which depend on the constant's type only, or ones of another declaration that looked up no constant hidden
    /// here. Their computation read no auxiliary declaration of the declaration that made them (it would not have
    /// shared them), so one that declaration read later does not matter.
    fn const_thms_readable(&self, found: &crate::meta::Found, current: &Option<crate::meta::Found>) -> bool {
        current.as_ref().is_some_and(|c| std::rc::Rc::ptr_eq(c, found)) || self.m.shared_readable_without_aux(found)
    }

    /// The theorems of constant `c` (`mkSimpTheoremsFromConst`), all of origin `.decl c`.
    pub(crate) fn add_local_thm(&mut self, ctx: &mut SimpCtx, c: Name, inv: bool, pre: bool, prio: u32) -> R<()> {
        ctx.erased_dir.insert((c, !inv));
        // `SimpTheorems.addSimpTheorem`: an added theorem is no longer erased (an `attribute [-simp]` of the scope).
        ctx.erased.remove(&c);
        let origin = super::simp_stats::Origin::Decl { name: c, post: !pre, inv };
        // A constant's theorems depend on the environment only, so they are shared with later declarations.
        let thms = match self.cached_const_thms(c, inv) {
            Some(t) => t,
            None => {
                let mark = self.m.shared_begin();
                let t = self.const_thms(c, inv);
                let found = self.m.shared_end(mark);
                let t = std::rc::Rc::new(t?);
                if let Some(found) = found {
                    self.simp_const_thms.insert((c, inv), (t.clone(), found));
                } else {
                    self.simp_const_thms_decl.insert((c, inv), t.clone());
                }
                t
            }
        };
        // Lean's `mkSimpTheoremFromConst`: a preprocessed form is an auxiliary lemma `_simp_i` of the declaration.
        let tagged = self.m.info().defeq.contains(&c);
        let aux = if thms.iter().any(|(p, _, _)| matches!(p, LocalProof::ConstPre(..))) { self.simp_aux_lemmas(c, inv, tagged)? } else { Vec::new() };
        for (proof, keys, perm) in thms.iter() {
            let proof = match *proof {
                LocalProof::ConstPre(_, j, _) => LocalProof::Const(aux[j as usize]),
                p => p,
            };
            // Lean's `isRflTheorem`: the theorem's `@[defeq]` tag.
            let rfl = match proof {
                LocalProof::Const(n) => self.m.info().defeq.contains(&n),
                _ => false,
            };
            let i = ctx.local.len() as u32;
            if pre { ctx.local_pre.insert(keys, i) } else { ctx.local_post.insert(keys, i) }
            ctx.local.push(LocalThm { proof, perm: *perm, rfl, origin: origin.clone(), keys: keys.clone(), prio });
        }
        Ok(())
    }

    /// The auxiliary lemmas `mkSimpTheoremFromConst` makes of `c`'s preprocessed forms: over `c`'s universe
    /// parameters, `@[defeq]` for the `←` form of a `defeq` theorem or as `inferDefEqAttr` gives it.
    fn simp_aux_lemmas(&mut self, c: Name, inv: bool, tagged: bool) -> R<Vec<Name>> {
        let lparams = self.m.find(c).expect("a simp argument's constant").lparams.clone();
        let us: Vec<Level> = lparams.iter().map(|&p| self.m.st().lv.param(p)).collect();
        let val = self.m.st().cnst(c, &us);
        let mut out = Vec::new();
        for (p, t) in self.preprocess(val, inv)? {
            let t = self.m.instantiate_mvars(t);
            out.push(self.mk_aux_lemma_kind(lparams.clone(), t, p, "_simp", true, true, inv && tagged));
        }
        Ok(out)
    }

    /// Whether the type of `h`, under its binders at reducible transparency, is an equation.
    fn concludes_in_eq(&mut self, h: Expr) -> R<bool> {
        let saved = self.m.lctx();
        let t = self.m.infer(h)?;
        let (_, body) = self.m.with_transparency(T::Reducible, |m| m.forall_telescope_reducing(t));
        let (f, args) = self.m.st_ref().app_args(body);
        let r = self.m.st_ref().is_const_of(f, self.m.k().eq) && args.len() == 3;
        self.m.set_lctx(saved);
        Ok(r)
    }

    /// The theorems `preprocess` makes of the constant `c`, with their keys and whether they are permutations.
    pub(super) fn const_thms(&mut self, c: Name, inv: bool) -> R<Vec<ConstThm>> {
        let s = self.m.save();
        self.m.enter_depth();
        let val = self.const_fresh_levels(c);
        let ps = self.preprocess(val, inv);
        // Lean's `shouldPreprocess`: a statement concluding in an equation is the constant itself.
        let eq = self.concludes_in_eq(val);
        self.m.exit_depth();
        self.m.restore(s);
        let ps = ps?;
        let plain = !inv && eq?;
        // Stock's keys where the statement has `no_index` annotations.
        let stock = self.m.info().no_index_keys.get(&(c, inv)).filter(|ks| ks.len() == ps.len()).cloned();
        let mut out = Vec::new();
        for i in 0..ps.len() {
            let proof = if plain { LocalProof::Const(c) } else { LocalProof::ConstPre(c, i as u32, inv) };
            if let Some((keys, perm)) = self.local_proof_keys_val(proof)? {
                let keys = match &stock {
                    Some(ks) => ks[i].clone(),
                    None => keys,
                };
                out.push((proof, keys, perm));
            }
        }
        Ok(out)
    }

    fn add_eqn1_thm(&mut self, ctx: &mut SimpCtx, c: Name, pre: bool) -> R<()> {
        let proof = LocalProof::Eqn1(c);
        let Some((keys, perm)) = self.local_proof_keys_val(proof)? else { return Ok(()) };
        let i = ctx.local.len() as u32;
        if pre { ctx.local_pre.insert(&keys, i) } else { ctx.local_post.insert(&keys, i) }
        ctx.local.push(LocalThm { proof, perm, rfl: false, origin: super::simp_stats::Origin::Decl { name: c, post: !pre, inv: false }, keys, prio: DEFAULT_PRIO });
        Ok(())
    }

    /// The keys of a local theorem, its proof instantiated in a fresh metavariable depth.
    fn local_proof_keys_val(&mut self, p: LocalProof) -> R<Option<(Vec<crate::meta::discr::Key>, bool)>> {
        let s = self.m.save();
        self.m.enter_depth();
        let r = self.local_proof(p).and_then(|v| self.thm_keys(v, false, FxHashSet::default(), false));
        self.m.exit_depth();
        self.m.restore(s);
        r
    }

    /// Lean's `abstractMVars` on a simp term argument: its unassigned metavariables become the
    /// binders of `fun xs => e`, each after those its type mentions, and its universe metavariables
    /// the universe parameters returned.
    fn abstract_term_mvars(&mut self, e: Expr) -> R<(Expr, Levels)> {
        let e = self.abstract_expr_mvars(e)?;
        let mut lms = Vec::new();
        self.collect_level_mvars(e, &mut lms, &mut FxHashSet::default());
        let mut map: FxHashMap<u32, Level> = FxHashMap::default();
        for &m in &lms {
            let n = self.m.fresh_name("u");
            map.insert(m, self.m.st().lv.param(n));
        }
        let e = if map.is_empty() {
            e
        } else {
            self.m.st().replace(e, &mut |st, sub, _| {
                if !st.ex.has_lmvar(sub) {
                    return Some(sub);
                }
                match st.get(sub) {
                    E::Sort(l) => {
                        let l = subst_level_mvars(&mut st.lv, l, &map);
                        Some(st.sort(l))
                    }
                    E::Const(c, us) => {
                        let us: Vec<Level> = st.lv.list_get(us).to_vec();
                        let us: Vec<Level> = us.into_iter().map(|u| subst_level_mvars(&mut st.lv, u, &map)).collect();
                        Some(st.cnst(c, &us))
                    }
                    _ => None,
                }
            })
        };
        let ps: Vec<Level> = lms.iter().map(|m| map[m]).collect();
        Ok((e, self.m.st().lv.list(&ps)))
    }

    /// The unassigned metavariables of `e` as the binders of `fun xs => e`, each after those its type
    /// mentions; `e` itself when there are none.
    pub(super) fn abstract_expr_mvars(&mut self, e: Expr) -> R<Expr> {
        let ms = self.mvars_no_delayed_pub(e);
        if ms.is_empty() {
            return Ok(e);
        }
        let saved = self.m.lctx();
        let mut map: FxHashMap<u32, Expr> = FxHashMap::default();
        let mut xs = Vec::new();
        let mut todo: Vec<(u32, bool)> = ms.iter().rev().map(|&m| (m, false)).collect();
        while let Some((m, ready)) = todo.pop() {
            if map.contains_key(&m) {
                continue;
            }
            let ty = self.m.mdecl(m).ty;
            let ty = self.m.instantiate_mvars(ty);
            if !ready {
                todo.push((m, true));
                for d in self.mvars_no_delayed_pub(ty).into_iter().rev() {
                    if !map.contains_key(&d) {
                        todo.push((d, false));
                    }
                }
                continue;
            }
            let ty = self.replace_mvars(ty, &map);
            let xn = self.m.n("x");
            let x = self.m.push_local(xn, ty, None, BI::Default, false);
            map.insert(m, x);
            xs.push(x);
        }
        let body = self.replace_mvars(e, &map);
        let r = self.m.mk_lambda(&xs, body);
        self.m.set_lctx(saved);
        r
    }

    /// `withSimpIndexConfig` and `simpGlobalConfig` for discrimination tree keys: projections are left alone
    /// (`proj := .no`), so that `f (a, b).1` is an instance of the pattern `f ?x.1`.
    fn with_simp_index<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let old = self.m.cfg_mut().proj_none;
        self.m.cfg_mut().proj_none = true;
        let r = f(self);
        self.m.cfg_mut().proj_none = old;
        r
    }

    /// `withParent`: `f` with `e` as the term whose parts simp visits.
    fn with_parent<T>(&mut self, ctx: &mut SimpCtx, e: Expr, f: impl FnOnce(&mut Self, &mut SimpCtx) -> R<T>) -> R<T> {
        let outer = ctx.parent.replace(e);
        let r = f(self, ctx);
        ctx.parent = outer;
        r
    }

    /// `e` with the metavariables of `map` replaced.
    fn replace_mvars(&mut self, e: Expr, map: &FxHashMap<u32, Expr>) -> Expr {
        let ids: FxHashMap<Expr, Expr> = map.iter().map(|(&m, &x)| (self.m.st().mvar(m), x)).collect();
        self.m.st().replace(e, &mut |st, sub, _| match st.get(sub) {
            E::MVar(_) => ids.get(&sub).copied(),
            _ => None,
        })
    }

    fn add_hyp_thm(&mut self, ctx: &mut SimpCtx, h: Expr, inv: bool, pre: bool) -> R<()> {
        let origin = match self.m.st_ref().get(h) {
            E::FVar(x) => super::simp_stats::Origin::Fvar(x),
            _ => super::simp_stats::Origin::Other(Name::ANON),
        };
        self.add_hyp_thm_as(ctx, h, inv, pre, origin, DEFAULT_PRIO)
    }

    /// A hypothesis `h` as a simp lemma, left to right, post.
    pub(crate) fn add_hyp_thm_pub(&mut self, ctx: &mut SimpCtx, h: Expr) -> R<()> {
        self.add_hyp_thm(ctx, h, false, false)
    }

    pub(crate) fn add_hyp_thm_as(&mut self, ctx: &mut SimpCtx, h: Expr, inv: bool, pre: bool, origin: super::simp_stats::Origin, prio: u32) -> R<()> {
        let ps = self.m.st().lv.list(&[]);
        self.add_term_thm(ctx, h, ps, inv, pre, origin, prio)
    }

    /// The theorems of the term `h` over the universe parameters `ps`.
    fn add_term_thm(&mut self, ctx: &mut SimpCtx, h: Expr, ps: Levels, inv: bool, pre: bool, origin: super::simp_stats::Origin, prio: u32) -> R<()> {
        for (p, _) in self.preprocess(h, inv)? {
            let Some((keys, perm)) = self.thm_keys(p, ctx.cfg.zeta_delta, ctx.index_zeta_set.clone(), ctx.cfg.iota)? else { continue };
            // `mkSimpTheoremFromExpr` indexes a proof term with `noIndexAtArgs`.
            let keys = no_index_at_args(&keys);
            let i = ctx.local.len() as u32;
            if pre { ctx.local_pre.insert(&keys, i) } else { ctx.local_post.insert(&keys, i) }
            ctx.local.push(LocalThm { proof: LocalProof::Term(p, ps), perm, rfl: false, origin: origin.clone(), keys, prio });
        }
        Ok(())
    }

    /// The discrimination tree path of the left side of a theorem's equation, under the index configuration's
    /// `zetaDelta`, the let-variables it unfolds and `iota` (Lean's `simpGlobalConfig` for a global theorem, without
    /// either; a simp call's `indexConfig` and `toZetaDeltaSet` for its term arguments).
    pub(super) fn thm_keys(&mut self, val: Expr, zeta_delta: bool, zeta_set: FxHashSet<u32>, iota: bool) -> R<Option<(Vec<crate::meta::discr::Key>, bool)>> {
        let s = self.m.save();
        self.m.enter_depth();
        let r = (|| {
            let t = self.m.infer(val)?;
            let n = self.expected_num_args(t).0;
            let (_, _, ty) = self.meta_telescope(t, n);
            let ty = self.m.whnf(ty);
            let Some((_, lhs, rhs, _)) = self.eq_parts(ty) else { return Ok(None) };
            let lhs = self.m.instantiate_mvars(lhs);
            let rhs = self.m.instantiate_mvars(rhs);
            let perm = self.is_perm(lhs, rhs, &mut FxHashMap::default());
            let old = self.m.cfg_mut().no_iota;
            self.m.cfg_mut().no_iota = !iota;
            let keys = self.with_simp_index(|me| me.m.with_zeta_delta(zeta_delta, zeta_set, |m| m.dt_path(lhs)));
            self.m.cfg_mut().no_iota = old;
            let keys = keys?;
            if self.trace_simp {
                eprintln!("  keys of {}: {:?}", self.show(lhs), keys);
            }
            Ok(Some((keys, perm)))
        })();
        self.m.exit_depth();
        self.m.restore(s);
        r
    }

    /// Lean's `isPerm`: the two sides are equal up to a renaming of metavariables.
    fn is_perm(&mut self, a: Expr, b: Expr, map: &mut FxHashMap<u32, u32>) -> bool {
        let st = self.m.st_ref();
        match (st.get(a), st.get(b)) {
            (E::App(f1, a1), E::App(f2, a2)) => self.is_perm(f1, f2, map) && self.is_perm(a1, a2, map),
            (E::MVar(x), E::MVar(y)) => match map.get(&x) {
                Some(&z) => z == y,
                None => {
                    map.insert(x, y);
                    true
                }
            },
            (E::Pi(_, _, d1, b1), E::Pi(_, _, d2, b2)) | (E::Lam(_, _, d1, b1), E::Lam(_, _, d2, b2)) => self.is_perm(d1, d2, map) && self.is_perm(b1, b2, map),
            (E::Proj(_, i, x), E::Proj(_, j, y)) => i == j && self.is_perm(x, y, map),
            (E::MData(_, x), _) => self.is_perm(x, b, map),
            (_, E::MData(_, y)) => self.is_perm(a, y, map),
            _ => a == b,
        }
    }

    /// `simp … at loc` on the main goal (Lean's `simpLocation`).
    pub(super) fn tac_simp(&mut self, stx: &Syntax, goals: &mut Vec<u32>) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let only = stx.arg(3).nargs() > 0;
        let mut ctx = self.simp_ctx(only, &stx.arg(1), &stx.arg(4), g, false)?;
        ctx.disch = Self::discharger(&stx.arg(2));
        let loc = stx.arg(5);
        self.simp_location(&mut ctx, &loc, goals)?;
        Ok(())
    }

    /// Lean's `simpLocation`: `simpGoal` on the main goal at the location's hypotheses (at `*`, the nondependent
    /// propositional ones) and its target; the main goal replaced by the result. The run's statistics.
    pub(crate) fn simp_location(&mut self, ctx: &mut SimpCtx, loc: &Syntax, goals: &mut Vec<u32>) -> R<super::simp_stats::SimpStats> {
        let g = self.main_goal_pub(goals)?;
        let mut hyps: Vec<u32> = Vec::new();
        let target;
        let lctx = self.m.mdecl(g).lctx;
        self.m.set_lctx(lctx);
        let location = if loc.nargs() == 0 { Some((Vec::new(), true)) } else { self.expand_location(loc) };
        if location.is_none() {
            // Lean's `simpLocation` at `*`: `getNondepPropHyps`, inaccessible ones included.
            hyps = self.nondep_prop_hyps(g);
            target = true;
        } else {
            let (hs, t) = location.unwrap();
            for h in &hs {
                let Some(n) = h.ident_name() else { return err("simp at: hypothesis expected") };
                let Some((x, _)) = self.resolve_local(n) else { return err("simp at: unknown hypothesis") };
                hyps.push(self.m.fvar_id(x));
            }
            target = t;
        }
        let (r, stats) = self.simp_goal(ctx, g, target, &hyps, Default::default())?;
        match r {
            Some((_, ng)) => goals[0] = ng,
            None => { goals.remove(0); }
        }
        Ok(stats)
    }

    /// Lean's `simpGoal`: the hypotheses `hyps` and (when `target`) the target of `g` simplified, the statistics
    /// `stats` extended. `None` when the goal closed, else the hypotheses asserted anew and the new goal.
    pub(crate) fn simp_goal(&mut self, ctx: &mut SimpCtx, g: u32, target: bool, hyps: &[u32], stats: super::simp_stats::SimpStats)
        -> R<(Option<(Vec<u32>, u32)>, super::simp_stats::SimpStats)> {
        ctx.stats = stats;
        let r = self.simp_goal_core(ctx, g, hyps, target);
        let stats = std::mem::take(&mut ctx.stats);
        Ok((r?, stats))
    }

    fn simp_goal_core(&mut self, ctx: &mut SimpCtx, g: u32, hyps: &[u32], target: bool) -> R<Option<(Vec<u32>, u32)>> {
        let lctx = self.m.mdecl(g).lctx;
        // Every hypothesis simplified in `g`'s context; one with a proof asserted afterwards (`assertHypotheses`, the
        // old ones cleared by `tryClearMany`), one without replaced in place (`replaceLocalDeclDefEq`), here by new
        // variables, `sub` mapping `g`'s variables to `cur`'s.
        let mut cur = g;
        let mut asserted = Vec::new();
        let mut sub = super::goal::FVarSubst::default();
        let mut to_assert: Vec<(Name, Expr, Expr)> = Vec::new();
        let mut replaced = Vec::new();
        for &x in hyps {
            self.m.set_lctx(lctx);
            let (name, ty) = {
                let d = self.m.fdecl(x);
                (d.name, d.ty)
            };
            let ty = self.m.instantiate_mvars(ty);
            // A hypothesis is simplified without itself as a theorem (`eraseTheorem (.fvar fvarId)`).
            let fresh = ctx.erased_fvars.insert(x);
            let r = self.simp_main(ctx, ty);
            if fresh {
                ctx.erased_fvars.remove(&x);
            }
            let r = r?;
            let xe = self.m.st().fvar(x);
            match r.proof {
                Some(p) => {
                    let u = self.m.get_level(ty)?;
                    let hv = self.mk_const_app("Eq.mp", &[u], &[ty, r.expr, p, xe]);
                    if ctx.may_close_goal && self.is_false(r.expr) {
                        self.close_false(cur, &sub, hv)?;
                        return Ok(None);
                    }
                    to_assert.push((name, r.expr, hv));
                }
                None => {
                    if self.is_false(r.expr) {
                        self.close_false(cur, &sub, xe)?;
                        return Ok(None);
                    }
                    let t = self.m.instantiate_mvars(r.expr);
                    if t != ty {
                        let x2 = self.fsub_apply(&sub, xe);
                        let x2 = self.m.fvar_id(x2);
                        let t = self.fsub_apply(&sub, t);
                        self.goal_type(cur);
                        let (s2, g2) = self.replace_local_defeq(cur, x2, t)?;
                        for v in sub.values_mut() {
                            *v = self.fsub_apply(&s2, *v);
                        }
                        for (k, v) in s2 {
                            sub.entry(k).or_insert(v);
                        }
                        cur = g2;
                    }
                    replaced.push(x);
                }
            }
        }
        if target {
            match self.simp_target(ctx, cur)? {
                None => {
                    return Ok(None);
                }
                Some(ng) => cur = ng,
            }
        }
        if !to_assert.is_empty() {
            // `assertHypotheses`: `?new : (h₁ : T₁) → … → target`, `cur := ?new v₁ … vₙ`, then `introNP`.
            let target = self.goal_type(cur);
            let hs: Vec<(Name, Expr, Expr)> = to_assert.into_iter().map(|(n, t, v)| (n, self.fsub_apply(&sub, t), self.fsub_apply(&sub, v))).collect();
            let mut t = target;
            for (i, &(n, ty, _)) in hs.iter().enumerate().rev() {
                let ty = self.m.st().lift_loose(ty, 0, i as u32);
                t = self.m.st().pi(n, BI::Default, ty, t);
            }
            let ng = self.new_goal_of(cur, t);
            let vals: Vec<Expr> = hs.iter().map(|h| h.2).collect();
            let v = self.m.st().apps(ng, &vals);
            self.m.assign(cur, v);
            let ng = self.mvar_id(ng);
            let names: Vec<Name> = hs.iter().map(|h| h.0).collect();
            let (xs, ng) = self.intro_n(ng, hs.len(), &names, false, true)?;
            asserted = xs;
            cur = ng;
        }
        // `tryClearMany`: the hypotheses not replaced, last first.
        for &x in hyps.iter().rev() {
            if replaced.contains(&x) {
                continue;
            }
            let xe = self.m.st().fvar(x);
            let x2 = self.fsub_apply(&sub, xe);
            let x2 = self.m.fvar_id(x2);
            self.goal_type(cur);
            cur = self.try_clear(cur, x2);
        }
        if ctx.cfg.fail_if_unchanged && cur == g {
            return err("`simp` made no progress");
        }
        Ok(Some((asserted, cur)))
    }

    /// `mkFalseElim`: goal `g` closed by `h : False`, a term over the variables `sub` maps to `g`'s.
    fn close_false(&mut self, g: u32, sub: &super::goal::FVarSubst, h: Expr) -> R<()> {
        let target = self.goal_type(g);
        let h = self.fsub_apply(sub, h);
        let u = self.m.get_level(target)?;
        let v = self.mk_const_app("False.elim", &[u], &[target, h]);
        self.m.assign(g, v);
        Ok(())
    }

    /// Simplify hypothesis `x` of goal `g`: `False` closes the goal, otherwise the goal continues
    /// with the new hypothesis (`Eq.mp`).
    /// `simpLocalDecl`: the goal with the hypothesis `x` simplified, `None` when it closed.
    pub(super) fn simp_hyp_open(&mut self, ctx: &mut SimpCtx, g: u32, x: u32) -> R<Option<u32>> {
        Ok(match self.simp_hyp(ctx, g, x)? {
            HypResult::Closed => None,
            HypResult::Same => Some(g),
            HypResult::New(ng) => Some(ng),
        })
    }

    fn simp_hyp(&mut self, ctx: &mut SimpCtx, g: u32, x: u32) -> R<HypResult> {
        let d = self.m.mdecl(g);
        let (target, lctx) = (d.ty, d.lctx);
        self.m.set_lctx(lctx);
        let ty = self.m.fdecl(x).ty;
        let ty = self.m.instantiate_mvars(ty);
        let r = self.simp_main(ctx, ty)?;
        if self.eqv(ctx, r.expr, ty) && r.proof.is_none() {
            return Ok(HypResult::Same);
        }
        let xe = self.m.st().fvar(x);
        let hv = match r.proof {
            None => xe,
            Some(p) => {
                let u = self.m.get_level(ty)?;
                self.mk_const_app("Eq.mp", &[u], &[ty, r.expr, p, xe])
            }
        };
        if ctx.may_close_goal && self.is_false(r.expr) {
            let u = self.m.get_level(target)?;
            let v = self.mk_const_app("False.elim", &[u], &[target, hv]);
            self.m.assign(g, v);
            return Ok(HypResult::Closed);
        }
        Ok(HypResult::New(self.replace_hyp_simp_result(g, x, r.expr, hv)?))
    }

    /// Lean's `applySimpResultToLocalDeclCore` with a new type: hypothesis `x` of goal `g` asserted anew as `hv :
    /// new_ty` at the end of the context (`assert`, `intro1P`), the old one cleared unless something depends on it
    /// (`tryClear`); the other hypotheses keep their variables. The new goal is returned.
    pub(super) fn replace_hyp_simp_result(&mut self, g: u32, x: u32, new_ty: Expr, hv: Expr) -> R<u32> {
        let d = self.m.mdecl(g);
        let (target, lctx) = (d.ty, d.lctx);
        let name = self.m.fdecl(x).name;
        let target = self.m.instantiate_mvars(target);
        // `tryClear` of the old hypothesis fails when the target, another hypothesis or the new type (a simp
        // argument's proof may mention it) depends on it.
        let new_inst = self.m.instantiate_mvars(new_ty);
        let depends = self.mentions(target, x) || self.mentions(new_inst, x) || self.m.ctx_fvars(lctx).into_iter().any(|y| y != x && {
            // Through the metavariables assigned since the declaration (a `by` proof in its type).
            let t = self.m.fdecl(y).ty;
            let t = self.m.instantiate_mvars(t);
            self.mentions(t, x)
        });
        let c = if depends { lctx } else { self.m.ctx_erase(lctx, &[x]) };
        self.m.set_lctx(c);
        // `replaceLocalDecl`'s `assert` and `intro`: `?new hv`, `?new := fun h => ?ng`, the application beta-reduced
        // when instantiated, once `?ng` is solved.
        let tag = self.m.mdecl(g).user_name;
        let arrow_ty = {
            let b = self.m.st().lift_loose(target, 0, 1);
            self.m.st().pi(name, BI::Default, new_ty, b)
        };
        let new = self.m.new_mvar_named(arrow_ty, crate::meta::MKind::SyntheticOpaque, tag);
        let h = self.m.push_local(name, new_ty, None, BI::Default, false);
        let ng = self.new_goal_of(g, target);
        let lam = self.m.mk_lambda(&[h], ng)?;
        self.m.set_lctx(lctx);
        let E::MVar(nid) = self.m.st_ref().get(new) else { unreachable!("a fresh metavariable") };
        self.m.assign(nid, lam);
        let v = self.m.st().app(new, hv);
        self.m.assign(g, v);
        Ok(self.mvar_id(ng))
    }

    /// `simp_all [args]` (Lean's `SimpAll.main`): every propositional hypothesis is a simp theorem;
    /// each hypothesis no other declaration or the target depends on is simplified by the others
    /// until nothing changes, then the target. The changed hypotheses (and those after the first
    /// changed one) are asserted anew and the old ones cleared where possible.
    pub(super) fn tac_simp_all(&mut self, stx: &Syntax, goals: &mut Vec<u32>) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let only = stx.arg(3).nargs() > 0;
        // `Simp.ConfigCtx`: `contextual` unless the configuration says otherwise.
        let cfg = self.simp_config_from(&stx.arg(1), SimpCfg { contextual: true, ..SimpCfg::default() })?;
        let mut ctx = self.simp_ctx_with(cfg, only, &stx.arg(4), g, false)?;
        ctx.disch = Self::discharger(&stx.arg(2));
        match self.simp_all(&mut ctx, g, Default::default())?.0 {
            None => {
                goals.remove(0);
            }
            Some(ng) => goals[0] = ng,
        }
        Ok(())
    }

    /// Lean's `simpAll`: the goal `g`'s propositional hypotheses as theorems, each nondependent one simplified by the
    /// others until nothing changes, then the target; the changed hypotheses (and those after the first changed one)
    /// asserted anew and the old ones cleared where possible. `None` when the goal closed; the statistics `stats`
    /// extended.
    pub(crate) fn simp_all(&mut self, ctx: &mut SimpCtx, g: u32, stats: super::simp_stats::SimpStats)
        -> R<(Option<u32>, super::simp_stats::SimpStats)> {
        ctx.stats = stats;
        let r = self.simp_all_core(ctx, g);
        let stats = std::mem::take(&mut ctx.stats);
        Ok((r?, stats))
    }

    fn simp_all_core(&mut self, ctx: &mut SimpCtx, g: u32) -> R<Option<u32>> {
        struct Entry {
            fvar: u32,
            name: Name,
            id: super::simp_stats::Origin,
            orig: Expr,
            ty: Expr,
            proof: Expr,
        }
        let fail = ctx.cfg.fail_if_unchanged;
        let target = self.goal_type(g);
        let xs = self.local_hyps();
        let id_base = self.m.n("_simp_all");
        let mut next_id = 0u64;
        let mut entries = Vec::new();
        for x in self.local_hyps() {
            let (ty, name) = {
                let d = self.m.fdecl(x);
                (d.ty, d.name)
            };
            if ctx.erased_fvars.contains(&x) || !self.m.is_prop(ty) {
                continue;
            }
            let h = self.m.st().fvar(x);
            let id = super::simp_stats::Origin::Fvar(x);
            self.add_hyp_thm_as(ctx, h, false, false, id.clone(), DEFAULT_PRIO)?;
            let dep = self.mentions(target, x) || xs.iter().any(|&y| y != x && {
                let t = self.m.fdecl(y).ty;
                self.mentions(t, x)
            });
            if !dep {
                let ty = self.m.instantiate_mvars(ty);
                entries.push(Entry { fvar: x, name, id, orig: ty, ty, proof: h });
            }
        }
        let mut cur = g;
        let closed = 'run: loop {
            let mut modified = false;
            for i in 0..entries.len() {
                let (ty, proof) = (entries[i].ty, entries[i].proof);
                // The entry is not a theorem while it is simplified (`eraseTheorem entry.id`).
                let fresh = ctx.erase_origin(&entries[i].id);
                self.goal_type(cur);
                let r = self.simp_main(ctx, ty);
                if fresh {
                    ctx.unerase_origin(&entries[i].id);
                }
                let r = r?;
                let proof2 = match r.proof {
                    None => proof,
                    Some(p) => self.mk_const_app("Eq.mp", &[crate::level::LevelStore::ZERO], &[ty, r.expr, p, proof]),
                };
                if self.is_false(r.expr) {
                    let t = self.goal_type(cur);
                    let u = self.m.get_level(t)?;
                    let v = self.mk_const_app("False.elim", &[u], &[t, proof2]);
                    self.m.assign(cur, v);
                    break 'run true;
                }
                if !self.eqv(ctx, r.expr, ty) {
                    // `applySimpResult`: a change without a proof is a type hint.
                    let proof2 = if r.proof.is_none() { self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[r.expr, proof2]) } else { proof2 };
                    // The hypothesis as it was is no longer a theorem (`eraseTheorem (.fvar entry.fvarId)`); its new
                    // form is, by a new id (`.other (← mkFreshId)`).
                    ctx.erased_fvars.insert(entries[i].fvar);
                    let id2 = super::simp_stats::Origin::Other(self.m.st().names.num(id_base, next_id));
                    next_id += 1;
                    let hint = self.mk_const_app("id", &[crate::level::LevelStore::ZERO], &[r.expr, proof2]);
                    self.add_hyp_thm_as(ctx, hint, false, false, id2.clone(), DEFAULT_PRIO)?;
                    entries[i].ty = r.expr;
                    entries[i].proof = proof2;
                    entries[i].id = id2;
                    modified = true;
                }
            }
            let before = self.m.mdecl(cur).ty;
            match self.simp_target(ctx, cur)? {
                None => break true,
                Some(ng) => {
                    if ng != cur || self.m.mdecl(ng).ty != before {
                        modified = true;
                    }
                    cur = ng;
                }
            }
            if !modified {
                break false;
            }
        };
        if closed {
            return Ok(None);
        }
        // `assertHypotheses` then `tryClearMany`.
        let mut assert = Vec::new();
        let mut clear = Vec::new();
        let mut changed = false;
        for e in &entries {
            if self.is_true(e.ty) {
                clear.push(e.fvar);
            } else if changed || e.ty != e.orig {
                clear.push(e.fvar);
                assert.push((e.name, e.ty, e.proof));
                changed = true;
            }
        }
        if fail && cur == g && assert.is_empty() && clear.is_empty() {
            return err("simp_all made no progress");
        }
        let t = self.goal_type(cur);
        let saved = self.m.lctx();
        let mut hs = Vec::new();
        for &(n, ty, _) in &assert {
            hs.push(self.m.push_local(n, ty, None, BI::Default, false));
        }
        let ng = self.m.new_mvar(t, crate::meta::MKind::SyntheticOpaque);
        let lam = self.m.mk_lambda(&hs, ng)?;
        self.m.set_lctx(saved);
        let proofs: Vec<Expr> = assert.iter().map(|a| a.2).collect();
        // `assertHypotheses` and `introNP`: the application beta-reduced as `instantiateMVars` does it.
        let v = self.m.st().beta(lam, &proofs);
        self.m.assign(cur, v);
        let mut out = self.mvar_id(ng);
        for x in clear.into_iter().rev() {
            if let Ok(g2) = self.clear(out, x) {
                out = g2;
            }
        }
        Ok(Some(out))
    }

    /// `unfold ids (at loc)?` (Lean's `evalUnfold`): each declaration by `Meta.unfold`, each `let`
    /// variable by its value.
    pub(super) fn tac_unfold(&mut self, stx: &Syntax, goals: &mut Vec<u32>) -> R<()> {
        for id in stx.arg(1).args() {
            let g = self.main_goal_pub(goals)?;
            let lctx = self.m.mdecl(g).lctx;
            self.m.set_lctx(lctx);
            let mut ctx = self.unfold_ctx(id)?;
            let Some((hyps, target)) = self.expand_location(&stx.arg(2)) else {
                self.simp_location(&mut ctx, &stx.arg(2), goals)?;
                continue;
            };
            ctx.may_close_goal = false;
            // `withLocation`: each hypothesis (`unfoldLocalDecl`), then the target (`unfoldTarget`).
            for h in hyps {
                let g = self.main_goal_pub(goals)?;
                let lctx = self.m.mdecl(g).lctx;
                self.m.set_lctx(lctx);
                let Some(n) = h.ident_name() else { return err("unfold at: hypothesis expected") };
                let Some((x, _)) = self.resolve_local(n) else { return err("unfold at: unknown hypothesis") };
                let x = self.m.fvar_id(x);
                goals[0] = self.unfold_local_decl(&mut ctx, g, x)?;
            }
            if target {
                let g = self.main_goal_pub(goals)?;
                let t = self.goal_type(g);
                match self.simp_target(&mut ctx, g)? {
                    Some(ng) if ng == g && self.goal_type(ng) == t => return err("unfold: failed to unfold the target"),
                    Some(ng) => goals[0] = ng,
                    None => unreachable!("the goal is left open"),
                }
            }
        }
        Ok(())
    }

    /// Lean's `unfoldLocalDecl`: the hypothesis `x` unfolded; without a proof, its type replaced by the
    /// definitionally equal one (`replaceLocalDeclDefEq`), the hypotheses depending on it following it.
    fn unfold_local_decl(&mut self, ctx: &mut SimpCtx, g: u32, x: u32) -> R<u32> {
        let ty = self.m.fdecl(x).ty;
        let ty = self.m.instantiate_mvars(ty);
        let r = self.simp_main(ctx, ty)?;
        if r.expr == ty && r.proof.is_none() {
            return err("unfold: failed to unfold the hypothesis");
        }
        if r.proof.is_none() {
            return Ok(self.replace_local_defeq(g, x, r.expr)?.1);
        }
        // With a proof (`applySimpResultToLocalDeclCore`): the hypothesis asserted anew, simp's cache answering again.
        Ok(self.simp_hyp_open(ctx, g, x)?.expect("a goal left open"))
    }

    /// The simp context of `unfold id` in the current local context.
    pub(super) fn unfold_ctx(&mut self, id: &Syntax) -> R<SimpCtx> {
        let Some(n) = id.ident_name() else { return err("unfold: identifier expected") };
        let pre = if let Some((x, fs)) = self.resolve_local(n) {
            if !fs.is_empty() {
                return err("unfold: unknown declaration");
            }
            UnfoldPre::Local(self.m.fvar_id(x))
        } else {
            let cs = self.resolve_name(n, id.pre(), &[])?;
            let [(c, fs)] = cs.as_slice() else { return err("unfold: ambiguous declaration") };
            let Some(c) = self.m.st_ref().const_name(*c).filter(|_| fs.is_empty()) else { return err("unfold: unknown declaration") };
            // `Meta.unfold`: `getUnfoldEqnFor?`, the unfolding equation of a recursive definition.
            if let Some(eq_def) = self.unfold_eqn_for(c, false)? {
                let mut arity = 0;
                let mut t = self.m.find(eq_def).expect("an unfolding equation").ty;
                while let E::Pi(_, _, _, b) = self.m.st_ref().get(t) {
                    arity += 1;
                    t = b;
                }
                UnfoldPre::EqDef { decl: c, eq_def, arity }
            } else {
                UnfoldPre::Delta(c)
            }
        };
        let cfg = SimpCfg::neutral();
        let mut ctx = SimpCtx::new(Vec::new(), cfg);
        ctx.simprocs = false;
        ctx.unfold_pre = Some(pre);
        Ok(ctx)
    }

    /// The tactic of an optional `(disch := tac)`.
    fn discharger(opt: &Syntax) -> Option<Syntax> {
        (opt.nargs() > 0).then(|| opt.arg(0).arg(3))
    }

    /// `simpa [args] (using e)?`: simplify the target, and `e`'s type the same way, then close the
    /// goal with it (or by assumption).
    pub(super) fn tac_simpa(&mut self, stx: &Syntax, goals: &mut Vec<u32>) -> R<()> {
        let rest = stx.arg(3);
        let g = self.main_goal_pub(goals)?;
        let only = rest.arg(2).nargs() > 0;
        let args = if rest.arg(3).nargs() > 0 { rest.arg(3).arg(0) } else { Syntax::node(self.k.null, vec![]) };
        let mut ctx = self.simp_ctx(only, &rest.arg(0), &args, g, false)?;
        ctx.disch = Self::discharger(&rest.arg(1));
        ctx.cfg.fail_if_unchanged = false;
        let using = rest.arg(4);
        let Some(ng) = self.simp_target(&mut ctx, g)? else {
            goals.remove(0);
            return Ok(());
        };
        goals[0] = ng;
        let d = self.m.mdecl(ng);
        let (t, lctx) = (d.ty, d.lctx);
        self.m.set_lctx(lctx);
        if using.nargs() == 0 {
            let this = self.m.n("this");
            if let Some(x) = self.m.ctx_find_name(lctx, this) {
                let Some((_, g)) = self.simp_goal(&mut ctx, ng, false, &[x], Default::default())?.0 else {
                    goals.remove(0);
                    return Ok(());
                };
                goals[0] = g;
            }
            return self.tac_assumption_pub(goals);
        }
        let first_mvar = self.m.num_mvars();
        let e = self.with_synthesize_partial(|el| el.elab_term(&using.arg(1), None, true, true))?;
        let e = self.m.instantiate_mvars(e);
        if self.m.collect_mvars(e).contains(&ng) {
            return err("simpa: using term contains the goal");
        }
        // Elaborate the simplified hypothesis as an identifier against the goal. This also
        // inserts implicit arguments and implicit lambdas when its type is a function.
        let name = self.m.n("h");
        let name = self.inaccessible(name);
        let ty = self.m.infer(e)?;
        let copy = self.new_goal_of(ng, t);
        let noted = self.assert_hyp(self.mvar_id(copy), name, ty, e)?;
        let (xs, noted) = self.intro_n(noted, 1, &[], false, true)?;
        if let Some((_, g)) = self.simp_goal(&mut ctx, noted, false, &xs, Default::default())?.0 {
            let target = self.goal_type(g);
            let h = self.elab(&Syntax::ident(name), Some(target))?;
            self.synthesize(super::Postpone::No)?;
            let actual = self.m.infer(h)?;
            let old = self.m.cfg_mut().assign_synthetic_opaque;
            self.m.cfg_mut().assign_synthetic_opaque = true;
            let ok = self.m.with_transparency(T::Reducible, |m| m.is_def_eq(target, actual));
            self.m.cfg_mut().assign_synthetic_opaque = old;
            if !ok? {
                return err(format!("simpa: type mismatch: {} expected {}", self.show(actual), self.show(target)));
            }
            let e = self.m.instantiate_mvars(e);
            if self.m.collect_mvars(e).iter().any(|&m| m as usize >= first_mvar) {
                return err("simpa: using term has unassigned metavariables");
            }
            self.m.assign(g, h);
        }
        self.m.assign(ng, copy);
        goals.remove(0);
        Ok(())
    }

    /// `dsimp (only)? [args] (at loc)?` on the target.
    /// Lean's `dsimpGoal` at a location: each hypothesis's type dsimplified, the goal closed when
    /// one becomes `False`, a hypothesis cleared when it becomes `True`, its type replaced otherwise;
    /// then the target as `dsimp` does it.
    fn dsimp_at(&mut self, ctx: &mut SimpCtx, loc: &Syntax, goals: &mut Vec<u32>) -> R<()> {
        let mut g = self.main_goal_pub(goals)?;
        self.goal_type(g);
        // Lean's `dsimpLocation`/`dsimpGoal`: the hypotheses by their place in the context, which
        // `replace_local_defeq` keeps.
        let (xs, target) = match self.expand_location(loc) {
            Some((hs, t)) => {
                let mut xs = Vec::new();
                for h in &hs {
                    let Some(n) = h.ident_name() else { return err("dsimp at: hypothesis expected") };
                    let Some((x, _)) = self.resolve_local(n) else { return err("dsimp at: unknown hypothesis") };
                    xs.push(self.m.fvar_id(x));
                }
                (xs, t)
            }
            None => (self.nondep_prop_hyps(g), true),
        };
        let order = self.m.ctx_fvars(self.m.lctx());
        let places: Vec<usize> = xs.iter().filter_map(|x| order.iter().position(|y| y == x)).collect();
        let mut progress = false;
        for i in places {
            self.goal_type(g);
            let x = self.m.ctx_fvars(self.m.lctx())[i];
            let t = self.m.fdecl(x).ty;
            let t = self.m.instantiate_mvars(t);
            let t2 = self.dsimp(ctx, t)?;
            if t2 == t {
                continue;
            }
            progress = true;
            if self.is_false(t2) {
                let target = self.goal_type(g);
                let u = self.m.get_level(target)?;
                let xe = self.m.st().fvar(x);
                let v = self.mk_const_app("False.elim", &[u], &[target, xe]);
                self.m.assign(g, v);
                goals.remove(0);
                return Ok(());
            }
            g = self.replace_local_defeq(g, x, t2)?.1;
        }
        goals[0] = g;
        if target {
            progress |= self.dsimp_target(ctx, goals)?;
        }
        if !progress {
            return err("dsimp made no progress");
        }
        Ok(())
    }

    /// Lean's `dsimpGoal` on the main goal's target: closed when it becomes `True` or an equation
    /// whose sides are defeq at reducible transparency, else replaced. Whether the goal changed.
    fn dsimp_target(&mut self, ctx: &mut SimpCtx, goals: &mut Vec<u32>) -> R<bool> {
        let g = goals[0];
        let t = self.goal_type(g);
        let t2 = self.dsimp(ctx, t)?;
        if self.is_true(t2) {
            let v = self.mk_const_app("True.intro", &[], &[]);
            self.m.assign(g, v);
            goals.remove(0);
            return Ok(true);
        }
        let (f, args) = self.m.st_ref().app_args(t2);
        if self.m.st_ref().is_const_of(f, self.m.k().eq) && args.len() == 3 && self.m.with_transparency(T::Reducible, |m| m.is_def_eq(args[1], args[2]))? {
            let v = self.mk_eq_refl(args[1])?;
            self.m.assign(g, v);
            goals.remove(0);
            return Ok(true);
        }
        if t2 == t {
            return Ok(false);
        }
        // `replaceTargetDefEq`: the new goal under `mkExpectedTypeHint` for the old target.
        let ng = self.new_goal_of(g, t2);
        let u = self.m.get_level(t)?;
        let v = self.mk_const_app("id", &[u], &[t, ng]);
        self.m.assign(g, v);
        goals[0] = self.mvar_id(ng);
        Ok(true)
    }

    pub(super) fn tac_dsimp(&mut self, stx: &Syntax, goals: &mut Vec<u32>) -> R<()> {
        let g = self.main_goal_pub(goals)?;
        let only = stx.arg(3).nargs() > 0;
        let mut ctx = self.simp_ctx(only, &stx.arg(1), &stx.arg(4), g, true)?;
        if stx.arg(5).nargs() > 0 {
            return self.dsimp_at(&mut ctx, &stx.arg(5), goals);
        }
        if !self.dsimp_target(&mut ctx, goals)? {
            return err("dsimp made no progress");
        }
        Ok(())
    }
}

enum HypResult {
    Closed,
    Same,
    New(u32),
}

#[derive(Clone, Default, Debug)]
pub struct ParamDeps {
    pub(super) inst: bool,
    subobject: bool,
    explicit: bool,
    pub(super) fwd: bool,
    res_dep: bool,
    is_prop: bool,
    is_dec: bool,
    /// The earlier parameters this one's type mentions.
    pub(super) back: Vec<usize>,
}

/// Lean's `CongrArgKind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Kind {
    Fixed,
    Eq,
    Cast,
    Subsingleton,
}

/// `l` with the universe metavariables of `map` replaced.
fn subst_level_mvars(lv: &mut crate::level::LevelStore, l: Level, map: &FxHashMap<u32, Level>) -> Level {
    use crate::level::LNode;
    if !lv.has_mvar(l) {
        return l;
    }
    match lv.get(l) {
        LNode::MVar(m) => map.get(&m).copied().unwrap_or(l),
        LNode::Succ(a) => {
            let a = subst_level_mvars(lv, a, map);
            lv.succ(a)
        }
        LNode::Max(a, b) => {
            let (a, b) = (subst_level_mvars(lv, a, map), subst_level_mvars(lv, b, map));
            lv.max_raw(a, b)
        }
        LNode::IMax(a, b) => {
            let (a, b) = (subst_level_mvars(lv, a, map), subst_level_mvars(lv, b, map));
            lv.imax_raw(a, b)
        }
        _ => l,
    }
}

/// Lean's `DiscrTree.mkPath` with `noIndexAtArgs` (how `simp` indexes a proof term), from the full path `keys`: an
/// application's arguments are wildcards; a projection's structure, which `pushArgs` pushes besides its arguments,
/// keeps its own key under the same rule.
fn no_index_at_args(keys: &[crate::meta::discr::Key]) -> Vec<crate::meta::discr::Key> {
    use crate::meta::discr::Key;
    // The index after the subtree starting at `i`.
    fn skip(keys: &[Key], i: usize) -> usize {
        let mut j = i + 1;
        for _ in 0..keys[i].arity() {
            j = skip(keys, j);
        }
        j
    }
    fn go(keys: &[Key], i: usize, out: &mut Vec<Key>) -> usize {
        let k = keys[i];
        out.push(k);
        match k {
            Key::Const(_, n) | Key::FVar(_, n) => {
                out.extend((0..n).map(|_| Key::Star));
                (0..n).fold(i + 1, |j, _| skip(keys, j))
            }
            Key::Proj(_, _, n) => {
                out.extend((0..n).map(|_| Key::Star));
                let j = (0..n).fold(i + 1, |j, _| skip(keys, j));
                go(keys, j, out)
            }
            Key::Arrow => go(keys, i + 1, out),
            _ => i + 1,
        }
    }
    let mut out = Vec::with_capacity(keys.len());
    go(keys, 0, &mut out);
    out
}
