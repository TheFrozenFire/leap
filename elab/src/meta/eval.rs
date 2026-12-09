//! Explicit-substitution closure evaluator for weak-head normalization and lazy projection reduction.
//!
//! Avoids eager `instantiate_lparams` / `instantiate_rev` / `Store::ex` hash-consing during
//! beta-reduction, let-reduction, delta-unfolding, and structure projection: intermediate terms
//! remain `(Expr, BEnv, LEnv)` closures in a stack-disciplined bump arena, and only surviving
//! results are materialized into `Store::ex`.
#![forbid(unsafe_code)]
use super::defeq::{Cfg, LB};
use super::{ErrMsg, Ex, LeanThrow, Meta, Msg, R, Transparency as T};
use crate::env::{Hints, Kind, TCache};
use crate::expr::{E, Expr, F_LPARAM, Node, ProjIndex, T_APP, T_BVAR, T_CONST, T_LAM, T_LET, T_MDATA, T_PI, T_PROJ, T_SORT};
use crate::level::{HAS_PARAM, Level, Levels};
use crate::name::Name;
use rustc_hash::FxHashSet;
use smallvec::SmallVec;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum WhnfKind {
    Core,
    Nat,
    Unfolded(u32),
}

/// Slice into `EvalArena::bvars` (de Bruijn order: last element is `BVar(0)`).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub(crate) struct BEnv {
    start: u32,
    len: u32,
}

impl BEnv {
    pub(crate) const EMPTY: Self = Self { start: 0, len: 0 };
    #[inline(always)]
    pub(crate) fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// Slice into `EvalArena::lparams` (`(param_name, level)` bindings).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub(crate) struct LEnv {
    start: u32,
    len: u32,
}

impl LEnv {
    pub(crate) const EMPTY: Self = Self { start: 0, len: 0 };
    #[inline(always)]
    pub(crate) fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// A term under lazy bound-variable and universe-level substitutions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Val {
    pub(crate) e: Expr,
    pub(crate) benv: BEnv,
    pub(crate) lenv: LEnv,
}

impl Val {
    #[inline(always)]
    pub(crate) fn closed(e: Expr) -> Self {
        Self { e, benv: BEnv::EMPTY, lenv: LEnv::EMPTY }
    }

    #[inline(always)]
    pub(crate) fn is_closed(self) -> bool {
        self.benv.is_empty() && self.lenv.is_empty()
    }
}

/// Application arguments in reversed order (outermost arg at `[0]`, innermost arg at `.last()`).
pub(crate) type Spine = SmallVec<[Val; 16]>;

const SEEN_CLOSED_PROJ_CAP: usize = 4096;

/// Reusable stack-disciplined bump arena for closure environments.
#[derive(Default)]
pub(crate) struct EvalArena {
    bvars: Vec<Val>,
    bquoted: Vec<Option<Expr>>,
    lparams: Vec<(Name, Level)>,
    seen_closed_proj: FxHashSet<(Expr, T, u32)>,
}

impl EvalArena {
    #[inline(always)]
    pub(crate) fn mark(&self) -> (usize, usize) {
        (self.bvars.len(), self.lparams.len())
    }

    #[inline(always)]
    pub(crate) fn truncate(&mut self, (b, l): (usize, usize)) {
        self.bvars.truncate(b);
        self.bquoted.truncate(b);
        self.lparams.truncate(l);
    }

    pub(crate) fn clear(&mut self) {
        self.bvars.clear();
        self.bquoted.clear();
        self.lparams.clear();
        self.seen_closed_proj.clear();
        if self.bvars.capacity() > 1 << 14 {
            self.bvars.shrink_to_fit();
            self.bquoted.shrink_to_fit();
        }
        if self.lparams.capacity() > 1 << 12 {
            self.lparams.shrink_to_fit();
        }
        if self.seen_closed_proj.capacity() > SEEN_CLOSED_PROJ_CAP {
            self.seen_closed_proj.shrink_to_fit();
        }
    }

    #[inline(always)]
    fn lookup_bvar(&self, benv: BEnv, idx: u32) -> Val {
        self.bvars[(benv.start + benv.len - 1 - idx) as usize]
    }

    #[inline]
    fn extend_benv(&mut self, base: BEnv, extra: &[Val]) -> BEnv {
        let start = self.bvars.len() as u32;
        let add = base.len as usize + extra.len();
        self.bvars.reserve(add);
        self.bquoted.reserve(add);
        if !base.is_empty() {
            let bs = base.start as usize;
            let be = bs + base.len as usize;
            for i in bs..be {
                let v = self.bvars[i];
                let q = self.bquoted[i];
                self.bvars.push(v);
                self.bquoted.push(q);
            }
        }
        for &v in extra {
            self.bvars.push(v);
            self.bquoted.push(if v.is_closed() { Some(v.e) } else { None });
        }
        BEnv { start, len: base.len + extra.len() as u32 }
    }

    #[inline]
    fn push_benv(&mut self, vals: &[Val]) -> BEnv {
        if vals.is_empty() {
            return BEnv::EMPTY;
        }
        let start = self.bvars.len() as u32;
        self.bvars.reserve(vals.len());
        self.bquoted.reserve(vals.len());
        for &v in vals {
            self.bvars.push(v);
            self.bquoted.push(if v.is_closed() { Some(v.e) } else { None });
        }
        BEnv { start, len: vals.len() as u32 }
    }

    #[inline]
    fn push_lenv(&mut self, ps: &[Name], us: &[Level]) -> LEnv {
        if ps.is_empty() {
            return LEnv::EMPTY;
        }
        let start = self.lparams.len() as u32;
        for (&p, &u) in ps.iter().zip(us.iter()) {
            self.lparams.push((p, u));
        }
        LEnv { start, len: ps.len() as u32 }
    }
}

/// Outcome of closure evaluation: `(val, spine, orig)` where `orig == Some(e)` means
/// nothing was reduced from the original closed expression `e`.
pub(crate) struct EvalOut {
    pub(crate) val: Val,
    pub(crate) spine: Spine,
    pub(crate) orig: Option<Expr>,
    pub(crate) kind: WhnfKind,
    pub(crate) changed: bool,
}

impl Meta {
    /// Construct a `Val`, immediately resolving `BVar` hits and pruning unneeded `BEnv`/`LEnv`.
    #[inline]
    pub(crate) fn make_val(&self, mut e: Expr, mut benv: BEnv, mut lenv: LEnv) -> Val {
        loop {
            if !benv.is_empty() {
                if self.st.ex.lbr(e) == 0 {
                    benv = BEnv::EMPTY;
                } else {
                    let node = self.st.ex.node(e);
                    if node.tag == T_BVAR && node.a < benv.len {
                        let v = self.eval_arena.lookup_bvar(benv, node.a);
                        e = v.e;
                        benv = v.benv;
                        lenv = v.lenv;
                        continue;
                    }
                }
            }
            if !lenv.is_empty() && (self.st.ex.flags(e) & F_LPARAM) == 0 {
                lenv = LEnv::EMPTY;
            }
            return Val { e, benv, lenv };
        }
    }

    #[inline]
    fn eval_level_with(&mut self, l: Level, ps: &[Name], vs: &[Level]) -> Level {
        if ps.is_empty() || (self.st.lv.flags(l) & HAS_PARAM) == 0 {
            return l;
        }
        self.st.lv.instantiate(l, ps, vs)
    }

    #[inline]
    fn eval_levels_with(&mut self, us: Levels, ps: &[Name], vs: &[Level]) -> Levels {
        if ps.is_empty() || us.0 == 0 {
            return us;
        }
        let raw_slice = self.st.lv.list_get(us);
        if raw_slice.iter().all(|&l| (self.st.lv.flags(l) & HAS_PARAM) == 0) {
            return us;
        }
        let raw: SmallVec<[Level; 8]> = SmallVec::from_slice(raw_slice);
        let mut out: SmallVec<[Level; 8]> = SmallVec::with_capacity(raw.len());
        let mut changed = false;
        for &l in &raw {
            let l2 = self.st.lv.instantiate(l, ps, vs);
            changed |= l2 != l;
            out.push(l2);
        }
        if !changed { us } else { self.st.lv.list(&out) }
    }

    #[inline]
    fn eval_levels(&mut self, us: Levels, lenv: LEnv) -> Levels {
        if lenv.is_empty() || us.0 == 0 {
            return us;
        }
        let raw_slice = self.st.lv.list_get(us);
        if raw_slice.iter().all(|&l| (self.st.lv.flags(l) & HAS_PARAM) == 0) {
            return us;
        }
        let ls = lenv.start as usize;
        let le = ls + lenv.len as usize;
        let mut ps: SmallVec<[Name; 8]> = SmallVec::with_capacity(le - ls);
        let mut vs: SmallVec<[Level; 8]> = SmallVec::with_capacity(le - ls);
        for i in ls..le {
            let (p, v) = self.eval_arena.lparams[i];
            ps.push(p);
            vs.push(v);
        }
        self.eval_levels_with(us, &ps, &vs)
    }

    /// Materialize a `Val` into a `Store::ex` `Expr` in one pass, caching quoted `benv` slots in `EvalArena`.
    pub(crate) fn quote_val(&mut self, v: Val) -> Expr {
        if v.is_closed() {
            return v.e;
        }
        let v = self.make_val(v.e, v.benv, v.lenv);
        if v.is_closed() {
            return v.e;
        }
        let mut ps: SmallVec<[Name; 8]> = SmallVec::new();
        let mut vs: SmallVec<[Level; 8]> = SmallVec::new();
        if !v.lenv.is_empty() {
            let ls = v.lenv.start as usize;
            let le = ls + v.lenv.len as usize;
            ps.reserve(le - ls);
            vs.reserve(le - ls);
            for i in ls..le {
                let (p, lv) = self.eval_arena.lparams[i];
                ps.push(p);
                vs.push(lv);
            }
        }
        let mut tcache = self.st.pool.take();
        let r = self.quote_go(v.e, 0, v.benv, &ps, &vs, &mut tcache);
        self.st.pool.give(tcache);
        r
    }

    fn quote_go(
        &mut self,
        e: Expr,
        off: u32,
        benv: BEnv,
        ps: &[Name],
        vs: &[Level],
        cache: &mut TCache,
    ) -> Expr {
        let need_b = !benv.is_empty() && self.st.ex.lbr(e) > off;
        let need_l = !ps.is_empty() && (self.st.ex.flags(e) & F_LPARAM) != 0;
        if !need_b && !need_l {
            return e;
        }
        let mut node = self.st.ex.node(e);
        if node.tag == T_BVAR {
            let j = node.a - off;
            return if j < benv.len {
                let idx = (benv.start + benv.len - 1 - j) as usize;
                let expr = match self.eval_arena.bquoted[idx] {
                    Some(x) => x,
                    None => {
                        let bv = self.eval_arena.bvars[idx];
                        let x = self.quote_val(bv);
                        self.eval_arena.bquoted[idx] = Some(x);
                        x
                    }
                };
                if off == 0 { expr } else { self.st.lift_loose(expr, 0, off) }
            } else {
                self.st.bvar(node.a - benv.len)
            };
        }
        let ckey = if need_b { off | (1 << 31) } else { 0 };
        if let Some(r) = cache.get(e, ckey) {
            return r;
        }
        let r = match node.tag & 0xff {
            T_SORT => {
                let l2 = self.eval_level_with(Level(node.a), ps, vs);
                if l2.0 == node.a { e } else { self.st.sort(l2) }
            }
            T_CONST => {
                let us2 = self.eval_levels_with(Levels(node.b), ps, vs);
                if us2.0 == node.b { e } else { self.st.cnst_l(Name(node.a), us2) }
            }
            T_APP => {
                let f2 = self.quote_go(Expr(node.a), off, benv, ps, vs, cache);
                let a2 = self.quote_go(Expr(node.b), off, benv, ps, vs, cache);
                if f2.0 == node.a && a2.0 == node.b {
                    e
                } else {
                    self.st.app(f2, a2)
                }
            }
            T_LAM | T_PI => {
                let t2 = self.quote_go(Expr(node.b), off, benv, ps, vs, cache).0;
                let b2 = self.quote_go(Expr(node.c), off + 1, benv, ps, vs, cache).0;
                if t2 == node.b && b2 == node.c {
                    e
                } else {
                    node.b = t2;
                    node.c = b2;
                    self.st.ex.intern(&self.st.lv, node)
                }
            }
            T_LET => {
                let t2 = self.quote_go(Expr(node.b), off, benv, ps, vs, cache).0;
                let v2 = self.quote_go(Expr(node.c), off, benv, ps, vs, cache).0;
                let b2 = self.quote_go(Expr(node.d), off + 1, benv, ps, vs, cache).0;
                if t2 == node.b && v2 == node.c && b2 == node.d {
                    e
                } else {
                    node.b = t2;
                    node.c = v2;
                    node.d = b2;
                    self.st.ex.intern(&self.st.lv, node)
                }
            }
            T_PROJ => {
                let x2 = self.quote_go(Expr(node.c), off, benv, ps, vs, cache).0;
                if x2 == node.c {
                    e
                } else {
                    node.c = x2;
                    self.st.ex.intern(&self.st.lv, node)
                }
            }
            T_MDATA => {
                let x2 = self.quote_go(Expr(node.b), off, benv, ps, vs, cache).0;
                if x2 == node.b {
                    e
                } else {
                    node.b = x2;
                    self.st.ex.intern(&self.st.lv, node)
                }
            }
            _ => e,
        };
        cache.put(e, ckey, r);
        r
    }

    /// Materialize `(val, spine)` into a single `Expr` (using `orig` if nothing changed).
    pub(crate) fn quote_val_spine(&mut self, val: Val, spine: &[Val], orig: Option<Expr>) -> Expr {
        if let Some(e) = orig {
            return e;
        }
        let mut head = self.quote_val(val);
        for &arg in spine.iter().rev() {
            let a = self.quote_val(arg);
            head = self.st.app(head, a);
        }
        head
    }

    /// Check if `c` is a primitive projection function `fun p.. self => self.i` with `nparams` params.
    fn eval_direct_proj(&self, c: Name, nparams: usize, us_len: usize) -> Option<u32> {
        let ci = self.find(c)?;
        if ci.lparams.len() != us_len {
            return None;
        }
        let mut body = self.env.value(&self.st, ci)?;
        for _ in 0..=nparams {
            while let E::MData(_, x) = self.st.get(body) {
                body = x;
            }
            let E::Lam(_, _, _, b) = self.st.get(body) else { return None };
            body = b;
        }
        let E::Proj(_, ProjIndex::Small(i), x) = self.st.get(body) else { return None };
        matches!(self.st.get(x), E::BVar(0)).then_some(i)
    }

    /// Extract field `i` from a closure outcome if its head is a constructor.
    #[inline]
    fn eval_extract_ctor_field(&self, out: &EvalOut, i: u32) -> Option<Val> {
        let E::Const(c, _) = self.st.get(out.val.e) else { return None };
        let ci = self.find(c)?;
        let Kind::Ctor { nparams, .. } = ci.kind else { return None };
        let field = (nparams + i) as usize;
        if field < out.spine.len() {
            Some(out.spine[out.spine.len() - 1 - field])
        } else {
            None
        }
    }

    /// Evaluate `s` in closure form and extract field `i` if it reduces to a constructor or literal.
    fn eval_project_val(&mut self, s: Val, i: u32, unfold: bool, proj_trans: Option<T>) -> R<Option<Val>> {
        let old_t = self.transparency;
        if let Some(t) = proj_trans {
            self.transparency = t;
        }
        let res = (|| -> R<Option<Val>> {
            let cacheable = unfold
                && s.is_closed()
                && !self.opts.diagnostics
                && (self.can_unfold_custom.is_none() || self.at_matcher);
            if cacheable {
                self.sync_reducibility();
                let bits = self.whnf_cache_bits();
                let no_mvar = !self.st.has_mvar(s.e);
                if no_mvar {
                    if let Some(&cached) = self.caches.whnf.get(&(s.e, self.transparency, bits)) {
                        return Ok(self.project_core(cached, i)?.map(Val::closed));
                    }
                } else if bits == 0 && self.can_unfold_custom.is_none() {
                    let memo_key = s.e.0 as u64 | (self.transparency as u64) << 32;
                    if let Some((r, state)) = self.whnf_memo.get(memo_key) && state == self.state_id() {
                        return Ok(self.project_core(Expr(r), i)?.map(Val::closed));
                    }
                }
                let outer_let = std::mem::replace(&mut self.whnf_let_mvar, false);
                let out = self.eval_loop(s, Spine::new(), Some(s.e), true);
                let let_mvar = self.whnf_let_mvar;
                self.whnf_let_mvar |= outer_let;
                self.infer_dep_mvar |= let_mvar;
                let out = out?;
                let extracted = match self.eval_extract_ctor_field(&out, i) {
                    Some(v) => Some(v),
                    None => match self.st.get(out.val.e) {
                        E::Nat(_) | E::BigNat(_) | E::Str(_) if out.spine.is_empty() => {
                            let ctor = self.to_ctor_if_lit(out.val.e)?;
                            self.project_core(ctor, i)?.map(Val::closed)
                        }
                        _ => None,
                    },
                };
                // 2-hit filter: first projection of closed `s` avoids sibling materialization;
                // on a second projection of the same unfolded `s`, cache `s -> whnf(s)` so hits 3..N are O(1).
                if no_mvar && !let_mvar && !matches!(out.kind, WhnfKind::Core) {
                    let key = (s.e, self.transparency, bits);
                    if self.eval_arena.seen_closed_proj.contains(&key) {
                        let q = self.quote_val_spine(out.val, &out.spine, out.orig);
                        self.caches.whnf.insert(key, q);
                    } else if self.eval_arena.seen_closed_proj.len() < SEEN_CLOSED_PROJ_CAP {
                        self.eval_arena.seen_closed_proj.insert(key);
                    }
                }
                return Ok(extracted);
            }
            let out = self.eval_loop(s, Spine::new(), s.is_closed().then_some(s.e), unfold)?;
            if let Some(v) = self.eval_extract_ctor_field(&out, i) {
                return Ok(Some(v));
            }
            match self.st.get(out.val.e) {
                E::Nat(_) | E::BigNat(_) | E::Str(_) if out.spine.is_empty() => {
                    let ctor = self.to_ctor_if_lit(out.val.e)?;
                    Ok(self.project_core(ctor, i)?.map(Val::closed))
                }
                _ => Ok(None),
            }
        })();
        self.transparency = old_t;
        res
    }

    /// Core explicit-substitution WHNF loop. Caller manages `eval_arena` mark/truncate if needed.
    pub(crate) fn eval_loop(
        &mut self,
        mut val: Val,
        mut spine: Spine,
        mut orig: Option<Expr>,
        unfold: bool,
    ) -> R<EvalOut> {
        let mut unfolds: u32 = 0;
        let mut head_reduced = false;
        let mut changed = false;
        let res = (|| -> R<EvalOut> {
            loop {
                match self.st.get(val.e) {
                    E::MData(_, x) => {
                        orig = None;
                        head_reduced = true;
                        changed = true;
                        val = self.make_val(x, val.benv, val.lenv);
                    }
                    E::App(f, a) => {
                        let arg = self.make_val(a, val.benv, val.lenv);
                        spine.push(arg);
                        head_reduced = false;
                        val = self.make_val(f, val.benv, val.lenv);
                    }
                    E::BVar(j) => {
                        if j < val.benv.len {
                            orig = None;
                            head_reduced = true;
                            changed = true;
                            val = self.eval_arena.lookup_bvar(val.benv, j);
                        } else {
                            break;
                        }
                    }
                    E::FVar(x) => {
                        match self.fvars[x as usize].val.filter(|_| !self.fvars[x as usize].nondep) {
                            Some(v) if self.unfolds_let(x) => {
                                let has_m = self.st.has_mvar(v);
                                self.whnf_let_mvar |= has_m;
                                self.infer_dep_mvar |= has_m;
                                if !self.st.aliased_roots.is_empty()
                                    && self.st.aliased_roots.contains_key(&self.st.fvar_root(x))
                                {
                                    self.infer_dep_alias = true;
                                }
                                orig = None;
                                head_reduced = true;
                                changed = true;
                                val = Val::closed(v);
                            }
                            _ => break,
                        }
                    }
                    E::MVar(m) => {
                        if let Some(v) = self.assignment(m) {
                            orig = None;
                            head_reduced = true;
                            changed = true;
                            val = Val::closed(v);
                        } else if !spine.is_empty() && self.dassign.contains_key(&m) {
                            let args_fwd: SmallVec<[Expr; 16]> = spine.iter().rev().map(|&a| self.quote_val(a)).collect();
                            if let Some(r) = self.whnf_delayed(val.e, &args_fwd) {
                                orig = None;
                                head_reduced = true;
                                changed = true;
                                spine.clear();
                                val = Val::closed(r);
                            } else {
                                break;
                            }
                        } else {
                            break;
                        }
                    }
                    E::Lam(_, _, _, b) => {
                        if spine.is_empty() || (self.cfg.no_beta && !head_reduced) {
                            break;
                        }
                        orig = None;
                        head_reduced = true;
                        changed = true;
                        let mut popped: SmallVec<[Val; 16]> = SmallVec::new();
                        let mut body = b;
                        popped.push(spine.pop().unwrap());
                        while !spine.is_empty() {
                            match self.st.get(body) {
                                E::Lam(_, _, _, b2) => {
                                    popped.push(spine.pop().unwrap());
                                    body = b2;
                                }
                                E::MData(_, x) => {
                                    body = x;
                                }
                                _ => break,
                            }
                        }
                        let new_benv = if val.benv.is_empty() || self.st.ex.lbr(body) <= popped.len() as u32 {
                            self.eval_arena.push_benv(&popped)
                        } else {
                            self.eval_arena.extend_benv(val.benv, &popped)
                        };
                        val = self.make_val(body, new_benv, val.lenv);
                    }
                    E::Let(_, _, v, b, nondep) => {
                        if !self.cfg.no_zeta && (!nondep || !self.cfg.no_zeta_have) {
                            orig = None;
                            head_reduced = true;
                            changed = true;
                            let v0 = self.make_val(v, val.benv, val.lenv);
                            let mut cur = b;
                            let mut cur_benv = if val.benv.is_empty() {
                                self.eval_arena.push_benv(&[v0])
                            } else {
                                self.eval_arena.extend_benv(val.benv, &[v0])
                            };
                            while let E::Let(_, _, v2, b2, nd2) = self.st.get(cur)
                                && (!nd2 || !self.cfg.no_zeta_have)
                            {
                                let next_v = self.make_val(v2, cur_benv, val.lenv);
                                cur_benv = self.eval_arena.extend_benv(cur_benv, &[next_v]);
                                cur = b2;
                            }
                            val = self.make_val(cur, cur_benv, val.lenv);
                        } else if !self.cfg.no_zeta_unused && !self.st.has_loose_bvar(b, 0) {
                            orig = None;
                            head_reduced = true;
                            changed = true;
                            let cur = if val.benv.is_empty() && self.st.ex.lbr(b) == 0 {
                                self.consume_unused_let(b, false)
                            } else if self.st.ex.lbr(b) > 0 {
                                self.st.lower_loose(b, 1, 1)
                            } else {
                                b
                            };
                            val = self.make_val(cur, val.benv, val.lenv);
                        } else {
                            break;
                        }
                    }
                    E::Proj(_, ProjIndex::Small(i), s) if !self.cfg.proj_none => {
                        let s_val = self.make_val(s, val.benv, val.lenv);
                        let (proj_unfold, proj_trans) = if self.cfg.proj_yes {
                            (false, None)
                        } else if self.cfg.proj_i {
                            let t = match self.transparency {
                                T::All | T::Default | T::Implicit => Some(T::Instances),
                                _ => None,
                            };
                            (true, t)
                        } else {
                            (true, None)
                        };
                        if let Some(field_val) = self.eval_project_val(s_val, i, proj_unfold, proj_trans)? {
                            orig = None;
                            head_reduced = true;
                            changed = true;
                            val = field_val;
                        } else {
                            break;
                        }
                    }
                    E::Const(c, us) => {
                        // Phase 1: whnfCore reductions (matcher, recursor, quot, aux_recursor).
                        if !self.cfg.no_iota && !spine.is_empty() {
                            if self.info.matchers.contains_key(&c) {
                                let cur_e = self.quote_val_spine(val, &spine, orig);
                                match self.reduce_matcher(cur_e)? {
                                    super::whnf::Matcher::Reduced(r) => {
                                        orig = None;
                                        head_reduced = true;
                                        changed = true;
                                        spine.clear();
                                        val = Val::closed(r);
                                        continue;
                                    }
                                    super::whnf::Matcher::Partial | super::whnf::Matcher::Stuck(_) => {
                                        if !unfold || self.smart_unfolding {
                                            let kind = if unfolds > 0 { WhnfKind::Unfolded(unfolds) } else { WhnfKind::Core };
                                            return Ok(EvalOut { val: Val::closed(cur_e), spine: Spine::new(), orig: Some(cur_e), kind, changed });
                                        }
                                    }
                                    super::whnf::Matcher::NotMatcher => {}
                                }
                            }
                            if let Some(tag) = self.const_kind_tag(c) {
                                match tag {
                                    Kind::RECURSOR => {
                                        let actual_us = self.eval_levels(us, val.lenv);
                                        let args_fwd: SmallVec<[Expr; 16]> = spine.iter().rev().map(|&a| self.quote_val(a)).collect();
                                        if let Some(r) = self.reduce_rec::<true>(c, actual_us, &args_fwd)? {
                                            self.record_unfold(c);
                                            orig = None;
                                            head_reduced = true;
                                            changed = true;
                                            spine.clear();
                                            val = Val::closed(r);
                                            continue;
                                        }
                                    }
                                    Kind::QUOT => {
                                        let k = match self.find(c).map(|ci| &ci.kind) {
                                            Some(Kind::Quot(k)) => *k,
                                            _ => break,
                                        };
                                        let args_fwd: SmallVec<[Expr; 16]> = spine.iter().rev().map(|&a| self.quote_val(a)).collect();
                                        if let Some(r) = self.reduce_quot(k, &args_fwd)? {
                                            self.record_unfold(c);
                                            orig = None;
                                            head_reduced = true;
                                            changed = true;
                                            spine.clear();
                                            val = Val::closed(r);
                                            continue;
                                        }
                                    }
                                    Kind::DEFINITION if self.info.aux_recursors.contains(&c) => {
                                        let actual_us = self.eval_levels(us, val.lenv);
                                        if let Some(ci) = self.find(c)
                                            && ci.lparams.len() == self.st.lv.list_get(actual_us).len()
                                            && let Some(body) = self.env.value(&self.st, ci)
                                        {
                                            let lenv = if ci.lparams.is_empty() || (self.st.ex.flags(body) & F_LPARAM) == 0 {
                                                LEnv::EMPTY
                                            } else {
                                                let ps: SmallVec<[Name; 8]> = SmallVec::from_slice(&ci.lparams);
                                                let usv: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(actual_us));
                                                self.eval_arena.push_lenv(&ps, &usv)
                                            };
                                            self.record_unfold(c);
                                            orig = None;
                                            head_reduced = true;
                                            changed = true;
                                            val = self.make_val(body, BEnv::EMPTY, lenv);
                                            continue;
                                        }
                                    }
                                    Kind::AXIOM if self.opts.diagnostics => {
                                        self.record_unfold_axiom(c);
                                    }
                                    _ => {}
                                }
                            }
                        }
                        if !unfold {
                            break;
                        }
                        // Phase 2: reduce_nat (only for constants in `Nat.*`).
                        if !spine.is_empty() && self.st.names.prefix(c) == self.k.nat {
                            let cur_e = self.quote_val_spine(val, &spine, orig);
                            if let Some(v) = self.reduce_nat(cur_e)? {
                                return Ok(EvalOut { val: Val::closed(v), spine: Spine::new(), orig: Some(v), kind: WhnfKind::Nat, changed: true });
                            }
                        }
                        // Phase 3: delta unfolding.
                        let kind_tag = self.const_kind_tag(c);
                        if kind_tag.is_none() && !spine.is_empty() {
                            let text = format!("Unknown constant `{}`", self.st.names.display(c));
                            let msg = Msg::Throw { lean: LeanThrow::UnknownConstant(c), args: Vec::new() };
                            return Err(Ex::error(ErrMsg::deferred_throw(text, msg)));
                        }
                        let unfoldable = kind_tag == Some(Kind::DEFINITION) && self.can_unfold_name(c);
                        if !unfoldable {
                            // Class projection at Instances/Implicit transparency (`unfold_proj_inst`).
                            if !spine.is_empty()
                                && matches!(self.transparency, T::Instances | T::Implicit)
                                && let Some(pi) = self.info.projections.get(&c).copied()
                                && pi.from_class
                                && self.with_transparency(T::Default, |m| m.can_unfold_name(c))
                            {
                                let nparams = pi.nparams as usize;
                                let actual_us = self.eval_levels(us, val.lenv);
                                let us_len = self.st.lv.list_get(actual_us).len();
                                if spine.len() > nparams
                                    && let Some(proj_i) = self.eval_direct_proj(c, nparams, us_len)
                                {
                                    let target = spine[spine.len() - 1 - nparams];
                                    if let Some(field_val) = self.eval_project_val(target, proj_i, true, Some(T::Instances))? {
                                        if self.hb.timeout == Some(super::Timeout::RecDepth) {
                                            break;
                                        }
                                        if !self.recursion_depth.try_enter(self.opts.max_rec_depth) {
                                            self.hb.timeout = Some(super::Timeout::RecDepth);
                                            break;
                                        }
                                        unfolds += 1;
                                        if !self.check_whnf_budget()? {
                                            break;
                                        }
                                        spine.truncate(spine.len() - (nparams + 1));
                                        self.record_unfold(c);
                                        orig = None;
                                        head_reduced = true;
                                        changed = true;
                                        val = field_val;
                                        continue;
                                    }
                                    break;
                                }
                                let cur_e = self.quote_val_spine(val, &spine, orig);
                                if let Some(r) = self.unfold_proj_inst(cur_e)? {
                                    let kind = if unfolds > 0 { WhnfKind::Unfolded(unfolds) } else { WhnfKind::Core };
                                    if self.hb.timeout == Some(super::Timeout::RecDepth) {
                                        return Ok(EvalOut { val: Val::closed(cur_e), spine: Spine::new(), orig: Some(cur_e), kind, changed });
                                    }
                                    if !self.recursion_depth.try_enter(self.opts.max_rec_depth) {
                                        self.hb.timeout = Some(super::Timeout::RecDepth);
                                        return Ok(EvalOut { val: Val::closed(cur_e), spine: Spine::new(), orig: Some(cur_e), kind, changed });
                                    }
                                    unfolds += 1;
                                    if !self.check_whnf_budget()? {
                                        return Ok(EvalOut { val: Val::closed(r), spine: Spine::new(), orig: Some(r), kind: WhnfKind::Unfolded(unfolds), changed: true });
                                    }
                                    orig = None;
                                    head_reduced = true;
                                    changed = true;
                                    spine.clear();
                                    val = Val::closed(r);
                                    continue;
                                }
                            } else if spine.is_empty() && self.opts.diagnostics && kind_tag == Some(Kind::AXIOM) {
                                self.record_unfold_axiom(c);
                            }
                            break;
                        }
                        if !spine.is_empty() && self.smart_unfolding && self.info.matchers.contains_key(&c) {
                            break;
                        }
                        // Smart unfolding check.
                        if let Some(sc) = self.smart_unfolding(c)
                            && (spine.is_empty() || self.const_kind_tag(sc) == Some(Kind::DEFINITION))
                        {
                            if spine.is_empty() {
                                break;
                            }
                            let cur_e = self.quote_val_spine(val, &spine, orig);
                            let kind = if unfolds > 0 { WhnfKind::Unfolded(unfolds) } else { WhnfKind::Core };
                            let Some(r) = self.unfold_definition(cur_e)? else {
                                return Ok(EvalOut { val: Val::closed(cur_e), spine: Spine::new(), orig: Some(cur_e), kind, changed });
                            };
                            if self.hb.timeout == Some(super::Timeout::RecDepth) {
                                return Ok(EvalOut { val: Val::closed(r), spine: Spine::new(), orig: Some(r), kind: WhnfKind::Unfolded(unfolds), changed: true });
                            }
                            if !self.recursion_depth.try_enter(self.opts.max_rec_depth) {
                                self.hb.timeout = Some(super::Timeout::RecDepth);
                                return Ok(EvalOut { val: Val::closed(r), spine: Spine::new(), orig: Some(r), kind: WhnfKind::Unfolded(unfolds), changed: true });
                            }
                            unfolds += 1;
                            if !self.check_whnf_budget()? {
                                return Ok(EvalOut { val: Val::closed(r), spine: Spine::new(), orig: Some(r), kind: WhnfKind::Unfolded(unfolds), changed: true });
                            }
                            orig = None;
                            head_reduced = true;
                            changed = true;
                            spine.clear();
                            val = Val::closed(r);
                            continue;
                        }
                        let actual_us = self.eval_levels(us, val.lenv);
                        let us_len = self.st.lv.list_get(actual_us).len();
                        // Fast path: reducible class field projection at Reducible transparency.
                        if !spine.is_empty()
                            && self.opts.reducible_class_field
                            && self.transparency == T::Reducible
                            && let Some(pi) = self.info.projections.get(&c).copied()
                            && pi.from_class
                        {
                            let nparams = pi.nparams as usize;
                            if spine.len() > nparams
                                && let Some(proj_i) = self.eval_direct_proj(c, nparams, us_len)
                            {
                                let target = spine[spine.len() - 1 - nparams];
                                if let Some(field_val) = self.eval_project_val(target, proj_i, true, Some(T::Instances))? {
                                    if self.hb.timeout == Some(super::Timeout::RecDepth) {
                                        break;
                                    }
                                    if !self.recursion_depth.try_enter(self.opts.max_rec_depth) {
                                        self.hb.timeout = Some(super::Timeout::RecDepth);
                                        break;
                                    }
                                    unfolds += 1;
                                    if !self.check_whnf_budget()? {
                                        break;
                                    }
                                    spine.truncate(spine.len() - (nparams + 1));
                                    self.record_unfold(c);
                                    orig = None;
                                    head_reduced = true;
                                    changed = true;
                                    val = field_val;
                                    continue;
                                }
                            }
                        }
                        let (body, ps): (Expr, SmallVec<[Name; 8]>) = {
                            let Some(ci) = self.find(c) else { break };
                            if ci.lparams.len() != us_len {
                                break;
                            }
                            let Some(body) = self.env.value(&self.st, ci) else { break };
                            let ps = if ci.lparams.is_empty() || (self.st.ex.flags(body) & F_LPARAM) == 0 {
                                SmallVec::new()
                            } else {
                                SmallVec::from_slice(&ci.lparams)
                            };
                            (body, ps)
                        };
                        if self.hb.timeout == Some(super::Timeout::RecDepth) {
                            break;
                        }
                        if !self.recursion_depth.try_enter(self.opts.max_rec_depth) {
                            self.hb.timeout = Some(super::Timeout::RecDepth);
                            break;
                        }
                        unfolds += 1;
                        if !self.check_whnf_budget()? {
                            break;
                        }
                        let lenv = if ps.is_empty() {
                            LEnv::EMPTY
                        } else {
                            let usv: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(actual_us));
                            self.eval_arena.push_lenv(&ps, &usv)
                        };
                        self.record_unfold(c);
                        orig = None;
                        head_reduced = true;
                        changed = true;
                        val = self.make_val(body, BEnv::EMPTY, lenv);
                    }
                    _ => break,
                }
            }
            let kind = if unfolds > 0 { WhnfKind::Unfolded(unfolds) } else { WhnfKind::Core };
            Ok(EvalOut { val, spine, orig, kind, changed })
        })();
        self.recursion_depth.current -= unfolds;
        res
    }

    /// Evaluate `e` to weak head normal form using the explicit-substitution closure machine.
    pub(super) fn eval_whnf_to_expr(&mut self, e: Expr) -> R<(Expr, WhnfKind)> {
        let mark = self.eval_arena.mark();
        let r = self.eval_loop(Val::closed(e), Spine::new(), Some(e), true)
            .map(|out| (self.quote_val_spine(out.val, &out.spine, out.orig), out.kind));
        self.eval_arena.truncate(mark);
        r
    }

    /// Evaluate `e` to weak head core normal form (`whnfCore`) without unfolding definitions.
    pub(super) fn eval_whnf_core(&mut self, e: Expr) -> R<Expr> {
        let mark = self.eval_arena.mark();
        let r = self.eval_loop(Val::closed(e), Spine::new(), Some(e), false)
            .map(|out| self.quote_val_spine(out.val, &out.spine, out.orig));
        self.eval_arena.truncate(mark);
        r
    }

    /// Closure-based `packed_instance_of`: follows class projections without materializing
    /// intermediate unfolded terms unless `target` is actually reached.
    pub(super) fn eval_packed_instance_of(&mut self, mut c: Name, e: Expr, target: Name) -> R<Option<Expr>> {
        let mark = self.eval_arena.mark();
        let r = (|| -> R<Option<Expr>> {
            let mut val = Val::closed(e);
            let mut spine = Spine::new();
            let mut orig = Some(e);
            loop {
                let p = match self.info.projections.get(&c) {
                    Some(&p) if p.from_class => p,
                    _ => return Ok(None),
                };
                while let E::App(f, a) = self.st.get(val.e) {
                    let arg = self.make_val(a, val.benv, val.lenv);
                    spine.push(arg);
                    val = self.make_val(f, val.benv, val.lenv);
                }
                let E::Const(hc, us) = self.st.get(val.e) else { return Ok(None) };
                if hc != c {
                    return Ok(None);
                }
                let kind_tag = self.const_kind_tag(c);
                let unfoldable = kind_tag == Some(Kind::DEFINITION) && self.can_unfold_name(c);
                let actual_us = self.eval_levels(us, val.lenv);
                let us_len = self.st.lv.list_get(actual_us).len();
                let nparams = p.nparams as usize;
                if unfoldable {
                    if !spine.is_empty()
                        && self.opts.reducible_class_field
                        && self.transparency == T::Reducible
                        && spine.len() > nparams
                        && let Some(proj_i) = self.eval_direct_proj(c, nparams, us_len)
                    {
                        let target_v = spine[spine.len() - 1 - nparams];
                        if let Some(field_val) = self.eval_project_val(target_v, proj_i, true, Some(T::Instances))? {
                            spine.truncate(spine.len() - (nparams + 1));
                            self.record_unfold(c);
                            let out = self.eval_loop(field_val, spine, None, false)?;
                            val = out.val;
                            spine = out.spine;
                            orig = out.orig;
                            let E::Const(c2, _) = self.st.get(val.e) else { return Ok(None) };
                            if c2 == target {
                                return Ok(Some(self.quote_val_spine(val, &spine, orig)));
                            }
                            c = c2;
                            continue;
                        }
                    }
                    let Some(ci) = self.find(c) else { return Ok(None) };
                    if ci.lparams.len() != us_len {
                        return Ok(None);
                    }
                    let Some(body) = self.env.value(&self.st, ci) else { return Ok(None) };
                    let lenv = if ci.lparams.is_empty() || (self.st.ex.flags(body) & F_LPARAM) == 0 {
                        LEnv::EMPTY
                    } else {
                        let ps: SmallVec<[Name; 8]> = SmallVec::from_slice(&ci.lparams);
                        let usv: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(actual_us));
                        self.eval_arena.push_lenv(&ps, &usv)
                    };
                    self.record_unfold(c);
                    let next_val = self.make_val(body, BEnv::EMPTY, lenv);
                    let out = self.eval_loop(next_val, spine, None, false)?;
                    val = out.val;
                    spine = out.spine;
                    orig = out.orig;
                } else if matches!(self.transparency, T::Instances | T::Implicit)
                    && self.with_transparency(T::Default, |m| m.can_unfold_name(c))
                {
                    if spine.len() > nparams
                        && let Some(proj_i) = self.eval_direct_proj(c, nparams, us_len)
                    {
                        let target_v = spine[spine.len() - 1 - nparams];
                        let Some(field_val) = self.eval_project_val(target_v, proj_i, true, Some(T::Instances))? else {
                            return Ok(None);
                        };
                        spine.truncate(spine.len() - (nparams + 1));
                        self.record_unfold(c);
                        let out = self.eval_loop(field_val, spine, None, false)?;
                        val = out.val;
                        spine = out.spine;
                        orig = out.orig;
                    } else {
                        let cur_e = self.quote_val_spine(val, &spine, orig);
                        let Some(next) = self.unfold_proj_inst(cur_e)? else { return Ok(None) };
                        let out = self.eval_loop(Val::closed(next), Spine::new(), Some(next), false)?;
                        val = out.val;
                        spine = out.spine;
                        orig = out.orig;
                    }
                } else {
                    return Ok(None);
                }
                let E::Const(c2, _) = self.st.get(val.e) else { return Ok(None) };
                if c2 == target {
                    return Ok(Some(self.quote_val_spine(val, &spine, orig)));
                }
                c = c2;
            }
        })();
        self.eval_arena.truncate(mark);
        r
    }

    // --- Closure-based lazy projection delta (`proj_delta`) ---

    #[inline]
    fn eval_core_defeq_out(&mut self, out: EvalOut) -> R<EvalOut> {
        if !self.opts.lazy_whnf_core {
            return self.eval_loop(out.val, out.spine, out.orig, false);
        }
        let cfg = self.cfg;
        self.cfg = Cfg { proj_i: true, proj_none: false, proj_yes: false, ..cfg };
        let r = self.eval_loop(out.val, out.spine, out.orig, false);
        self.cfg = cfg;
        r
    }

    #[inline]
    fn eval_out_eq(&self, a: &EvalOut, b: &EvalOut) -> bool {
        if let (Some(ea), Some(eb)) = (a.orig, b.orig) && ea == eb {
            return true;
        }
        a.val == b.val && a.spine.len() == b.spine.len() && a.spine == b.spine
    }

    #[inline]
    fn eval_delta_candidate(&mut self, out: &EvalOut) -> Option<(Name, Hints)> {
        let E::Const(c, _) = self.st.get(out.val.e) else { return None };
        self.unfoldable_value(c)?;
        match self.find(c)?.kind {
            Kind::Def { hints, .. } => Some((c, hints)),
            _ => None,
        }
    }

    fn eval_val_may_have_mvar(&self, v: Val) -> bool {
        if self.st.has_mvar(v.e) {
            return true;
        }
        if !v.benv.is_empty() && self.st.ex.lbr(v.e) > 0 {
            let bs = v.benv.start as usize;
            let be = bs + v.benv.len as usize;
            for i in bs..be {
                if self.eval_val_may_have_mvar(self.eval_arena.bvars[i]) {
                    return true;
                }
            }
        }
        false
    }

    fn eval_out_may_have_mvar(&self, out: &EvalOut) -> bool {
        if let Some(e) = out.orig {
            return self.st.has_mvar(e);
        }
        if self.eval_val_may_have_mvar(out.val) {
            return true;
        }
        out.spine.iter().any(|&a| self.eval_val_may_have_mvar(a))
    }

    /// Perform one delta unfolding step on a closure state `out` without quoting sibling fields.
    fn eval_unfold_one(&mut self, out: &mut EvalOut) -> R<bool> {
        let E::Const(c, us) = self.st.get(out.val.e) else { return Ok(false) };
        if !out.spine.is_empty() && self.smart_unfolding && self.info.matchers.contains_key(&c) {
            return Ok(false);
        }
        if let Some(sc) = self.smart_unfolding(c)
            && (out.spine.is_empty() || self.const_kind_tag(sc) == Some(Kind::DEFINITION))
        {
            if out.spine.is_empty() {
                return Ok(false);
            }
            let cur_e = self.quote_val_spine(out.val, &out.spine, out.orig);
            let Some(r) = self.unfold_definition(cur_e)? else { return Ok(false) };
            out.val = Val::closed(r);
            out.spine.clear();
            out.orig = Some(r);
            return Ok(true);
        }
        let actual_us = self.eval_levels(us, out.val.lenv);
        let us_len = self.st.lv.list_get(actual_us).len();
        if !out.spine.is_empty()
            && self.opts.reducible_class_field
            && self.transparency == T::Reducible
            && let Some(pi) = self.info.projections.get(&c).copied()
            && pi.from_class
        {
            let nparams = pi.nparams as usize;
            if out.spine.len() > nparams
                && let Some(proj_i) = self.eval_direct_proj(c, nparams, us_len)
            {
                let target = out.spine[out.spine.len() - 1 - nparams];
                if let Some(field_val) = self.eval_project_val(target, proj_i, true, Some(T::Instances))? {
                    out.spine.truncate(out.spine.len() - (nparams + 1));
                    self.record_unfold(c);
                    out.val = field_val;
                    out.orig = None;
                    return Ok(true);
                }
            }
        }
        let (body, ps): (Expr, SmallVec<[Name; 8]>) = {
            let Some(ci) = self.find(c) else { return Ok(false) };
            if ci.lparams.len() != us_len {
                return Ok(false);
            }
            let Some(body) = self.env.value(&self.st, ci) else { return Ok(false) };
            let ps = if ci.lparams.is_empty() || (self.st.ex.flags(body) & F_LPARAM) == 0 {
                SmallVec::new()
            } else {
                SmallVec::from_slice(&ci.lparams)
            };
            (body, ps)
        };
        let lenv = if ps.is_empty() {
            LEnv::EMPTY
        } else {
            let usv: SmallVec<[Level; 8]> = SmallVec::from_slice(self.st.lv.list_get(actual_us));
            self.eval_arena.push_lenv(&ps, &usv)
        };
        self.record_unfold(c);
        out.val = self.make_val(body, BEnv::EMPTY, lenv);
        out.orig = None;
        Ok(true)
    }

    /// True if `quick(t, s)` cannot assign or return `False` without quoting (both heads are `Const` or `Proj`).
    #[inline]
    fn eval_head_is_const_or_proj(&self, out: &EvalOut) -> bool {
        matches!(self.st.get(out.val.e), E::Const(..) | E::Proj(..))
    }

    #[inline]
    fn eval_head_is_ctor(&self, out: &EvalOut) -> bool {
        matches!(self.st.get(out.val.e), E::Const(c, _) if self.const_kind_tag(c) == Some(Kind::CTOR))
    }

    /// Closure-based `proj_delta`: reduces structure projections lazily in `EvalArena` without
    /// materializing sibling constructor fields, and tail-loops nested same-field projections.
    pub(super) fn eval_proj_delta(&mut self, t: Expr, s: Expr, i: u32) -> R<bool> {
        let mark = self.eval_arena.mark();
        let r = self.eval_proj_delta_vals(Val::closed(t), Val::closed(s), i);
        self.eval_arena.truncate(mark);
        r
    }

    fn eval_proj_delta_vals(&mut self, mut t_val: Val, mut s_val: Val, mut i: u32) -> R<bool> {
        'proj_chain: loop {
            let mut tc = self.eval_core_defeq_out(EvalOut {
                val: t_val,
                spine: Spine::new(),
                orig: t_val.is_closed().then_some(t_val.e),
                kind: WhnfKind::Core,
                changed: false,
            })?;
            let mut sc = self.eval_core_defeq_out(EvalOut {
                val: s_val,
                spine: Spine::new(),
                orig: s_val.is_closed().then_some(s_val.e),
                kind: WhnfKind::Core,
                changed: false,
            })?;
            if self.eval_out_eq(&tc, &sc) {
                return Ok(true);
            }
            if !self.eval_head_is_const_or_proj(&tc) || !self.eval_head_is_const_or_proj(&sc) {
                let tq = self.quote_val_spine(tc.val, &tc.spine, tc.orig);
                let sq = self.quote_val_spine(sc.val, &sc.spine, sc.orig);
                if self.quick(tq, sq)? == LB::True {
                    return Ok(true);
                }
                tc = EvalOut { val: Val::closed(tq), spine: Spine::new(), orig: Some(tq), kind: WhnfKind::Core, changed: false };
                sc = EvalOut { val: Val::closed(sq), spine: Spine::new(), orig: Some(sq), kind: WhnfKind::Core, changed: false };
                // Re-decompose spine if needed on next eval_loop.
                tc = self.eval_core_defeq_out(tc)?;
                sc = self.eval_core_defeq_out(sc)?;
            }
            loop {
                if tc.spine.is_empty() && sc.spine.is_empty()
                    && let (E::Proj(m1, j1, _), E::Proj(m2, j2, _)) = (self.st.get(tc.val.e), self.st.get(sc.val.e))
                    && m1 == m2
                    && self.st.ex.proj_index_eq(j1, j2)
                {
                    let tq = self.quote_val_spine(tc.val, &tc.spine, tc.orig);
                    let sq = self.quote_val_spine(sc.val, &sc.spine, sc.orig);
                    if self.checkpoint_defeq(true, |me| me.defeq(tq, sq))? {
                        return Ok(true);
                    }
                }
                let tc2 = self.eval_loop(tc.val, tc.spine, tc.orig, false)?;
                let sc2 = self.eval_loop(sc.val, sc.spine, sc.orig, false)?;
                let reduced = tc2.changed || sc2.changed;
                tc = tc2;
                sc = sc2;
                if reduced {
                    if self.eval_out_eq(&tc, &sc) {
                        return Ok(true);
                    }
                    if !self.eval_head_is_const_or_proj(&tc) || !self.eval_head_is_const_or_proj(&sc) {
                        let tq = self.quote_val_spine(tc.val, &tc.spine, tc.orig);
                        let sq = self.quote_val_spine(sc.val, &sc.spine, sc.orig);
                        if self.quick(tq, sq)? == LB::True {
                            return Ok(true);
                        }
                    }
                    continue;
                }
                let ti = self.eval_delta_candidate(&tc);
                let si = self.eval_delta_candidate(&sc);
                let (t_unfolded, s_unfolded) = match (ti, si) {
                    (None, None) => break,
                    (Some(_), None) => {
                        if !self.eval_unfold_one(&mut tc)? {
                            break;
                        }
                        (true, false)
                    }
                    (None, Some(_)) => {
                        if !self.eval_unfold_one(&mut sc)? {
                            break;
                        }
                        (false, true)
                    }
                    (Some((tcn, th)), Some((scn, sh))) => {
                        if Self::hints_lt(th, sh) {
                            if !self.eval_unfold_one(&mut tc)? {
                                break;
                            }
                            (true, false)
                        } else if Self::hints_lt(sh, th) {
                            if !self.eval_unfold_one(&mut sc)? {
                                break;
                            }
                            (false, true)
                        } else if tcn == scn && !tc.spine.is_empty() && !sc.spine.is_empty() {
                            if self.is_non_trivial_regular(tcn)
                                || self.info.matchers.contains_key(&tcn)
                                || self.eval_out_may_have_mvar(&tc)
                                || self.eval_out_may_have_mvar(&sc)
                            {
                                let tq = self.quote_val_spine(tc.val, &tc.spine, tc.orig);
                                let sq = self.quote_val_spine(sc.val, &sc.spine, sc.orig);
                                if self.try_heuristic(tq, sq)? {
                                    return Ok(true);
                                }
                            }
                            let ut = self.eval_unfold_one(&mut tc)?;
                            let us = self.eval_unfold_one(&mut sc)?;
                            if !ut && !us {
                                break;
                            }
                            (ut, us)
                        } else {
                            let ut = self.eval_unfold_one(&mut tc)?;
                            let us = self.eval_unfold_one(&mut sc)?;
                            if !ut && !us {
                                break;
                            }
                            (ut, us)
                        }
                    }
                };
                if t_unfolded {
                    tc = self.eval_core_defeq_out(tc)?;
                }
                if s_unfolded {
                    sc = self.eval_core_defeq_out(sc)?;
                }
                if self.eval_out_eq(&tc, &sc) {
                    return Ok(true);
                }
                if !self.eval_head_is_const_or_proj(&tc) || !self.eval_head_is_const_or_proj(&sc) {
                    let tq = self.quote_val_spine(tc.val, &tc.spine, tc.orig);
                    let sq = self.quote_val_spine(sc.val, &sc.spine, sc.orig);
                    match self.quick(tq, sq)? {
                        LB::True => return Ok(true),
                        LB::False => {
                            tc = self.eval_loop(tc.val, tc.spine, tc.orig, false)?;
                            sc = self.eval_loop(sc.val, sc.spine, sc.orig, false)?;
                            break;
                        }
                        LB::Undef => {}
                    }
                } else if self.eval_head_is_ctor(&tc) && self.eval_head_is_ctor(&sc) {
                    break;
                }
            }
            // try_reduce_projs in closure form: extract ONLY field `i`, never quoting sibling fields.
            if let (Some(ft), Some(fs)) = (
                self.eval_extract_ctor_field(&tc, i),
                self.eval_extract_ctor_field(&sc, i),
            ) {
                let ft = self.make_val(ft.e, ft.benv, ft.lenv);
                let fs = self.make_val(fs.e, fs.benv, fs.lenv);
                if let (E::Proj(m1, ProjIndex::Small(j1), a1), E::Proj(m2, ProjIndex::Small(j2), a2)) =
                    (self.st.get(ft.e), self.st.get(fs.e))
                    && m1 == m2
                    && j1 == j2
                    && !self.cfg.in_tc
                    && self.opts.lazy_proj_delta
                {
                    let inner_t = self.make_val(a1, ft.benv, ft.lenv);
                    let inner_s = self.make_val(a2, fs.benv, fs.lenv);
                    if self.info.is_class(m1) && self.transparency != T::Implicit {
                        return self.with_implicit_config(|me| me.eval_proj_delta_vals(inner_t, inner_s, j1));
                    }
                    t_val = inner_t;
                    s_val = inner_s;
                    i = j1;
                    continue 'proj_chain;
                }
                let fte = self.quote_val(ft);
                let fse = self.quote_val(fs);
                return self.defeq(fte, fse);
            }
            let tq = self.quote_val_spine(tc.val, &tc.spine, tc.orig);
            let sq = self.quote_val_spine(sc.val, &sc.spine, sc.orig);
            return self.try_reduce_projs(tq, sq, i);
        }
    }
}
