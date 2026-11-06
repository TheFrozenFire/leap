//! The value core: `isDefEq` on values instead of terms, as smalltt's conversion checking.
//!
//! A value is a closed term not yet looked at, a head (constant, free or metavariable) applied to
//! a spine of values, a binder closing over an environment of values, or a projection that does
//! not reduce. Evaluation substitutes nothing: bound variables are looked up in environments, a
//! constant application keeps its head and arguments and unfolds only when asked (a glued
//! value), and terms are quoted back only where they are stored or handed to the reference.
//!
//! Unification follows the reference's `defeq` step by step (quick cases, proof irrelevance,
//! `whnfCore`, lazy delta reduction, arguments in `FunInfo` order), so it takes the same
//! decisions. Steps it does not model are handed to the reference on the quoted terms, which are
//! the reference's own terms at that point: metavariable assignments, eta, projections, literals,
//! packed instances, structure eta and the fallbacks after a failed application comparison.
use super::defeq::LB;
use super::{Meta, R, Transparency as T};
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::level::Levels;
use crate::name::Name;

pub type V = u32;
type Env = u32;
const NONE: Expr = Expr(u32::MAX);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Head {
    Const(Name, Levels),
    FVar(u32),
    MVar(u32),
}

#[derive(Clone, Copy, Debug)]
pub enum VN {
    /// A term without loose bound variables, not yet looked at.
    Ex(Expr),
    /// A head applied to the spine `args..args + n`.
    App(Head, u32, u32),
    /// A `fun` or `∀` term whose loose bound variables `env` gives.
    Bind(Expr, Env),
    /// `x.i` of a value that does not reduce to a constructor, applied to a spine.
    Proj(Name, u32, V, u32, u32),
    /// A term with loose bound variables, to be evaluated in `env` when looked at.
    Thunk(Expr, Env),
}

#[derive(Default)]
pub struct Arena {
    vals: Vec<VN>,
    /// The term a value was taken apart from, when it is that term unchanged (`NONE` otherwise).
    orig: Vec<Expr>,
    spine: Vec<V>,
    /// Environment cells: a value and the rest; 0 is the empty environment.
    envs: Vec<(V, Env)>,
    pub stats: Stats,
}

#[derive(Default, Clone, Copy)]
pub struct Stats {
    /// Top-level problems the value core decided, and those it handed back whole.
    pub decided: u64,
    pub unknown: u64,
    /// Steps handed to the reference.
    pub delegated: u64,
}

impl Arena {
    fn mark(&self) -> (usize, usize, usize) {
        (self.vals.len(), self.spine.len(), self.envs.len())
    }
    fn release(&mut self, m: (usize, usize, usize)) {
        self.vals.truncate(m.0);
        self.orig.truncate(m.0);
        self.spine.truncate(m.1);
        self.envs.truncate(m.2.max(1));
    }
}

/// `Some(b)`: decided; `None`: the value core does not decide the problem.
type U = R<Option<bool>>;

impl Meta {
    fn nv(&mut self, n: VN) -> V {
        let v = self.nbe.vals.len() as V;
        self.nbe.vals.push(n);
        self.nbe.orig.push(NONE);
        v
    }
    fn node(&self, v: V) -> VN {
        self.nbe.vals[v as usize]
    }
    fn ex(&mut self, e: Expr) -> V {
        self.nv(VN::Ex(e))
    }
    fn cons(&mut self, v: V, env: Env) -> Env {
        if self.nbe.envs.is_empty() {
            self.nbe.envs.push((0, 0));
        }
        let i = self.nbe.envs.len() as Env;
        self.nbe.envs.push((v, env));
        i
    }
    fn lookup(&self, mut env: Env, mut i: u32) -> V {
        while i > 0 {
            env = self.nbe.envs[env as usize].1;
            i -= 1;
        }
        self.nbe.envs[env as usize].0
    }
    fn mk_app(&mut self, h: Head, args: &[V]) -> V {
        let start = self.nbe.spine.len() as u32;
        self.nbe.spine.extend_from_slice(args);
        self.nv(VN::App(h, start, args.len() as u32))
    }
    fn spine(&self, a: u32, n: u32) -> smallvec::SmallVec<[V; 8]> {
        smallvec::SmallVec::from_slice(&self.nbe.spine[a as usize..(a + n) as usize])
    }

    /// The value of `e` in `env`.
    fn eval(&mut self, e: Expr, env: Env) -> V {
        if env == 0 || self.st.ex.lbr(e) == 0 {
            return self.ex(e);
        }
        match self.st.get(e) {
            E::BVar(i) => self.lookup(env, i),
            E::App(..) => {
                let (f, args) = self.st.app_args(e);
                let fv = self.eval(f, env);
                let avs: smallvec::SmallVec<[V; 8]> = args.iter().map(|&a| self.thunk(a, env)).collect();
                self.apply(fv, &avs)
            }
            E::Lam(..) | E::Pi(..) => self.nv(VN::Bind(e, env)),
            E::Let(_, _, v, b, _) => {
                let vv = self.thunk(v, env);
                let env2 = self.cons(vv, env);
                self.eval(b, env2)
            }
            E::Proj(s, i, x) => {
                let xv = self.thunk(x, env);
                self.nv(VN::Proj(s, i, xv, 0, 0))
            }
            _ => self.ex(e),
        }
    }
    /// `e` in `env`, evaluated when looked at.
    fn thunk(&mut self, e: Expr, env: Env) -> V {
        if env == 0 || self.st.ex.lbr(e) == 0 {
            return self.ex(e);
        }
        if let E::BVar(i) = self.st.get(e) {
            return self.lookup(env, i);
        }
        self.nv(VN::Thunk(e, env))
    }

    /// `f` applied to `args`, beta-reducing a binder head.
    fn apply(&mut self, f: V, args: &[V]) -> V {
        if args.is_empty() {
            return f;
        }
        match self.view(f) {
            VN::Bind(e, env) => match self.st.get(e) {
                E::Lam(_, _, _, b) => {
                    let env2 = self.cons(args[0], env);
                    let r = self.eval(b, env2);
                    self.apply(r, &args[1..])
                }
                _ => unreachable!("applied a ∀"),
            },
            VN::App(h, a, n) => {
                let mut sp = self.spine(a, n);
                sp.extend_from_slice(args);
                self.mk_app(h, &sp)
            }
            VN::Proj(s, i, x, a, n) => {
                let mut sp = self.spine(a, n);
                sp.extend_from_slice(args);
                let start = self.nbe.spine.len() as u32;
                self.nbe.spine.extend_from_slice(&sp);
                self.nv(VN::Proj(s, i, x, start, sp.len() as u32))
            }
            VN::Thunk(..) => unreachable!("a viewed value is no thunk"),
            VN::Ex(e) => {
                // A literal or sort applied: ill-typed, kept as a term.
                let qs: Vec<Expr> = args.iter().map(|&a| self.quote(a)).collect();
                let r = self.st.apps(e, &qs);
                self.ex(r)
            }
        }
    }

    /// The outermost structure of `v`, without reducing it (a closed term is taken apart; a beta
    /// redex or `let` in it is reduced, as taking it apart needs).
    fn view(&mut self, v: V) -> VN {
        if let VN::Thunk(e, env) = self.node(v) {
            let r = self.eval(e, env);
            let n = self.view(r);
            self.nbe.vals[v as usize] = n;
            self.nbe.orig[v as usize] = self.nbe.orig[r as usize];
            return n;
        }
        let VN::Ex(e) = self.node(v) else { return self.node(v) };
        match self.st.get(e) {
            E::App(..) => {
                let (f, args) = self.st.app_args(e);
                let h = match self.st.get(f) {
                    E::Const(c, us) => Head::Const(c, us),
                    E::FVar(x) => Head::FVar(x),
                    E::MVar(m) => Head::MVar(m),
                    _ => {
                        let fv = self.ex(f);
                        let avs: smallvec::SmallVec<[V; 8]> = args.iter().map(|&a| self.ex(a)).collect();
                        let r = self.apply(fv, &avs);
                        return self.view(r);
                    }
                };
                let avs: smallvec::SmallVec<[V; 8]> = args.iter().map(|&a| self.ex(a)).collect();
                let r = self.mk_app(h, &avs);
                let n = self.node(r);
                self.settle(v, n, e)
            }
            E::Const(c, us) => self.settle(v, VN::App(Head::Const(c, us), 0, 0), e),
            E::FVar(x) => self.settle(v, VN::App(Head::FVar(x), 0, 0), e),
            E::MVar(m) => self.settle(v, VN::App(Head::MVar(m), 0, 0), e),
            E::Lam(..) | E::Pi(..) => self.settle(v, VN::Bind(e, 0), e),
            E::Proj(s, i, x) => {
                let xv = self.ex(x);
                self.settle(v, VN::Proj(s, i, xv, 0, 0), e)
            }
            E::Let(_, _, val, b, _) => {
                let vv = self.ex(val);
                let env = self.cons(vv, 0);
                let r = self.eval(b, env);
                self.view(r)
            }
            _ => VN::Ex(e),
        }
    }

    /// Record that `v`, the term `e`, is `n` taken apart.
    fn settle(&mut self, v: V, n: VN, e: Expr) -> VN {
        self.nbe.vals[v as usize] = n;
        self.nbe.orig[v as usize] = e;
        n
    }

    fn head_expr(&mut self, h: Head) -> Expr {
        match h {
            Head::Const(c, us) => self.st.cnst_l(c, us),
            Head::FVar(x) => self.st.fvar(x),
            Head::MVar(m) => self.st.mvar(m),
        }
    }

    /// The term of `v`.
    pub fn quote(&mut self, v: V) -> Expr {
        let o = self.nbe.orig[v as usize];
        if o != NONE {
            return o;
        }
        match self.node(v) {
            VN::Ex(e) => e,
            VN::App(h, a, n) => {
                let f = self.head_expr(h);
                let sp = self.spine(a, n);
                let qs: smallvec::SmallVec<[Expr; 8]> = sp.iter().map(|&x| self.quote(x)).collect();
                self.st.apps(f, &qs)
            }
            VN::Bind(e, env) | VN::Thunk(e, env) => {
                let k = self.st.ex.lbr(e);
                if env == 0 || k == 0 {
                    return e;
                }
                // `#i` is the `i`-th cell; `instantiate_rev` wants the last first.
                let mut sub = Vec::with_capacity(k as usize);
                let mut c = env;
                for _ in 0..k {
                    let (x, next) = self.nbe.envs[c as usize];
                    sub.push(x);
                    c = next;
                }
                let qs: Vec<Expr> = sub.iter().rev().map(|&x| self.quote(x)).collect();
                self.st.instantiate_rev(e, &qs)
            }
            VN::Proj(s, i, x, a, n) => {
                let xq = self.quote(x);
                let p = self.st.mk(E::Proj(s, i, xq));
                let sp = self.spine(a, n);
                let qs: smallvec::SmallVec<[Expr; 8]> = sp.iter().map(|&y| self.quote(y)).collect();
                self.st.apps(p, &qs)
            }
        }
    }
    /// The reference's term for `v`: quoted, with assigned metavariables instantiated.
    fn quote_i(&mut self, v: V) -> Expr {
        let e = self.quote(v);
        self.instantiate_mvars(e)
    }

    fn is_reducing_head(&mut self, c: Name) -> bool {
        self.info.matchers.contains_key(&c)
            || self.find(c).is_some_and(|ci| match ci.kind {
                Kind::Rec { .. } | Kind::Quot(_) => true,
                Kind::Def { .. } => self.info.aux_recursors.contains(&c),
                _ => false,
            })
    }

    /// `whnfCore`, with projection structures reduced at most at instances transparency (the
    /// reference's `whnf_core_defeq`). `None` if it would leave the fragment the value core models.
    fn whnf_core_v(&mut self, v: V) -> V {
        let mut v = v;
        loop {
            match self.view(v) {
                VN::App(Head::MVar(m), a, n) => match self.assignment(m) {
                    Some(val) => {
                        let f = self.ex(val);
                        let sp = self.spine(a, n);
                        v = self.apply(f, &sp);
                    }
                    None => return v,
                },
                VN::App(Head::FVar(x), a, n) => match self.fvars[x as usize].val {
                    Some(val) if !self.fvars[x as usize].nondep => {
                        let f = self.ex(val);
                        let sp = self.spine(a, n);
                        v = self.apply(f, &sp);
                    }
                    _ => return v,
                },
                VN::App(Head::Const(c, _), _, n) => {
                    if n > 0 && self.is_reducing_head(c) {
                        // Recursors, matchers and quotients reduce in the reference.
                        let e = self.quote(v);
                        let old = self.transparency;
                        let r = self.whnf_core(e);
                        self.transparency = old;
                        if r == e {
                            return v;
                        }
                        v = self.ex(r);
                    } else {
                        return v;
                    }
                }
                VN::Proj(_, i, x, a, n) => {
                    let old = self.transparency;
                    self.transparency = old.min(T::Instances);
                    let xs = self.whnf_v(x);
                    self.transparency = old;
                    match self.project_v(xs, i) {
                        Some(f) => {
                            let sp = self.spine(a, n);
                            v = self.apply(f, &sp);
                        }
                        None => return v,
                    }
                }
                VN::Bind(..) | VN::Ex(_) | VN::Thunk(..) => return v,
            }
        }
    }

    /// Field `i` of a constructor application.
    fn project_v(&mut self, v: V, i: u32) -> Option<V> {
        match self.view(v) {
            VN::App(Head::Const(c, _), a, n) => {
                let Kind::Ctor { nparams, .. } = self.find(c)?.kind else { return None };
                let idx = nparams + i;
                (idx < n).then(|| self.nbe.spine[(a + idx) as usize])
            }
            VN::Ex(e) => {
                // A literal as a constructor application.
                let e2 = self.to_ctor_if_lit(e);
                if e2 == e {
                    return None;
                }
                let v2 = self.ex(e2);
                self.project_v(v2, i)
            }
            _ => None,
        }
    }

    /// `whnf`: `whnfCore` and delta steps (and the reference's reductions it does not model).
    fn whnf_v(&mut self, v: V) -> V {
        let mut v = v;
        loop {
            v = self.whnf_core_v(v);
            match self.view(v) {
                VN::App(Head::Const(c, _), _, _) if self.st.names.prefix(c) == self.k.nat => {
                    // Literal arithmetic happens in the reference.
                    let e = self.quote(v);
                    let r = self.whnf(e);
                    return self.ex(r);
                }
                _ => {}
            }
            match self.unfold_v(v) {
                Some(v2) => v = v2,
                None => return v,
            }
        }
    }

    /// One delta step, as the reference's `unfold_definition`.
    fn unfold_v(&mut self, v: V) -> Option<V> {
        let VN::App(Head::Const(c, us), a, n) = self.view(v) else { return None };
        if n == 0 {
            self.unfoldable_value(c)?;
            if self.smart_unfolding(c).is_some() {
                return None;
            }
            let val = self.instantiate_value(c, us)?;
            return Some(self.ex(val));
        }
        if self.unfoldable_value(c).is_none() {
            if matches!(self.transparency, T::Instances | T::Implicit) {
                return self.unfold_proj_inst_v(c, us, a, n);
            }
            return None;
        }
        if self.info.matchers.contains_key(&c) {
            return None;
        }
        if self.smart_unfolding(c).is_some() || (self.transparency == T::Reducible && self.is_proj_inst(c)) {
            self.nbe.stats.delegated += 1;
            let e = self.quote(v);
            let r = self.unfold_definition(e)?;
            return Some(self.ex(r));
        }
        let val = self.instantiate_value(c, us)?;
        let f = self.ex(val);
        let sp = self.spine(a, n);
        Some(self.apply(f, &sp))
    }

    /// A class projection applied to an instance that reduces to a constructor.
    fn unfold_proj_inst_v(&mut self, c: Name, us: Levels, a: u32, n: u32) -> Option<V> {
        if !self.is_proj_inst(c) || self.info.red(c) == crate::info::Red::Irreducible {
            return None;
        }
        let val = self.instantiate_value(c, us)?;
        let f = self.ex(val);
        let sp = self.spine(a, n);
        let r = self.apply(f, &sp);
        let VN::Proj(_, i, s, ra, rn) = self.view(r) else { return None };
        let old = self.transparency;
        self.transparency = T::Instances;
        let s2 = self.whnf_v(s);
        self.transparency = old;
        let p = self.project_v(s2, i)?;
        let rsp = self.spine(ra, rn);
        Some(self.apply(p, &rsp))
    }

    /// Whether the reference's term for `v` (with assigned metavariables instantiated) has
    /// metavariables.
    fn has_mvar_v(&mut self, v: V) -> bool {
        let o = self.nbe.orig[v as usize];
        if o != NONE {
            return self.term_has_mvar(o);
        }
        match self.node(v) {
            VN::Ex(e) => self.term_has_mvar(e),
            VN::App(h, a, n) => {
                if let Head::MVar(m) = h {
                    match self.assignment(m) {
                        None => return true,
                        Some(val) => {
                            if self.term_has_mvar(val) {
                                return true;
                            }
                        }
                    }
                }
                (a..a + n).any(|i| {
                    let x = self.nbe.spine[i as usize];
                    self.has_mvar_v(x)
                })
            }
            VN::Bind(e, env) | VN::Thunk(e, env) => {
                if self.term_has_mvar(e) {
                    return true;
                }
                let k = self.st.ex.lbr(e);
                let mut c = env;
                for _ in 0..k {
                    let (x, next) = self.nbe.envs[c as usize];
                    if self.has_mvar_v(x) {
                        return true;
                    }
                    c = next;
                }
                false
            }
            VN::Proj(_, _, x, a, n) => {
                self.has_mvar_v(x)
                    || (a..a + n).any(|i| {
                        let y = self.nbe.spine[i as usize];
                        self.has_mvar_v(y)
                    })
            }
        }
    }
    fn term_has_mvar(&mut self, e: Expr) -> bool {
        self.st.has_mvar(e) && {
            let e2 = self.instantiate_mvars(e);
            self.st.has_mvar(e2)
        }
    }

    fn is_proof_v(&mut self, v: V) -> bool {
        match self.view(v) {
            VN::App(h, _, n) => {
                let f = self.head_expr(h);
                match self.is_proof_quick_app(f, n) {
                    super::infer::LB3::True => true,
                    super::infer::LB3::False => false,
                    super::infer::LB3::Undef => {
                        let e = self.quote(v);
                        self.is_proof(e)
                    }
                }
            }
            VN::Ex(e) => self.is_proof(e),
            _ => {
                let e = self.quote(v);
                self.is_proof(e)
            }
        }
    }

    /// Hand a problem to the reference's `defeq`.
    fn delegate(&mut self, t: V, s: V) -> U {
        self.nbe.stats.delegated += 1;
        let tq = self.quote_i(t);
        let sq = self.quote_i(s);
        Ok(Some(self.defeq(tq, sq)?))
    }

    /// The reference's `isDefEq` on values: `checkpointDefEq` around `defeq`, the problem handed
    /// back whole when the value core does not decide it.
    pub fn nbe_is_def_eq(&mut self, t: Expr, s: Expr) -> R<bool> {
        self.checkpoint_defeq(true, |m| {
            let saved = m.save();
            let mark = m.nbe.mark();
            let tv = m.ex(t);
            let sv = m.ex(s);
            let r = m.ueq(tv, sv);
            m.nbe.release(mark);
            match r? {
                Some(b) => {
                    m.nbe.stats.decided += 1;
                    Ok(b)
                }
                None => {
                    m.nbe.stats.unknown += 1;
                    m.restore(saved);
                    m.defeq(t, s)
                }
            }
        })
    }

    fn ueq(&mut self, t: V, s: V) -> U {
        if let (VN::Ex(a), VN::Ex(b)) = (self.node(t), self.node(s))
            && a == b
        {
            return Ok(Some(true));
        }
        if !self.tick() {
            return Err(super::Ex::Error("isDefEq: out of fuel".into()));
        }
        match self.quick_v(t, s)? {
            Q::Done(r) => return Ok(r),
            Q::Undef => {}
        }
        if self.is_proof_v(t) {
            self.nbe.stats.delegated += 1;
            let tq = self.quote_i(t);
            let sq = self.quote_i(s);
            let tt = self.infer(tq)?;
            let st = self.infer(sq)?;
            return Ok(Some(self.defeq(tt, st)?));
        }
        let t2 = self.whnf_core_v(t);
        let s2 = self.whnf_core_v(s);
        if t2 != t || s2 != s {
            return self.ueq(t2, s2);
        }
        // The reference's permanent cache, for problems that are terms without metavariables.
        if let (VN::Ex(a), VN::Ex(b)) = (self.node(t), self.node(s))
            && !self.st.ex.has_any_mvar(a)
            && !self.st.ex.has_any_mvar(b)
        {
            let key = (a, b, self.transparency);
            if let Some(&r) = self.caches.defeq.get(&key) {
                return Ok(Some(r));
            }
            let np = self.postponed.len();
            let r = self.expensive_v(t, s)?;
            if let Some(r) = r
                && np == self.postponed.len()
            {
                self.caches.defeq.insert(key, r);
            }
            return Ok(r);
        }
        self.expensive_v(t, s)
    }

    fn quick_v(&mut self, t: V, s: V) -> R<Q> {
        let tn = self.view(t);
        let sn = self.view(s);
        match (tn, sn) {
            (VN::Ex(a), VN::Ex(b)) => match (self.st.get(a), self.st.get(b)) {
                (E::Sort(u), E::Sort(v)) => return Ok(Q::Done(Some(self.is_level_defeq(u, v)))),
                (E::Nat(_) | E::BigNat(_) | E::Str(_), E::Nat(_) | E::BigNat(_) | E::Str(_)) => return Ok(Q::Done(Some(a == b))),
                _ => return Ok(Q::Done(self.delegate(t, s)?)),
            },
            (VN::Bind(a, ea), VN::Bind(b, eb)) => {
                let same_kind = matches!((self.st.get(a), self.st.get(b)), (E::Lam(..), E::Lam(..)) | (E::Pi(..), E::Pi(..)));
                if same_kind {
                    if a == b && ea == eb {
                        return Ok(Q::Done(Some(true)));
                    }
                    return Ok(Q::Done(self.binding_v(t, s)?));
                }
            }
            (VN::App(Head::FVar(x), _, 0), VN::App(Head::FVar(y), _, 0)) => {
                if x == y {
                    return Ok(Q::Done(Some(true)));
                }
                if self.fvars[x as usize].val.is_some() || self.fvars[y as usize].val.is_some() {
                    return Ok(Q::Undef);
                }
                return Ok(Q::Done(self.delegate(t, s)?));
            }
            _ => {}
        }
        // Eta, metavariable heads and literals or sorts against other values: the reference.
        let lam_t = matches!(tn, VN::Bind(e, _) if matches!(self.st.get(e), E::Lam(..)));
        let lam_s = matches!(sn, VN::Bind(e, _) if matches!(self.st.get(e), E::Lam(..)));
        let mv = |n: VN| matches!(n, VN::App(Head::MVar(_), _, _));
        let atom = |n: VN| matches!(n, VN::Ex(_));
        if lam_t != lam_s || mv(tn) || mv(sn) || atom(tn) || atom(sn) {
            return Ok(Q::Done(self.delegate(t, s)?));
        }
        Ok(Q::Undef)
    }

    /// `fun`/`∀` against the same binder, as the reference's `defeq_binding`.
    fn binding_v(&mut self, t: V, s: V) -> U {
        let saved = self.lctx;
        let r = (|| {
            let (mut t, mut s) = (t, s);
            let mut ds: Vec<(Expr, V)> = Vec::new();
            loop {
                let (VN::Bind(a, ea), VN::Bind(b, eb)) = (self.view(t), self.view(s)) else { break };
                let (n, bi, d1, b1, d2, b2) = match (self.st.get(a), self.st.get(b)) {
                    (E::Lam(n, bi, d1, b1), E::Lam(_, _, d2, b2)) | (E::Pi(n, bi, d1, b1), E::Pi(_, _, d2, b2)) => (n, bi, d1, b1, d2, b2),
                    _ => break,
                };
                let d1v = self.eval(d1, ea);
                let d1q = self.quote(d1v);
                let d2v = self.eval(d2, eb);
                let x = self.push_local_raw(n, d1q, None, bi);
                let xv = self.ex(x);
                let ea2 = self.cons(xv, ea);
                let eb2 = self.cons(xv, eb);
                ds.push((d1q, d2v));
                t = self.eval_body(b1, ea2);
                s = self.eval_body(b2, eb2);
            }
            for (d1q, d2v) in ds {
                let d1v = self.ex(d1q);
                match self.ueq(d1v, d2v)? {
                    Some(true) => {}
                    r => return Ok(r),
                }
            }
            self.ueq(t, s)
        })();
        self.lctx = saved;
        r
    }
    fn eval_body(&mut self, b: Expr, env: Env) -> V {
        if self.st.ex.lbr(b) == 0 { self.ex(b) } else { self.eval(b, env) }
    }

    fn delta_candidate_v(&mut self, v: V) -> Option<(Name, crate::env::Hints)> {
        let VN::App(Head::Const(c, _), _, _) = self.view(v) else { return None };
        self.unfoldable_value(c)?;
        match self.find(c)?.kind {
            Kind::Def { hints, .. } => Some((c, hints)),
            Kind::Thm { .. } => Some((c, crate::env::Hints::Opaque)),
            _ => None,
        }
    }

    fn expensive_v(&mut self, t: V, s: V) -> U {
        let tn = self.view(t);
        let sn = self.view(s);
        // Eta, projections and literal arithmetic: the reference's `expensive` from here.
        // The heads `defeq_nat` and `defeq_offset` act on.
        let nat_like = |m: &mut Meta, n: VN| match n {
            VN::App(Head::Const(c, _), _, _) => m.st.names.prefix(c) == m.k.nat || c == m.k.hadd || c == m.k.of_nat,
            _ => false,
        };
        if matches!(tn, VN::Proj(..)) || matches!(sn, VN::Proj(..)) || nat_like(self, tn) || nat_like(self, sn) {
            self.nbe.stats.delegated += 1;
            let tq = self.quote_i(t);
            let sq = self.quote_i(s);
            return Ok(Some(self.expensive(tq, sq)?));
        }
        match self.delta_v(t, s)? {
            Q::Done(r) => return Ok(r),
            Q::Undef => {}
        }
        // Structure eta, then the comparison of applications and its fallbacks.
        let is_ctor = |m: &mut Meta, n: VN| matches!(n, VN::App(Head::Const(c, _), _, _) if matches!(m.find(c).map(|x| &x.kind), Some(Kind::Ctor { .. })));
        if is_ctor(self, tn) != is_ctor(self, sn) {
            self.nbe.stats.delegated += 1;
            let tq = self.quote_i(t);
            let sq = self.quote_i(s);
            return Ok(Some(self.after_delta(tq, sq)?));
        }
        match (tn, sn) {
            (VN::App(Head::Const(c, us), _, 0), VN::App(Head::Const(d, vs), _, 0)) => {
                if c != d {
                    return Ok(Some(false));
                }
                let us = self.st.lv.list_get(us).to_vec();
                let vs = self.st.lv.list_get(vs).to_vec();
                Ok(Some(self.is_levels_defeq(&us, &vs)))
            }
            (VN::App(h1, a1, n1), VN::App(h2, a2, n2)) if n1 > 0 && n2 > 0 => {
                match self.app_v(h1, a1, n1, h2, a2, n2)? {
                    Some(true) => return Ok(Some(true)),
                    None => return Ok(None),
                    Some(false) => {}
                }
                self.nbe.stats.delegated += 1;
                let tq = self.quote_i(t);
                let sq = self.quote_i(s);
                Ok(Some(self.app_fallback(tq, sq)?))
            }
            _ => {
                self.nbe.stats.delegated += 1;
                let tq = self.quote_i(t);
                let sq = self.quote_i(s);
                Ok(Some(self.after_delta(tq, sq)?))
            }
        }
    }

    /// `checkpointDefEq` on a value problem.
    fn checkpoint_v(&mut self, f: impl FnOnce(&mut Self) -> U) -> U {
        let mut out = None;
        let r = self.checkpoint_defeq(true, |m| match f(m)? {
            Some(b) => Ok(b),
            None => {
                out = Some(());
                Ok(false)
            }
        })?;
        Ok(if out.is_some() { None } else { Some(r) })
    }

    /// The reference's `defeq_app`.
    fn app_v(&mut self, h1: Head, a1: u32, n1: u32, h2: Head, a2: u32, n2: u32) -> U {
        let x1 = self.spine(a1, n1);
        let x2 = self.spine(a2, n2);
        if let (Head::Const(c, us), Head::Const(d, vs)) = (h1, h2)
            && c == d
        {
            let us = self.st.lv.list_get(us).to_vec();
            let vs = self.st.lv.list_get(vs).to_vec();
            let f = self.head_expr(h1);
            return self.checkpoint_v(|m| {
                Ok(match m.args_v(f, &x1, &x2)? {
                    Some(true) => Some(m.is_levels_defeq(&us, &vs)),
                    r => r,
                })
            });
        }
        let f1 = self.mk_app(h1, &[]);
        let f2 = self.mk_app(h2, &[]);
        let f = self.head_expr(h1);
        self.checkpoint_v(|m| {
            Ok(match m.ueq(f1, f2)? {
                Some(true) => m.args_v(f, &x1, &x2)?,
                r => r,
            })
        })
    }

    /// The reference's `defeq_args`: explicit arguments first, implicit ones after at `.implicit`
    /// transparency (instance arguments synthesized first if pending), higher-order output
    /// parameters last.
    fn args_v(&mut self, f: Expr, a1: &[V], a2: &[V]) -> U {
        if a1.len() != a2.len() {
            return Ok(Some(false));
        }
        let fi = self.fun_info(f, a1.len());
        let mut post_impl: smallvec::SmallVec<[usize; 8]> = smallvec::SmallVec::new();
        let mut post_ho: smallvec::SmallVec<[usize; 4]> = smallvec::SmallVec::new();
        for (i, info) in fi.iter().enumerate() {
            let (x, y) = (a1[i], a2[i]);
            if info.dep_ho_out || info.ho_out {
                post_ho.push(i);
            } else if info.bi.is_explicit() {
                if info.is_prop && !self.abstracted_mvar_v(x) && !self.abstracted_mvar_v(y) {
                    continue;
                }
                match self.ueq(x, y)? {
                    Some(true) => {}
                    r => return Ok(r),
                }
            } else if self.eta_mvar_v(x) || self.eta_mvar_v(y) {
                let r = if self.opts.respect_transparency { self.with_at_least(T::Implicit, |m| m.ueq(x, y))? } else { self.ueq(x, y)? };
                match r {
                    Some(true) => {}
                    r => return Ok(r),
                }
            } else {
                if info.is_prop && !self.abstracted_mvar_v(x) && !self.abstracted_mvar_v(y) {
                    continue;
                }
                post_impl.push(i);
            }
        }
        for i in fi.len()..a1.len() {
            match self.ueq(a1[i], a2[i])? {
                Some(true) => {}
                r => return Ok(r),
            }
        }
        for i in post_impl {
            let (x, y) = (a1[i], a2[i]);
            if fi[i].bi == crate::expr::BI::Inst {
                let xq = self.quote(x);
                self.try_synth_pending(xq)?;
                let yq = self.quote(y);
                self.try_synth_pending(yq)?;
            }
            let t = if self.opts.respect_transparency { T::Implicit } else { T::Default };
            match self.with_at_least(t, |m| m.ueq(x, y))? {
                Some(true) => {}
                r => return Ok(r),
            }
        }
        for i in post_ho {
            let (x, y) = (a1[i], a2[i]);
            let r = if self.opts.respect_transparency {
                self.with_at_least(T::Implicit, |m| m.ueq(x, y))?
            } else if fi[i].is_inst {
                self.with_at_least(T::Default, |m| m.ueq(x, y))?
            } else {
                self.ueq(x, y)?
            };
            match r {
                Some(true) => {}
                r => return Ok(r),
            }
        }
        Ok(Some(true))
    }

    fn abstracted_mvar_v(&mut self, v: V) -> bool {
        self.view(v);
        match self.node(v) {
            VN::Ex(e) => self.is_abstracted_unassigned_mvar(e),
            VN::App(Head::MVar(_), _, _) | VN::Bind(..) => {
                let e = self.quote(v);
                self.is_abstracted_unassigned_mvar(e)
            }
            _ => false,
        }
    }
    fn eta_mvar_v(&mut self, v: V) -> bool {
        self.view(v);
        match self.node(v) {
            VN::Ex(e) => self.is_eta_unassigned_mvar(e),
            VN::App(Head::MVar(_), _, _) | VN::Bind(..) => {
                let e = self.quote(v);
                self.is_eta_unassigned_mvar(e)
            }
            _ => false,
        }
    }

    /// The reference's `defeq_delta`, with unfolding on values. Packed instances (class
    /// projections against other constants) are the reference's.
    fn delta_v(&mut self, t: V, s: V) -> R<Q> {
        let ti = self.delta_candidate_v(t);
        let si = self.delta_candidate_v(s);
        let undef = Ok(Q::Undef);
        match (ti, si) {
            (None, None) => undef,
            (Some(_), None) => match self.unfold_v(t) {
                Some(t2) => Ok(Q::Done(self.ueq(t2, s)?)),
                None => undef,
            },
            (None, Some(_)) => match self.unfold_v(s) {
                Some(s2) => Ok(Q::Done(self.ueq(t, s2)?)),
                None => undef,
            },
            (Some((tc, th)), Some((sc, sh))) => {
                if tc == sc {
                    return self.unfold_both_v(t, s);
                }
                let class_proj = |m: &Meta, c: Name| m.info.projections.get(&c).is_some_and(|p| p.from_class);
                if class_proj(self, tc) || class_proj(self, sc) {
                    self.nbe.stats.delegated += 1;
                    let tq = self.quote_i(t);
                    let sq = self.quote_i(s);
                    return Ok(match self.defeq_delta(tq, sq)? {
                        LB::True => Q::Done(Some(true)),
                        LB::False => Q::Done(Some(false)),
                        LB::Undef => Q::Done(Some(self.after_delta(tq, sq)?)),
                    });
                }
                let tp = self.info.projections.contains_key(&tc);
                let sp = self.info.projections.contains_key(&sc);
                match (tp, sp) {
                    (true, false) => match self.unfold_v(s) {
                        Some(s2) => Ok(Q::Done(self.ueq(t, s2)?)),
                        None => self.unfold_defeq_v(th, sh, t, s),
                    },
                    (false, true) => match self.unfold_v(t) {
                        Some(t2) => Ok(Q::Done(self.ueq(t2, s)?)),
                        None => self.unfold_defeq_v(th, sh, t, s),
                    },
                    _ => self.unfold_reducible_v(tc, th, sc, sh, t, s),
                }
            }
        }
    }

    fn unfold_both_v(&mut self, t: V, s: V) -> R<Q> {
        match (self.view(t), self.view(s)) {
            (VN::App(Head::Const(_, us), _, 0), VN::App(Head::Const(_, vs), _, 0)) => {
                let us = self.st.lv.list_get(us).to_vec();
                let vs = self.st.lv.list_get(vs).to_vec();
                let save = self.save();
                if self.is_levels_defeq(&us, &vs) {
                    return Ok(Q::Done(Some(true)));
                }
                self.restore(save);
                let (Some(t2), Some(s2)) = (self.unfold_v(t), self.unfold_v(s)) else { return Ok(Q::Undef) };
                Ok(Q::Done(self.ueq(t2, s2)?))
            }
            (VN::App(h1, a1, n1), VN::App(h2, a2, n2)) => {
                match self.heuristic_v(h1, a1, n1, h2, a2, n2, t, s)? {
                    Some(true) => return Ok(Q::Done(Some(true))),
                    None => return Ok(Q::Done(None)),
                    Some(false) => {}
                }
                match self.unfold_v(t) {
                    None => match self.unfold_v(s) {
                        None => Ok(Q::Undef),
                        Some(s2) => Ok(Q::Done(self.ueq(t, s2)?)),
                    },
                    Some(t2) => match self.unfold_v(s) {
                        None => Ok(Q::Done(self.ueq(t2, s)?)),
                        Some(s2) => Ok(Q::Done(self.ueq(t2, s2)?)),
                    },
                }
            }
            _ => Ok(Q::Done(Some(false))),
        }
    }

    /// The reference's `try_heuristic`: arguments first for non-trivial definitions.
    #[allow(clippy::too_many_arguments)]
    fn heuristic_v(&mut self, h1: Head, a1: u32, n1: u32, h2: Head, a2: u32, n2: u32, t: V, s: V) -> U {
        let (Head::Const(c, us), Head::Const(_, vs)) = (h1, h2) else { return Ok(Some(false)) };
        if !matches!(self.find(c).map(|x| &x.kind), Some(Kind::Def { .. })) {
            return Ok(Some(false));
        }
        if !self.is_non_trivial_regular(c) && !self.info.matchers.contains_key(&c) && !self.has_mvar_v(t) && !self.has_mvar_v(s) {
            return Ok(Some(false));
        }
        let x1 = self.spine(a1, n1);
        let x2 = self.spine(a2, n2);
        let us = self.st.lv.list_get(us).to_vec();
        let vs = self.st.lv.list_get(vs).to_vec();
        let f = self.head_expr(h1);
        self.checkpoint_v(|m| {
            Ok(match m.args_v(f, &x1, &x2)? {
                Some(true) => Some(m.is_levels_defeq(&us, &vs)),
                r => r,
            })
        })
    }

    fn unfold_comparing_heads_v(&mut self, t: V, s: V) -> R<Q> {
        match self.unfold_v(t) {
            None => match self.unfold_v(s) {
                None => Ok(Q::Undef),
                Some(s2) => Ok(Q::Done(self.ueq(t, s2)?)),
            },
            Some(t2) => {
                if self.same_head_v(t2, s) {
                    return Ok(Q::Done(self.ueq(t2, s)?));
                }
                match self.unfold_v(s) {
                    None => Ok(Q::Done(self.ueq(t2, s)?)),
                    Some(s2) => {
                        if self.same_head_v(t, s2) {
                            Ok(Q::Done(self.ueq(t, s2)?))
                        } else {
                            Ok(Q::Done(self.ueq(t2, s2)?))
                        }
                    }
                }
            }
        }
    }
    fn same_head_v(&mut self, t: V, s: V) -> bool {
        match (self.view(t), self.view(s)) {
            (VN::App(Head::Const(a, _), _, _), VN::App(Head::Const(b, _), _, _)) => a == b,
            _ => false,
        }
    }

    fn unfold_defeq_v(&mut self, th: crate::env::Hints, sh: crate::env::Hints, t: V, s: V) -> R<Q> {
        if !self.has_mvar_v(t) && !self.has_mvar_v(s) {
            if Self::hints_lt(th, sh) {
                return match self.unfold_v(t) {
                    Some(t2) => Ok(Q::Done(self.ueq(t2, s)?)),
                    None => self.unfold_comparing_heads_v(t, s),
                };
            }
            if Self::hints_lt(sh, th) {
                return match self.unfold_v(s) {
                    Some(s2) => Ok(Q::Done(self.ueq(t, s2)?)),
                    None => self.unfold_comparing_heads_v(t, s),
                };
            }
        }
        self.unfold_comparing_heads_v(t, s)
    }

    #[allow(clippy::too_many_arguments)]
    fn unfold_reducible_v(&mut self, tc: Name, th: crate::env::Hints, sc: Name, sh: crate::env::Hints, t: V, s: V) -> R<Q> {
        if self.transparency == T::Reducible {
            return self.unfold_defeq_v(th, sh, t, s);
        }
        let tr = self.info.red(tc) == crate::info::Red::Reducible;
        let sr = self.info.red(sc) == crate::info::Red::Reducible;
        if tr && !sr {
            return match self.unfold_v(t) {
                Some(t2) => Ok(Q::Done(self.ueq(t2, s)?)),
                None => self.unfold_defeq_v(th, sh, t, s),
            };
        }
        if !tr && sr {
            return match self.unfold_v(s) {
                Some(s2) => Ok(Q::Done(self.ueq(t, s2)?)),
                None => self.unfold_defeq_v(th, sh, t, s),
            };
        }
        self.unfold_defeq_v(th, sh, t, s)
    }
}

enum Q {
    Done(Option<bool>),
    Undef,
}
