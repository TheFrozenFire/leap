//! The value core: Lean's `MetaM` queries (`whnf`, `inferType`, `isDefEq` with metavariable
//! assignment) on values instead of terms, in the style of smalltt.
//!
//! A value is either a term without loose bound variables, taken as it is, or an arena node: a
//! head (constant, free variable, metavariable) applied to a spine of values, a binder closing
//! over an environment of values, a projection that does not reduce, or a term suspended in an
//! environment. Evaluation substitutes nothing: bound variables are looked up in environments,
//! and a constant application keeps its head and arguments and unfolds only when asked (a glued
//! value). Metavariable solutions are looked up when a value is looked at. Terms are made only
//! where they are stored or returned: quotation turns a suspended term back into the term it
//! stands for, so a value taken from one of the elaborator's terms quotes back for free.
//!
//! The decisions follow the reference core's (Lean's) step by step, so the value core elaborates
//! the same terms. `Nbe` wraps the reference core `Meta`, whose metavariable context, local
//! contexts, saved states and caches keyed by terms it shares; it plugs into the elaborator as its
//! own `Core`, with its own queries and instance synthesis.
pub mod assign;
pub mod core;
pub mod defeq;
pub mod hybrid;
pub mod infer;
pub mod synth;
pub mod whnf;

use super::{Meta, R, Transparency};
use crate::expr::{E, Expr, F_FVAR, F_MVAR};
use crate::level::Levels;
use crate::name::Name;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

/// A value: a closed term (tagged) or an arena node.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub struct V(pub(crate) u32);

const TAG: u32 = 1 << 31;

impl V {
    #[inline]
    pub fn ex(e: Expr) -> V {
        V(e.0 | TAG)
    }
    /// The term this value is, if it is one.
    #[inline]
    pub fn term(self) -> Option<Expr> {
        (self.0 & TAG != 0).then_some(Expr(self.0 & !TAG))
    }
    #[inline]
    fn idx(self) -> usize {
        self.0 as usize
    }
}

/// An environment: a cell of the arena's list of values, 0 for the empty one; `#0` is the first.
pub type Env = u32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Head {
    Const(Name, Levels),
    FVar(u32),
    MVar(u32),
    /// An alternative of a matcher being reduced: Lean's local for it, made only when its term or
    /// type is needed (an index into the arena's alternatives).
    Alt(u32),
    /// A literal or sort applied to arguments (ill-typed, kept as it is).
    Atom(Expr),
}

#[derive(Clone, Copy, Debug)]
enum N {
    /// A head applied to the spine `start..start + n`.
    App(Head, u32, u32),
    /// A `fun` or `∀` term whose loose bound variables the environment gives.
    Bind(Expr, Env),
    /// `x.i` applied to a spine.
    Proj(Name, u32, V, u32, u32),
    /// A term in an environment, evaluated when looked at; quoted with Lean's `instantiateBetaRevRange`
    /// when `beta`, with `instantiateRev` otherwise.
    Thunk(Expr, Env, bool),
    /// A thunk that was looked at, and its value.
    Forced(Expr, Env, bool, V),
}

pub type Sp = SmallVec<[V; 8]>;

const NOT_QUOTED: Expr = Expr(u32::MAX);
const TERM_HEAD_BITS: u32 = 14;

pub(crate) const VF_MVAR: u8 = 1;
pub(crate) const VF_FVAR: u8 = 2;
/// A matcher alternative being reduced may occur: the value is no term until the reduction ends.
pub(crate) const VF_ALT: u8 = 4;

/// The outermost structure of a value.
#[derive(Clone, Debug)]
pub enum W {
    App(Head, Sp),
    Bind(Expr, Env),
    Proj(Name, u32, V, Sp),
    /// A sort or a literal.
    Atom(Expr),
}

/// The outermost structure of a value without its spine: the head and the number of arguments.
#[derive(Clone, Copy, Debug)]
pub enum H {
    App(Head, u32),
    Bind(Expr, Env),
    Proj(Name, u32, V, u32),
    Atom(Expr),
}

#[derive(Default)]
pub struct Arena {
    nodes: Vec<N>,
    /// The term of each node, once quoted.
    quoted: Vec<Expr>,
    /// Whether metavariables (`VF_MVAR`) or free variables (`VF_FVAR`) may occur in each node's term.
    flags: Vec<u8>,
    /// The same for each environment cell and the rest of its environment.
    env_flags: Vec<u8>,
    /// Results of `v_flags` by node and question, valid in their assignment epoch.
    flag_memo: FxHashMap<(u32, bool), (bool, u64)>,
    spine: Vec<V>,
    envs: Vec<(V, Env)>,
    /// Nesting of the queries in progress; the arena is emptied when the outermost one ends.
    depth: u32,
    /// Whether the outermost query put anything in the arena.
    used: bool,
    /// Alternatives of matchers being reduced: their matcher, and their index in it.
    alts: Vec<(u32, u32)>,
    /// Matchers being reduced: their value applied to their parameters, motive and discriminants, and
    /// the locals of their alternatives once made.
    alt_sets: Vec<(V, u32, Option<Vec<u32>>)>,
    /// Recursor rules' right-hand sides with universe levels instantiated.
    rhs: FxHashMap<(Expr, Levels), Expr>,
    /// Results of `v_whnf` and `v_infer` of values other than terms without metavariables, with the
    /// assignment epoch they hold in (0 for values without metavariables).
    whnf: FxHashMap<(u32, Transparency), (V, u64)>,
    infer: FxHashMap<u32, (V, u64)>,
    /// Results of `v_same` on pairs of values (smaller first), for the arena's lifetime.
    same: FxHashMap<(u32, u32), bool>,
    /// Whether a term is a marked matcher application of a smart unfolding, and whether it holds one,
    /// by term and recursive function.
    sunfold_marked: FxHashMap<(Expr, Name), bool>,
    sunfold_contains: FxHashMap<(Expr, Name), bool>,
    /// The heads of terms (`hview`), direct-mapped, for the declaration: a term's head does not
    /// depend on the query.
    term_heads: Vec<(Expr, u32, H)>,
    /// The declaration's generation, which stamps `term_heads`.
    decl: u32,
    /// Whether `whnfCore` may reduce applications of a constant, stamped with the declaration.
    core_heads: Vec<(u32, u32, bool)>,
    /// Matcher values with nested `dite` unfolded, for the declaration.
    dite: FxHashMap<Expr, Expr>,
}

/// The value core: the reference core's state and the arena of values.
pub struct Nbe {
    pub m: Meta,
    a: Arena,
}

impl std::ops::Deref for Nbe {
    type Target = Meta;
    fn deref(&self) -> &Meta {
        &self.m
    }
}
impl std::ops::DerefMut for Nbe {
    fn deref_mut(&mut self) -> &mut Meta {
        &mut self.m
    }
}
impl AsMut<Meta> for Nbe {
    fn as_mut(&mut self) -> &mut Meta {
        &mut self.m
    }
}

/// Empty a memo table: clearing costs its capacity, so one that a large query grew is dropped.
fn empty<K, X>(m: &mut FxHashMap<K, X>) {
    if m.capacity() > 1024 {
        *m = FxHashMap::default();
    } else {
        m.clear();
    }
}

impl Arena {
    fn clear(&mut self) {
        if !self.used {
            return;
        }
        self.used = false;
        self.nodes.clear();
        self.alts.clear();
        self.alt_sets.clear();
        self.quoted.clear();
        self.flags.clear();
        empty(&mut self.flag_memo);
        empty(&mut self.whnf);
        empty(&mut self.infer);
        empty(&mut self.same);
        self.spine.clear();
        self.envs.truncate(1);
        self.env_flags.truncate(1);
    }
    /// Forget the previous declaration's caches.
    pub fn reset(&mut self) {
        self.clear();
        self.decl += 1;
        self.rhs.clear();
        self.sunfold_marked.clear();
        self.sunfold_contains.clear();
        empty(&mut self.dite);
    }
}

impl Nbe {
    pub fn new(m: Meta) -> Nbe {
        Nbe { m, a: Arena::default() }
    }
    pub fn reset(&mut self) {
        self.a.reset();
        self.m.reset();
    }

    // The reference's helpers that run a continuation, for continuations on the value core.

    pub(crate) fn with_transparency<X>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> X) -> X {
        let old = self.transparency;
        self.transparency = t;
        let r = f(self);
        self.transparency = old;
        r
    }
    pub(crate) fn with_at_least<X>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> X) -> X {
        let t = self.transparency.max(t);
        self.with_transparency(t, f)
    }
    pub(crate) fn new_depth<X>(&mut self, f: impl FnOnce(&mut Self) -> X) -> X {
        self.depth += 1;
        let r = f(self);
        self.depth -= 1;
        r
    }
    /// Lean's `checkpointDefEq`.
    pub(crate) fn checkpoint_defeq(&mut self, may_postpone: bool, f: impl FnOnce(&mut Self) -> R<bool>) -> R<bool> {
        let saved = self.save();
        self.dq.transient.clear();
        let postponed = self.take_postponed();
        let r = f(self);
        match r {
            Ok(true) => {
                if self.process_postponed_cfg(may_postpone) {
                    let mut newp = std::mem::take(&mut self.postponed);
                    let mut all = postponed;
                    all.append(&mut newp);
                    self.postponed = all;
                    Ok(true)
                } else {
                    self.restore(saved);
                    Ok(false)
                }
            }
            Ok(false) => {
                self.restore(saved);
                Ok(false)
            }
            Err(e) => {
                self.restore(saved);
                Err(e)
            }
        }
    }

    /// Run a query of the value core: its values live until the outermost query ends.
    pub(crate) fn v_scope<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        if self.a.envs.is_empty() {
            self.a.envs.push((V(0), 0));
            self.a.env_flags.push(0);
        }
        self.a.depth += 1;
        let r = f(self);
        self.a.depth -= 1;
        if self.a.depth == 0 {
            self.a.clear();
        }
        r
    }

    fn node(&mut self, n: N) -> V {
        let f = match n {
            N::App(h, a, k) => {
                let hf = match h {
                    Head::MVar(_) => VF_MVAR,
                    Head::FVar(_) => VF_FVAR,
                    Head::Alt(_) => VF_FVAR | VF_ALT,
                    Head::Atom(e) => self.term_vflags(e),
                    Head::Const(..) => 0,
                };
                (a..a + k).fold(hf, |f, i| f | self.vflags(self.a.spine[i as usize]))
            }
            N::Proj(_, _, x, a, k) => (a..a + k).fold(self.vflags(x), |f, i| f | self.vflags(self.a.spine[i as usize])),
            N::Bind(e, env) | N::Thunk(e, env, _) | N::Forced(e, env, _, _) => self.term_vflags(e) | self.a.env_flags[env as usize],
        };
        let v = V(self.a.nodes.len() as u32);
        self.a.used = true;
        self.a.nodes.push(n);
        self.a.quoted.push(NOT_QUOTED);
        self.a.flags.push(f);
        v
    }
    fn term_vflags(&self, e: Expr) -> u8 {
        let f = self.st.ex.flags(e);
        (f & F_MVAR != 0) as u8 * VF_MVAR | (f & F_FVAR != 0) as u8 * VF_FVAR
    }
    /// Whether metavariables or free variables may occur in `v` (before instantiating solved ones).
    pub(crate) fn vflags(&self, v: V) -> u8 {
        match v.term() {
            Some(e) => self.term_vflags(e),
            None => self.a.flags[v.idx()],
        }
    }
    pub(crate) fn mk_app(&mut self, h: Head, args: &[V]) -> V {
        if args.is_empty() {
            match h {
                Head::Const(c, us) => return V::ex(self.st.cnst_l(c, us)),
                Head::FVar(x) => return V::ex(self.st.fvar(x)),
                Head::MVar(m) => return V::ex(self.st.mvar(m)),
                Head::Atom(e) => return V::ex(e),
                Head::Alt(_) => {}
            }
        }
        let start = self.a.spine.len() as u32;
        self.a.spine.extend_from_slice(args);
        self.node(N::App(h, start, args.len() as u32))
    }
    pub(crate) fn mk_proj(&mut self, s: Name, i: u32, x: V, args: &[V]) -> V {
        let start = self.a.spine.len() as u32;
        self.a.spine.extend_from_slice(args);
        self.node(N::Proj(s, i, x, start, args.len() as u32))
    }
    pub(crate) fn cons(&mut self, v: V, env: Env) -> Env {
        let i = self.a.envs.len() as Env;
        let f = self.vflags(v) | self.a.env_flags[env as usize];
        self.a.used = true;
        self.a.envs.push((v, env));
        self.a.env_flags.push(f);
        i
    }
    fn lookup(&self, mut env: Env, mut i: u32) -> V {
        while i > 0 {
            env = self.a.envs[env as usize].1;
            i -= 1;
        }
        self.a.envs[env as usize].0
    }
    fn sp(&self, a: u32, n: u32) -> Sp {
        Sp::from_slice(&self.a.spine[a as usize..(a + n) as usize])
    }

    /// The value of `e` in `env`.
    pub(crate) fn eval(&mut self, e: Expr, env: Env) -> V {
        if self.st.ex.lbr(e) == 0 {
            return V::ex(e);
        }
        match self.st.get(e) {
            E::BVar(i) => self.lookup(env, i),
            E::App(..) => {
                let (f, args) = self.st.app_args(e);
                let sp: Sp = args.iter().map(|&a| self.thunk(a, env, false)).collect();
                let fv = self.eval(f, env);
                self.apply(fv, &sp)
            }
            E::Lam(..) | E::Pi(..) => self.node(N::Bind(e, env)),
            E::Let(_, _, val, b, _) => {
                let vv = self.thunk(val, env, false);
                let env2 = self.cons(vv, env);
                self.eval(b, env2)
            }
            E::Proj(s, i, x) => {
                let xv = self.thunk(x, env, false);
                self.mk_proj(s, i, xv, &[])
            }
            // Annotations are looked through, as `whnfCore` does.
            E::MData(_, x) => self.eval(x, env),
            _ => unreachable!("a closed term has no loose bound variables"),
        }
    }
    /// `e` in `env`, evaluated when looked at.
    pub(crate) fn thunk(&mut self, e: Expr, env: Env, beta: bool) -> V {
        if self.st.ex.lbr(e) == 0 {
            return V::ex(e);
        }
        if let E::BVar(i) = self.st.get(e) {
            return self.lookup(env, i);
        }
        self.node(N::Thunk(e, env, beta))
    }
    /// The value of a thunk (a value that is no thunk is its own).
    pub(crate) fn force_thunk(&mut self, v: V) -> V {
        if v.term().is_some() {
            return v;
        }
        match self.a.nodes[v.idx()] {
            N::Thunk(e, env, b) => {
                let r = self.eval(e, env);
                let r = self.force_thunk(r);
                self.a.nodes[v.idx()] = N::Forced(e, env, b, r);
                r
            }
            N::Forced(.., r) => r,
            _ => v,
        }
    }

    /// `f` applied to `args`, beta-reducing a `fun`.
    pub(crate) fn apply(&mut self, f: V, args: &[V]) -> V {
        if args.is_empty() {
            return f;
        }
        match self.view(f) {
            W::Bind(e, env) => {
                if !matches!(self.st.get(e), E::Lam(..)) {
                    let fq = self.quote(f);
                    return self.mk_app(Head::Atom(fq), args);
                }
                let (mut body, mut env, mut k) = (e, env, 0);
                while k < args.len() {
                    let E::Lam(_, _, _, b) = self.st.get(body) else {
                        break;
                    };
                    env = self.cons(args[k], env);
                    body = b;
                    k += 1;
                }
                let r = self.eval(body, env);
                self.apply(r, &args[k..])
            }
            W::App(h, mut sp) => {
                sp.extend_from_slice(args);
                self.mk_app(h, &sp)
            }
            W::Proj(s, i, x, mut sp) => {
                sp.extend_from_slice(args);
                self.mk_proj(s, i, x, &sp)
            }
            W::Atom(e) => self.mk_app(Head::Atom(e), args),
        }
    }

    /// The outermost structure of `v`: a beta redex or `let` at the head is reduced, nothing else.
    pub(crate) fn view(&mut self, v: V) -> W {
        if let Some(e) = v.term() {
            return self.view_term(e);
        }
        match self.a.nodes[v.idx()] {
            N::App(h, a, n) => W::App(h, self.sp(a, n)),
            N::Bind(e, env) => W::Bind(e, env),
            N::Proj(s, i, x, a, n) => W::Proj(s, i, x, self.sp(a, n)),
            N::Thunk(..) | N::Forced(..) => {
                let r = self.force_thunk(v);
                self.view(r)
            }
        }
    }
    /// The head of `v` and its number of arguments, as `view` gives them, without making the spine.
    pub(crate) fn hview(&mut self, v: V) -> H {
        if let Some(e) = v.term() {
            // The store keeps the heads of the terms made after the environment; those of the
            // environment's terms are memoized.
            if !self.st.ex.is_base(e) {
                return match self.hview_term(e) {
                    Some(h) => h,
                    None => {
                        let w = self.view(v);
                        Self::h_of(&w)
                    }
                };
            }
            if let Some(h) = self.term_head_memo(e) {
                return h;
            }
            let slot = Self::term_head_slot(e);
            return match self.hview_term(e) {
                Some(h) => {
                    self.a.term_heads[slot] = (e, self.a.decl, h);
                    h
                }
                None => {
                    let w = self.view(v);
                    Self::h_of(&w)
                }
            };
        }
        match self.a.nodes[v.idx()] {
            N::App(h, _, n) => H::App(h, n),
            N::Bind(e, env) => H::Bind(e, env),
            N::Proj(s, i, x, _, n) => H::Proj(s, i, x, n),
            N::Thunk(..) | N::Forced(..) => {
                let r = self.force_thunk(v);
                self.hview(r)
            }
        }
    }
    fn term_head_slot(e: Expr) -> usize {
        (e.0.wrapping_mul(0x9E37_79B9) >> (32 - TERM_HEAD_BITS)) as usize
    }
    /// The memoized head of a term: only terms whose head is no redex have one.
    pub(crate) fn term_head_memo(&mut self, e: Expr) -> Option<H> {
        if self.a.term_heads.is_empty() {
            self.a.term_heads = vec![(NOT_QUOTED, 0, H::Atom(NOT_QUOTED)); 1 << TERM_HEAD_BITS];
        }
        let (k, d, h) = self.a.term_heads[Self::term_head_slot(e)];
        (k == e && d == self.a.decl).then_some(h)
    }
    /// The head of a term, unless its head is a redex.
    fn hview_term(&self, e: Expr) -> Option<H> {
        let (f, n) = self.st.app_head(e);
        Some(match self.st.get(f) {
            E::Const(c, us) => H::App(Head::Const(c, us), n),
            E::FVar(x) => H::App(Head::FVar(x), n),
            E::MVar(m) => H::App(Head::MVar(m), n),
            E::Proj(s, i, x) => H::Proj(s, i, V::ex(x), n),
            E::Lam(..) | E::Pi(..) if n == 0 => H::Bind(e, 0),
            E::Lam(..) | E::Let(..) | E::MData(..) => return None,
            _ if n == 0 => H::Atom(e),
            _ => H::App(Head::Atom(f), n),
        })
    }
    /// The spine of `v` as `view` gives it.
    pub(crate) fn spine(&mut self, v: V) -> Sp {
        match self.view(v) {
            W::App(_, sp) | W::Proj(_, _, _, sp) => sp,
            W::Bind(..) | W::Atom(_) => Sp::new(),
        }
    }
    fn h_of(w: &W) -> H {
        match *w {
            W::App(h, ref sp) => H::App(h, sp.len() as u32),
            W::Bind(e, env) => H::Bind(e, env),
            W::Proj(s, i, x, ref sp) => H::Proj(s, i, x, sp.len() as u32),
            W::Atom(e) => H::Atom(e),
        }
    }

    /// `v` with a beta redex or `let` at its head reduced and a thunk forced.
    pub(crate) fn whnf_redex(&mut self, v: V) -> V {
        if let Some(e) = v.term() {
            match self.st.get(e) {
                E::Let(_, _, val, b, _) => {
                    let env = self.cons(V::ex(val), 0);
                    let r = self.eval(b, env);
                    return self.whnf_redex(r);
                }
                E::App(..) => {
                    let f = self.st.app_fn(e);
                    if matches!(self.st.get(f), E::Lam(..) | E::Let(..)) {
                        let (_, args) = self.st.app_args(e);
                        let sp: Sp = args.iter().map(|&a| V::ex(a)).collect();
                        let r = self.apply(V::ex(f), &sp);
                        return self.whnf_redex(r);
                    }
                    if let E::MData(_, x) = self.st.get(f) {
                        let (_, args) = self.st.app_args(e);
                        let t = self.st.apps(x, &args);
                        return self.whnf_redex(V::ex(t));
                    }
                }
                E::MData(_, x) => return self.whnf_redex(V::ex(x)),
                _ => {}
            }
            return v;
        }
        match self.a.nodes[v.idx()] {
            N::Thunk(..) | N::Forced(..) => {
                let r = self.force_thunk(v);
                self.whnf_redex(r)
            }
            _ => v,
        }
    }
    /// `whnf_redex` and the view of the result.
    pub(crate) fn whnf_view(&mut self, v: V) -> (V, W) {
        let v = self.whnf_redex(v);
        (v, self.view(v))
    }
    fn view_term(&mut self, e: Expr) -> W {
        match self.st.get(e) {
            E::App(..) => {
                let (f, args) = self.st.app_args(e);
                let sp: Sp = args.iter().map(|&a| V::ex(a)).collect();
                match self.st.get(f) {
                    E::Const(c, us) => W::App(Head::Const(c, us), sp),
                    E::FVar(x) => W::App(Head::FVar(x), sp),
                    E::MVar(m) => W::App(Head::MVar(m), sp),
                    E::Proj(s, i, x) => W::Proj(s, i, V::ex(x), sp),
                    E::Lam(..) | E::Let(..) => {
                        let r = self.apply(V::ex(f), &sp);
                        self.view(r)
                    }
                    E::MData(_, x) => {
                        let t = self.st.apps(x, &args);
                        self.view_term(t)
                    }
                    _ => W::App(Head::Atom(f), sp),
                }
            }
            E::Const(c, us) => W::App(Head::Const(c, us), Sp::new()),
            E::FVar(x) => W::App(Head::FVar(x), Sp::new()),
            E::MVar(m) => W::App(Head::MVar(m), Sp::new()),
            E::Lam(..) | E::Pi(..) => W::Bind(e, 0),
            E::Let(_, _, val, b, _) => {
                let env = self.cons(V::ex(val), 0);
                let r = self.eval(b, env);
                self.view(r)
            }
            E::Proj(s, i, x) => W::Proj(s, i, V::ex(x), Sp::new()),
            E::MData(_, x) => self.view_term(x),
            _ => W::Atom(e),
        }
    }

    pub(crate) fn head_expr(&mut self, h: Head) -> Expr {
        match h {
            Head::Const(c, us) => self.st.cnst_l(c, us),
            Head::FVar(x) => self.st.fvar(x),
            Head::MVar(m) => self.st.mvar(m),
            Head::Atom(e) => e,
            Head::Alt(a) => {
                let x = self.alt_fvar(a);
                self.st.fvar(x)
            }
        }
    }

    /// The local of alternative `a`, made with those of its matcher as Lean's `reduceMatcher?` makes them.
    pub(crate) fn alt_fvar(&mut self, a: u32) -> u32 {
        let (set, j) = self.a.alts[a as usize];
        let (aux, n, made) = self.a.alt_sets[set as usize].clone();
        if let Some(xs) = made {
            return xs[j as usize];
        }
        let saved = self.lctx;
        let mut xs = Vec::with_capacity(n as usize);
        let mut ty = self.v_infer(aux).unwrap_or_else(|_| V::ex(self.st.prop()));
        for _ in 0..n {
            ty = self.v_whnf(ty);
            let (x, bi, d, b, env) = match self.view(ty) {
                W::Bind(e, env) => match self.st.get(e) {
                    E::Pi(x, bi, d, b) => (x, bi, d, b, env),
                    _ => panic!("value core: matcher type is no telescope"),
                },
                _ => panic!("value core: matcher type is no telescope"),
            };
            let dv = self.thunk(d, env, false);
            let dq = self.quote(dv);
            let h = self.push_local(x, dq, None, bi, false);
            xs.push(self.fvar_id(h));
            let env2 = self.cons(V::ex(h), env);
            ty = self.thunk(b, env2, false);
        }
        self.lctx = saved;
        let r = xs[j as usize];
        self.a.alt_sets[set as usize].2 = Some(xs);
        r
    }

    /// The term `v` stands for.
    pub(crate) fn quote(&mut self, v: V) -> Expr {
        if let Some(e) = v.term() {
            return e;
        }
        let q = self.a.quoted[v.idx()];
        if q != NOT_QUOTED {
            return q;
        }
        let q = self.quote_node(v);
        self.a.quoted[v.idx()] = q;
        q
    }
    fn quote_node(&mut self, v: V) -> Expr {
        match self.a.nodes[v.idx()] {
            N::App(h, a, n) => {
                let f = self.head_expr(h);
                self.quote_apps(f, a, n)
            }
            N::Bind(e, env) => self.quote_closure(e, env, false),
            N::Thunk(e, env, b) | N::Forced(e, env, b, _) => self.quote_closure(e, env, b),
            N::Proj(s, i, x, a, n) => {
                let xq = self.quote(x);
                let p = self.st.mk(E::Proj(s, i, xq));
                self.quote_apps(p, a, n)
            }
        }
    }
    fn quote_apps(&mut self, mut f: Expr, a: u32, n: u32) -> Expr {
        for k in a..a + n {
            let x = self.a.spine[k as usize];
            let q = self.quote(x);
            f = self.st.app(f, q);
        }
        f
    }
    fn quote_closure(&mut self, e: Expr, env: Env, beta: bool) -> Expr {
        let k = self.st.ex.lbr(e);
        if k == 0 {
            return e;
        }
        let mut sub: SmallVec<[Expr; 8]> = SmallVec::with_capacity(k as usize);
        let mut c = env;
        for _ in 0..k {
            let (x, next) = self.a.envs[c as usize];
            sub.push(self.quote(x));
            c = next;
        }
        sub.reverse();
        if beta { self.instantiate_beta_rev(e, &sub) } else { self.st.instantiate_rev(e, &sub) }
    }


    /// Whether `a` and `b` are the same value: the same term or suspended term, or after reducing
    /// beta redexes and `let`s at their heads, the same head applied to the same spine (Lean's pointer
    /// equality of hash-consed terms, up to those reductions).
    pub(crate) fn v_same(&mut self, a: V, b: V) -> bool {
        if a == b {
            return true;
        }
        if a.term().is_some() && b.term().is_some() {
            return false;
        }
        let key = if a.0 < b.0 { (a.0, b.0) } else { (b.0, a.0) };
        if let Some(&r) = self.a.same.get(&key) {
            return r;
        }
        let r = self.v_same_go(a, b);
        self.a.used = true;
        self.a.same.insert(key, r);
        r
    }
    fn v_same_go(&mut self, a: V, b: V) -> bool {
        if let (None, None) = (a.term(), b.term()) {
            match (self.a.nodes[a.idx()], self.a.nodes[b.idx()]) {
                (N::Thunk(e1, v1, _) | N::Forced(e1, v1, _, _) | N::Bind(e1, v1), N::Thunk(e2, v2, _) | N::Forced(e2, v2, _, _) | N::Bind(e2, v2))
                    if e1 == e2 && self.env_same(v1, v2, self.st.ex.lbr(e1)) =>
                {
                    return true;
                }
                _ => {}
            }
        }
        let (a, wa) = self.whnf_view(a);
        let (b, wb) = self.whnf_view(b);
        if a == b {
            return true;
        }
        if a.term().is_some() && b.term().is_some() {
            return false;
        }
        match (wa, wb) {
            (W::App(h1, s1), W::App(h2, s2)) => h1 == h2 && s1.len() == s2.len() && s1.iter().zip(&s2).all(|(&x, &y)| self.v_same(x, y)),
            (W::Proj(p1, i1, x1, s1), W::Proj(p2, i2, x2, s2)) => {
                p1 == p2 && i1 == i2 && s1.len() == s2.len() && self.v_same(x1, x2) && s1.iter().zip(&s2).all(|(&x, &y)| self.v_same(x, y))
            }
            (W::Bind(e1, v1), W::Bind(e2, v2)) => (e1 == e2 && self.env_same(v1, v2, self.st.ex.lbr(e1))) || self.quote(a) == self.quote(b),
            (W::Atom(e1), W::Atom(e2)) => e1 == e2,
            _ => false,
        }
    }
    fn env_same(&mut self, mut a: Env, mut b: Env, k: u32) -> bool {
        for _ in 0..k {
            if a == b {
                return true;
            }
            let (x, na) = self.a.envs[a as usize];
            let (y, nb) = self.a.envs[b as usize];
            if !self.v_same(x, y) {
                return false;
            }
            a = na;
            b = nb;
        }
        true
    }
}
