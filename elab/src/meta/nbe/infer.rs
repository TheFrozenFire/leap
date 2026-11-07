//! Type inference on values (Lean's `inferType`): the type of an application is its head's type
//! with the arguments put in the binders' environment, not substituted.
use super::{H, Head, Nbe, Sp, V, W};
use crate::expr::{E, Expr};
use crate::meta::infer::{LB3, LSub};
use crate::meta::{Ex, R, Transparency as T, err};
use crate::name::Name;

impl Nbe {
    /// The trait's `inferType`, with the reference's caches.
    pub(crate) fn v_infer_top(&mut self, e: Expr) -> R<Expr> {
        if let Some(t) = self.infer_atom(e)? {
            return Ok(t);
        }
        let cache = !self.st.has_mvar(e);
        let slot = (e.0.wrapping_mul(0x9E37_79B9) >> (32 - crate::meta::IMV_MEMO_BITS)) as usize;
        if cache {
            if let Some(&t) = self.caches.infer.get(&e) {
                return Ok(t);
            }
        } else {
            let (k, t, ep) = self.infer_memo[slot];
            if k == e.0 && ep == self.assign_epoch {
                return Ok(Expr(t));
            }
        }
        let old = self.transparency;
        self.transparency = old.max(T::Default);
        let r = match self.st.get(e) {
            E::Pi(..) => self.infer_pi(e),
            E::Lam(..) | E::Let(..) => self.infer_lambda(e),
            E::App(..) if !matches!(self.st.get(self.st.app_fn(e)), E::Lam(..) | E::Let(..)) => self.infer_app_term(e),
            _ => self.v_scope(|m| {
                let t = m.v_infer(V::ex(e))?;
                Ok(m.quote(t))
            }),
        };
        self.transparency = old;
        let t = r?;
        if cache && !self.st.has_mvar(t) {
            self.caches.infer.insert(e, t);
        } else if !cache {
            self.infer_memo[slot] = (e.0, t.0, self.assign_epoch);
        }
        Ok(t)
    }

    /// The type of an application term: the head's type with the arguments for its binders in one
    /// substitution, `whnf` exposing the binders the type does not show.
    fn infer_app_term(&mut self, e: Expr) -> R<Expr> {
        let (f, args) = self.st.app_args(e);
        let mut ft = self.v_infer_top(f)?;
        let mut j = 0;
        for i in 0..args.len() {
            match self.st.get(ft) {
                E::Pi(_, _, _, b) => ft = b,
                _ => {
                    let t = self.instantiate_beta_rev(ft, &args[j..i]);
                    let t = self.whnf(t);
                    match self.st.get(t) {
                        E::Pi(_, _, _, b) => {
                            j = i;
                            ft = b;
                        }
                        _ => return err("function expected"),
                    }
                }
            }
        }
        Ok(self.instantiate_beta_rev(ft, &args[j..]))
    }

    /// The type of a variable, sort, literal or constant.
    fn infer_atom(&mut self, e: Expr) -> R<Option<Expr>> {
        Ok(Some(match self.st.get(e) {
            E::BVar(_) => return err("unexpected bound variable"),
            E::FVar(x) => self.fvars[x as usize].ty,
            E::MVar(m) => self.mvars[m as usize].ty,
            E::Sort(l) => {
                let l2 = self.st.lv.succ(l);
                self.st.sort(l2)
            }
            E::Nat(_) | E::BigNat(_) => {
                let n = self.k.nat;
                self.st.cnst(n, &[])
            }
            E::Str(_) => {
                let n = self.k.string;
                self.st.cnst(n, &[])
            }
            E::Const(c, us) => match self.instantiate_type(c, us) {
                Some(t) => t,
                None => return err(format!("unknown constant {}", self.st.names.display(c))),
            },
            _ => return Ok(None),
        }))
    }

    /// The type of `v`.
    pub(crate) fn v_infer(&mut self, v: V) -> R<V> {
        if let Some(e) = v.term() {
            if let Some(t) = self.infer_atom(e)? {
                return Ok(V::ex(t));
            }
            match self.st.get(e) {
                E::Pi(..) | E::Lam(..) | E::Let(..) => return Ok(V::ex(self.v_infer_top(e)?)),
                _ => {
                    if !self.st.has_mvar(e) {
                        if let Some(&t) = self.caches.infer.get(&e) {
                            return Ok(V::ex(t));
                        }
                    } else {
                        let slot = (e.0.wrapping_mul(0x9E37_79B9) >> (32 - crate::meta::IMV_MEMO_BITS)) as usize;
                        let (k, t, ep) = self.infer_memo[slot];
                        if k == e.0 && ep == self.assign_epoch {
                            return Ok(V::ex(Expr(t)));
                        }
                    }
                }
            }
        }
        // Other values: memoized as `v_whnf` memoizes them.
        let epoch = if self.vflags(v) & super::VF_MVAR != 0 { self.assign_epoch } else { 0 };
        if v.term().is_none()
            && let Some(&(t, ep)) = self.a.infer.get(&v.0)
            && ep == epoch
        {
            return Ok(t);
        }
        let old = self.transparency;
        self.transparency = old.max(T::Default);
        let r = self.v_infer_core(v);
        self.transparency = old;
        let t = r?;
        // Types of terms go to the caches by term, as the reference's; other values' to the arena.
        if let Some(e) = v.term() {
            let q = self.quote(t);
            if !self.st.has_mvar(e) {
                if !self.st.has_mvar(q) {
                    self.m.caches.infer.insert(e, q);
                }
            } else {
                let slot = (e.0.wrapping_mul(0x9E37_79B9) >> (32 - crate::meta::IMV_MEMO_BITS)) as usize;
                self.m.infer_memo[slot] = (e.0, q.0, self.m.assign_epoch);
            }
            return Ok(V::ex(q));
        }
        self.a.used = true;
        self.a.infer.insert(v.0, (t, epoch));
        Ok(t)
    }
    fn v_infer_core(&mut self, v: V) -> R<V> {
        // A `fun` applied: the head's type instantiated, as Lean infers it.
        if let Some(e) = v.term()
            && let E::App(..) = self.st.get(e)
        {
            let f = self.st.app_fn(e);
            if matches!(self.st.get(f), E::Lam(..) | E::Let(..)) {
                let (_, args) = self.st.app_args(e);
                let sp: Sp = args.iter().map(|&a| V::ex(a)).collect();
                let ft = self.v_infer(V::ex(f))?;
                return self.v_instantiate_forall(ft, &sp, true);
            }
        }
        let (v, w) = self.whnf_view(v);
        match w {
            W::App(h, sp) => {
                let ft = match h {
                    Head::Const(c, us) => match self.instantiate_type(c, us) {
                        Some(t) => V::ex(t),
                        None => {
                            return err(format!("unknown constant {}", self.st.names.display(c)));
                        }
                    },
                    Head::FVar(x) => V::ex(self.fvars[x as usize].ty),
                    Head::MVar(m) => V::ex(self.mvars[m as usize].ty),
                    Head::Atom(e) => V::ex(self.infer_atom(e)?.ok_or_else(|| Ex::Error("function expected".into()))?),
                    Head::Alt(a) => {
                        let x = self.alt_fvar(a);
                        V::ex(self.fvars[x as usize].ty)
                    }
                };
                self.v_instantiate_forall(ft, &sp, true)
            }
            W::Bind(..) => {
                let e = self.quote(v);
                Ok(V::ex(self.v_infer_top(e)?))
            }
            W::Proj(s, i, x, sp) => {
                let t = self.v_infer_proj(s, i, x)?;
                self.v_instantiate_forall(t, &sp, true)
            }
            W::Atom(e) => Ok(V::ex(self.infer_atom(e)?.ok_or_else(|| Ex::Error("unexpected term".into()))?)),
        }
    }

    /// The body of the function type `ft` with the arguments `args` for its binders (whnf-ing to
    /// expose binders), quoted with beta as Lean's `instantiateBetaRevRange` when `beta`.
    pub(crate) fn v_instantiate_forall(&mut self, mut ft: V, args: &[V], beta: bool) -> R<V> {
        let mut i = 0;
        while i < args.len() {
            let (mut e, mut env) = match self.hview(ft) {
                H::Bind(e, env) if matches!(self.st.get(e), E::Pi(..)) => (e, env),
                _ => {
                    let w = self.v_whnf(ft);
                    match self.hview(w) {
                        H::Bind(e, env) if matches!(self.st.get(e), E::Pi(..)) => (e, env),
                        _ => return err("function expected"),
                    }
                }
            };
            // The binders of the telescope as written take the arguments in one environment.
            while i < args.len()
                && let E::Pi(_, _, _, b) = self.st.get(e)
            {
                env = self.cons(args[i], env);
                e = b;
                i += 1;
            }
            ft = self.thunk(e, env, beta);
        }
        Ok(ft)
    }

    fn v_infer_proj(&mut self, s: Name, i: u32, x: V) -> R<V> {
        let t = self.v_infer(x)?;
        let t = self.v_whnf(t);
        let W::App(Head::Const(c, us), targs) = self.view(t) else {
            return err("invalid projection");
        };
        if c != s {
            return err("invalid projection: structure mismatch");
        }
        let Some((ctor, nparams, _)) = self.is_structure_like(c) else {
            return err("invalid projection: not a structure");
        };
        let Some(cty) = self.instantiate_type(ctor, us) else {
            return err("invalid projection");
        };
        let mut ct = self.v_instantiate_forall(V::ex(cty), &targs[..nparams as usize], true)?;
        for k in 0..i {
            ct = self.v_whnf(ct);
            let W::Bind(e, env) = self.view(ct) else {
                return err("invalid projection");
            };
            let E::Pi(_, _, _, b) = self.st.get(e) else {
                return err("invalid projection");
            };
            let p = self.mk_proj(s, k, x, &[]);
            let env2 = self.cons(p, env);
            ct = self.thunk(b, env2, false);
        }
        ct = self.v_whnf(ct);
        let W::Bind(e, env) = self.view(ct) else {
            return err("invalid projection");
        };
        let E::Pi(_, _, d, _) = self.st.get(e) else {
            return err("invalid projection");
        };
        let d = self.thunk(d, env, false);
        Ok(self.v_consume_type_annotations(d))
    }

    /// Strip `optParam`, `autoParam`, `outParam` and `semiOutParam`.
    fn v_consume_type_annotations(&mut self, mut v: V) -> V {
        loop {
            let H::App(Head::Const(c, _), _) = self.hview(v) else {
                return v;
            };
            if c != self.k.opt_param && c != self.k.auto_param && c != self.k.out_param && c != self.k.semi_out_param {
                return v;
            }
            let sp = self.spine(v);
            if (c == self.k.opt_param || c == self.k.auto_param) && sp.len() == 2 {
                v = sp[0];
            } else if (c == self.k.out_param || c == self.k.semi_out_param) && sp.len() == 1 {
                v = sp[0];
            } else {
                return v;
            }
        }
    }

    /// Whether `v` is a proof.
    pub(crate) fn v_is_proof(&mut self, v: V) -> bool {
        let q = match v.term() {
            Some(e) => self.is_proof_quick(e),
            None => match self.hview(v) {
                H::App(Head::Alt(_), _) => LB3::Undef,
                H::App(h, n) => {
                    let f = self.head_expr(h);
                    self.is_proof_quick_app(f, n)
                }
                H::Bind(e, _) if matches!(self.st.get(e), E::Pi(..)) => LB3::False,
                H::Atom(_) => LB3::False,
                _ => LB3::Undef,
            },
        };
        match q {
            LB3::True => true,
            LB3::False => false,
            LB3::Undef => match self.v_infer(v) {
                Ok(t) => self.v_is_prop(t),
                Err(_) => false,
            },
        }
    }

    /// Whether `t` is a proposition.
    pub(crate) fn v_is_prop(&mut self, t: V) -> bool {
        let q = match t.term() {
            Some(e) => self.is_prop_quick(e),
            None => match self.hview(t) {
                H::App(Head::Alt(_), _) => LB3::Undef,
                H::App(h, n) => {
                    let f = self.head_expr(h);
                    self.is_prop_quick_app(f, n, &LSub::default())
                }
                H::Bind(e, _) if matches!(self.st.get(e), E::Lam(..)) => LB3::False,
                H::Atom(_) => LB3::False,
                _ => LB3::Undef,
            },
        };
        match q {
            LB3::True => true,
            LB3::False => false,
            LB3::Undef => {
                let Ok(tt) = self.v_infer(t) else {
                    return false;
                };
                let tt = self.v_whnf_at(T::Default, tt);
                match self.view(tt) {
                    W::Atom(e) => match self.st.get(e) {
                        E::Sort(l) => self.is_always_zero(l),
                        _ => false,
                    },
                    _ => false,
                }
            }
        }
    }
}
