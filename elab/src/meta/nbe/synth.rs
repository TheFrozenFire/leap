//! Instance synthesis on the value core: the reference's tabled resolution (Lean's
//! `SynthInstance.lean`), with its unifications, reductions and type inference on values.
use super::Nbe;
use crate::expr::{E, Expr};
use crate::level::Level;
use crate::meta::synth::{Cached, Cand, CandVal, MAX_RESULT_SIZE, MAX_STEPS, TC_FVAR_BASE};
use crate::meta::{Ex, MKind, R, Saved, Snap, Transparency as T};
use crate::name::Name;
use rustc_hash::FxHashMap;
use std::rc::Rc;

struct GNode {
    mvar: Expr,
    key: Expr,
    snap: Snap,
    insts: Vec<Cand>,
    idx: usize,
    type_has_mvars: bool,
}

#[derive(Clone)]
struct CNode {
    mvar: Expr,
    key: Expr,
    snap: Snap,
    subgoals: Vec<Expr>,
    size: u32,
}

enum Waiter {
    Root,
    Consumer(CNode),
}

#[derive(Clone)]
struct Answer {
    res: Cached,
    ty: Expr,
    size: u32,
}

struct Entry {
    waiters: Vec<Waiter>,
    answers: Vec<Rc<Answer>>,
}

struct Search {
    base: Saved,
    result: Option<Cached>,
    gstack: Vec<GNode>,
    rstack: Vec<(CNode, Rc<Answer>)>,
    table: FxHashMap<Expr, Entry>,
}

impl Nbe {
    /// `synthInstance?`: an instance of the class `ty`, if one is found.
    pub fn synth_instance(&mut self, ty: Expr) -> R<Option<Expr>> {
        let old_cfg = self.cfg;
        let old_t = self.transparency;
        self.cfg.stuck_ex = true;
        self.cfg.fo_approx = true;
        self.cfg.ctx_approx = true;
        self.cfg.const_approx = false;
        self.cfg.univ_approx = false;
        self.cfg.in_tc = true;
        self.transparency = T::Instances;
        let i0 = if self.trace_tc_stats { crate::instr::count() } else { 0 };
        let r = self.synth_core(ty);
        if self.trace_tc_stats {
            let ok = matches!(r, Ok(Some(_)));
            eprintln!("TCSTAT {} {} {} {}", self.depth, crate::instr::count() - i0, ok, crate::pp::pp(self, ty, 4).chars().take(200).collect::<String>().replace('\n', " "));
        }
        self.cfg = old_cfg;
        self.transparency = old_t;
        r
    }
    fn synth_core(&mut self, ty: Expr) -> R<Option<Expr>> {
        let ty = self.instantiate_mvars(ty);
        let (ty, key_ty, has_outs) = self.tc_preprocess(ty)?;
        let insts = self.ctx_insts(self.lctx);
        let key = (insts, key_ty, self.synth.pending_depth);
        if let Some(c) = self.synth.cache.get(&key).cloned() {
            return self.use_cached(ty, c);
        }
        let xk = self.xkey(key_ty, &key.0);
        if let Some(k) = &xk
            && let Some(c) = self.xcache_get(k)
        {
            self.synth.cache.insert(key, c.clone());
            return self.use_cached(ty, c);
        }
        let saved = self.save();
        let old_allow = self.allow_level_assign;
        self.depth += 1;
        self.allow_level_assign = true;
        let outer_hidden = self.searched_hidden.replace(false);
        self.searching += 1;
        let r = (|| {
            let goal = if has_outs || !self.st.ex.has_any_mvar(ty) { self.preprocess_out_param(ty)? } else { ty };
            self.tc_main(goal)
        })();
        self.searching -= 1;
        let searched_hidden = self.searched_hidden.replace(outer_hidden || self.searched_hidden.get());
        self.depth -= 1;
        self.allow_level_assign = old_allow;
        self.restore(saved);
        let abst = r?;
        let result = match &abst {
            None => None,
            Some(c) => self.apply_abstract(ty, c)?,
        };
        let cache_val = match (&abst, result) {
            (None, _) => Some(None),
            (Some(c), Some(res)) if c.num_mvars == 0 && c.lparams.is_empty() && !has_outs => {
                Some(Some(Cached { expr: res, num_mvars: 0, lparams: Vec::new() }))
            }
            (Some(_), None) if !has_outs => Some(None),
            (Some(c), _) => Some(Some(c.clone())),
        };
        if let Some(v) = cache_val {
            if let Some(k) = xk
                && !searched_hidden
            {
                self.xcache_put(k, &v);
            }
            self.synth.cache.insert(key, v);
        }
        Ok(result)
    }

    fn use_cached(&mut self, ty: Expr, c: Option<Cached>) -> R<Option<Expr>> {
        match c {
            None => Ok(None),
            Some(c) => {
                if c.num_mvars == 0 && c.lparams.is_empty() {
                    if self.assign_out_params(ty, c.expr)? { Ok(Some(c.expr)) } else { Ok(None) }
                } else {
                    self.apply_abstract(ty, &c)
                }
            }
        }
    }
    /// `preprocess`: the goal with its binders' body in whnf, the type used
    /// in the cache key (out-params replaced by a wildcard), and whether the
    /// class has out-params and the goal has metavariables.
    fn tc_preprocess(&mut self, ty: Expr) -> R<(Expr, Expr, bool)> {
        let saved = self.lctx;
        let r = (|| {
            let (xs, body) = self.forall_telescope_reducing(ty);
            let body = self.whnf(body);
            let ty2 = self.mk_forall(&xs, body)?;
            if !self.st.ex.has_any_mvar(ty2) {
                return Ok((ty2, ty2, false));
            }
            let (f, args) = self.st.app_args(body);
            let E::Const(c, us) = self.st.get(f) else { return Ok((ty2, ty2, false)) };
            let outs = match self.info.classes.get(&c) {
                Some(ci) if !ci.out_params.is_empty() => ci.out_params.clone(),
                _ => return Ok((ty2, ty2, false)),
            };
            let wild = self.st.fvar(TC_FVAR_BASE - 1);
            let mut nargs = args.to_vec();
            for &i in &outs {
                if (i as usize) < nargs.len() {
                    nargs[i as usize] = wild;
                }
            }
            let f2 = self.st.cnst_l(c, us);
            let body2 = self.st.apps(f2, &nargs);
            let key = self.mk_forall(&xs, body2)?;
            Ok((ty2, key, true))
        })();
        self.lctx = saved;
        r
    }
    fn preprocess_out_param(&mut self, ty: Expr) -> R<Expr> {
        let saved = self.lctx;
        let r = (|| {
            let (xs, body) = self.forall_telescope(ty);
            let (f, args) = self.st.app_args(body);
            let E::Const(c, _) = self.st.get(f) else { return Ok(ty) };
            let outs = match self.info.classes.get(&c) {
                Some(ci) if !ci.out_params.is_empty() => ci.out_params.clone(),
                _ => return Ok(ty),
            };
            let mut ct = self.infer(f)?;
            let mut nargs = args.to_vec();
            for i in 0..nargs.len() {
                ct = self.whnf(ct);
                let E::Pi(_, _, d, b) = self.st.get(ct) else { return Err(Ex::Error("type class resolution failed, insufficient number of arguments".into())) };
                if outs.contains(&(i as u32)) {
                    nargs[i] = self.new_mvar(d, MKind::Natural);
                }
                ct = self.st.instantiate1(b, nargs[i]);
            }
            let body2 = self.st.apps(f, &nargs);
            self.mk_forall(&xs, body2)
        })();
        self.lctx = saved;
        r
    }
    fn assign_out_params(&mut self, ty: Expr, result: Expr) -> R<bool> {
        let rt = self.infer(result)?;
        let old_cfg = self.cfg;
        self.cfg.assign_synthetic_opaque = true;
        self.cfg.stuck_ex = false;
        let r = self.with_transparency(T::Default, |m| m.is_def_eq(ty, rt));
        self.cfg = old_cfg;
        r
    }
    fn apply_abstract(&mut self, ty: Expr, c: &Cached) -> R<Option<Expr>> {
        let res = self.open_abstract(c);
        if !self.assign_out_params(ty, res)? {
            return Ok(None);
        }
        let res = self.instantiate_mvars(res);
        if self.st.ex.has_any_mvar(res) {
            let old_cfg = self.cfg;
            self.cfg.stuck_ex = false;
            let ok = self.with_transparency(T::Default, |m| m.check(res));
            self.cfg = old_cfg;
            if ok.is_err() {
                return Ok(None);
            }
        }
        Ok(Some(res))
    }
    /// Introduce the binders of `t` (reducing to expose them) as locals.
    fn forall_telescope_reducing(&mut self, t: Expr) -> (Vec<Expr>, Expr) {
        let mut xs = Vec::new();
        let mut t = t;
        loop {
            t = self.telescope_run(t, &mut xs, true);
            let t2 = self.whnf(t);
            if !matches!(self.st.get(t2), E::Pi(..)) {
                return (xs, t);
            }
            t = t2;
        }
    }
    fn tc_main(&mut self, ty: Expr) -> R<Option<Cached>> {
        let mvar = self.new_mvar(ty, MKind::Natural);
        let key = self.table_key(ty);
        let base = self.save();
        let mut s = Search { base, result: None, gstack: Vec::new(), rstack: Vec::new(), table: FxHashMap::default() };
        let snap = Snap::default();
        self.new_subgoal(&mut s, snap, key, mvar, Waiter::Root)?;
        let mut steps = 0;
        loop {
            steps += 1;
            if steps > MAX_STEPS || !self.tick() {
                return Err(Ex::Error("instance search: too many steps".into()));
            }
            if let Some((cn, ans)) = s.rstack.pop() {
                self.tc_resume(&mut s, cn, ans)?;
            } else if !s.gstack.is_empty() {
                self.tc_generate(&mut s)?;
            } else {
                return Ok(None);
            }
            if let Some(r) = s.result.take() {
                return Ok(Some(r));
            }
        }
    }
    fn new_subgoal(&mut self, s: &mut Search, snap: Snap, key: Expr, mvar: Expr, w: Waiter) -> R<()> {
        self.goto(&s.base, &snap);
        let E::MVar(m) = self.st.get(mvar) else { unreachable!() };
        let mt = self.mvars[m as usize].ty;
        let mt = self.instantiate_mvars(mt);
        let saved = self.lctx;
        self.lctx = self.mvars[m as usize].lctx;
        let insts = self.get_instances(mt);
        self.lctx = saved;
        let insts = insts?;
        if insts.is_empty() {
            return Ok(());
        }
        let has = self.st.ex.has_any_mvar(mt);
        let snap = self.snapshot(&s.base);
        let n = insts.len();
        if self.trace_tc {
            eprintln!("TC new goal [{}] {} ({} instances)", s.table.len(), crate::pp::pp(self, mt, 5), n);
        }
        s.gstack.push(GNode { mvar, key, snap, insts, idx: n, type_has_mvars: has });
        s.table.insert(key, Entry { waiters: vec![w], answers: Vec::new() });
        Ok(())
    }
    fn tc_generate(&mut self, s: &mut Search) -> R<()> {
        let top = s.gstack.len() - 1;
        if s.gstack[top].idx == 0 {
            s.gstack.pop();
            return Ok(());
        }
        let key = s.gstack[top].key;
        if !s.gstack[top].type_has_mvars
            && let Some(e) = s.table.get(&key)
            && e.answers.iter().any(|a| a.res.num_mvars == 0)
        {
            s.gstack.pop();
            return Ok(());
        }
        s.gstack[top].idx -= 1;
        let idx = s.gstack[top].idx;
        let inst = s.gstack[top].insts[idx].clone();
        let mvar = s.gstack[top].mvar;
        let snap = s.gstack[top].snap.clone();
        self.goto(&s.base, &snap);
        if self.trace_tc {
            let v = match inst.val {
                CandVal::Const(n, _) => self.st.cnst(n, &[]),
                CandVal::FVar(x) => self.st.fvar(x),
            };
            eprintln!("TC try {}", crate::pp::pp(self, v, 2));
        }
        if let Some(subgoals) = self.try_resolve(mvar, &inst)? {
            let snap = self.snapshot(&s.base);
            self.consume(s, CNode { mvar, key, snap, subgoals, size: 0 })?;
        }
        Ok(())
    }
    fn try_resolve(&mut self, mvar: Expr, inst: &Cand) -> R<Option<Vec<Expr>>> {
        let E::MVar(m) = self.st.get(mvar) else { unreachable!() };
        let mt = self.mvars[m as usize].ty;
        let saved = self.lctx;
        self.lctx = self.mvars[m as usize].lctx;
        let r = (|| {
            let lctx = self.lctx;
            let (xs, body) = self.forall_telescope_reducing(mt);
            // getSubgoals
            // The instance's type with its universe parameters `ps` still to be replaced by `us`.
            let (mut val, mut cur, mut ps, us) = match inst.val {
                CandVal::Const(n, nl) => {
                    let us: Vec<Level> = (0..nl).map(|_| self.new_lmvar()).collect();
                    let c = self.find(n).expect("instance constant");
                    let (ty, ps) = (c.ty, c.lparams.clone());
                    (self.st.cnst(n, &us), ty, ps, us)
                }
                CandVal::FVar(x) => (self.st.fvar(x), self.fvars[x as usize].ty, Vec::new(), Vec::new()),
            };
            let mut mvars = Vec::new();
            // The binders of `cur` refer to `apps[start..]`, which are substituted lazily.
            let mut apps: Vec<Expr> = Vec::new();
            let mut start = 0;
            let mut lists = Vec::new();
            let ity = loop {
                if let E::Pi(_, _, d, b) = self.st.get(cur) {
                    let d = self.st.instantiate_rev_lparams_with(d, &apps[start..], &ps, &us, &mut lists);
                    let dt = self.mk_forall(&xs, d)?;
                    let mv = self.new_mvar_in(dt, lctx, MKind::Natural, Name::ANON);
                    let app = self.st.apps(mv, &xs);
                    val = self.st.app(val, app);
                    apps.push(app);
                    mvars.push(mv);
                    cur = b;
                    continue;
                }
                let t = self.st.instantiate_rev_lparams_with(cur, &apps[start..], &ps, &us, &mut lists);
                // An application of an inductive type, as a class is, is its own weak head normal form.
                let h = self.st.app_fn(t);
                if let Some(n) = self.st.const_name(h)
                    && matches!(self.const_kind(n), Some(crate::env::Kind::Induct { .. }))
                {
                    break t;
                }
                let t2 = self.whnf(t);
                if !matches!(self.st.get(t2), E::Pi(..)) {
                    break t;
                }
                cur = t2;
                start = apps.len();
                ps.clear();
            };
            let subgoals: Vec<Expr> = inst.synth_order.iter().filter_map(|&i| mvars.get(i as usize).copied()).collect();
            for &g in &subgoals {
                let E::MVar(gm) = self.st.get(g) else { unreachable!() };
                self.mvars[gm as usize].instance_typed = true;
            }
            let i0 = if self.trace_tc { crate::instr::count() } else { 0 };
            let ok = self.is_def_eq(body, ity);
            if self.trace_tc {
                let di = crate::instr::count() - i0;
                eprintln!("TC   [{}K] {} =?= {} : {:?}", di / 1000, crate::pp::pp(self, body, 6), crate::pp::pp(self, ity, 6), ok);
            }
            if !ok? {
                return Ok(None);
            }
            let lam = self.mk_lambda_eta_pub(&xs, val)?;
            let body_i = self.instantiate_mvars(body);
            if !self.st.has_mvar(body_i) {
                if !self.is_assigned(m) {
                    self.assign(m, lam);
                }
            } else if !self.is_def_eq(mvar, lam)? {
                return Ok(None);
            }
            Ok(Some(subgoals))
        })();
        self.lctx = saved;
        r
    }
    fn consume(&mut self, s: &mut Search, mut cn: CNode) -> R<()> {
        self.goto(&s.base, &cn.snap);
        cn.subgoals.retain(|&g| match self.st.get(g) {
            E::MVar(m) => !self.is_assigned(m),
            _ => true,
        });
        let Some(&g) = cn.subgoals.first() else {
            return self.add_answer(s, cn);
        };
        let E::MVar(gm) = self.st.get(g) else { unreachable!() };
        let gt = self.mvars[gm as usize].ty;
        let key = self.table_key(gt);
        if let Some(entry) = s.table.get_mut(&key) {
            for a in entry.answers.clone() {
                s.rstack.push((cn.clone(), a));
            }
            entry.waiters.push(Waiter::Consumer(cn));
            return Ok(());
        }
        if let Some((ty2, transformer)) = self.remove_unused_arguments(g)? {
            let key2 = self.table_key(ty2);
            if let Some(entry) = s.table.get(&key2) {
                let answers: Vec<Rc<Answer>> = entry.answers.clone();
                let mut transformed = Vec::new();
                for a in answers {
                    let v = self.instantiate_mvars(a.res.expr);
                    let tr = self.st.beta(transformer, &[v]);
                    let ty = self.infer(tr)?;
                    transformed.push(Rc::new(Answer { res: Cached { expr: tr, num_mvars: a.res.num_mvars, lparams: a.res.lparams.clone() }, ty, size: a.size }));
                }
                for a in transformed {
                    s.rstack.push((cn.clone(), a));
                }
                s.table.get_mut(&key2).unwrap().waiters.push(Waiter::Consumer(cn));
                return Ok(());
            }
            let lctx = self.mvars[gm as usize].lctx;
            let g2 = self.new_mvar_in(ty2, lctx, MKind::Natural, Name::ANON);
            let snap = self.snapshot(&s.base);
            let mut subgoals = vec![g2];
            subgoals.extend(cn.subgoals.iter().copied());
            let cn2 = CNode { mvar: cn.mvar, key: cn.key, snap: snap.clone(), subgoals, size: cn.size };
            return self.new_subgoal(s, snap, key2, g2, Waiter::Consumer(cn2));
        }
        let snap = cn.snap.clone();
        self.new_subgoal(s, snap, key, g, Waiter::Consumer(cn))
    }
    fn add_answer(&mut self, s: &mut Search, cn: CNode) -> R<()> {
        if cn.size >= MAX_RESULT_SIZE {
            return Ok(());
        }
        self.goto(&s.base, &cn.snap);
        let v = self.instantiate_mvars(cn.mvar);
        let res = self.abstract_mvars(v)?;
        let ty = self.infer(res.expr)?;
        let ans = Rc::new(Answer { res, ty, size: cn.size + 1 });
        let Some(entry) = s.table.get_mut(&cn.key) else { return Ok(()) };
        if entry.answers.iter().any(|a| a.ty == ans.ty) {
            return Ok(());
        }
        entry.answers.push(ans.clone());
        let n = entry.waiters.len();
        for i in 0..n {
            match &entry.waiters[i] {
                Waiter::Root => {
                    if ans.res.num_mvars == 0 {
                        s.result = Some(ans.res.clone());
                    }
                }
                Waiter::Consumer(c) => s.rstack.push((c.clone(), ans.clone())),
            }
        }
        Ok(())
    }
    fn tc_resume(&mut self, s: &mut Search, cn: CNode, ans: Rc<Answer>) -> R<()> {
        let g = cn.subgoals[0];
        self.goto(&s.base, &cn.snap);
        let E::MVar(gm) = self.st.get(g) else { unreachable!() };
        let saved = self.lctx;
        self.lctx = self.mvars[gm as usize].lctx;
        let val = self.open_abstract(&ans.res);
        self.lctx = saved;
        if !self.is_def_eq(g, val)? {
            return Ok(());
        }
        let snap = self.snapshot(&s.base);
        let rest = cn.subgoals[1..].to_vec();
        self.consume(s, CNode { mvar: cn.mvar, key: cn.key, snap, subgoals: rest, size: cn.size + ans.size })
    }
    /// Lean's `synthPending`: try to synthesize the instance metavariable `m` now.
    pub fn synth_pending(&mut self, m: u32) -> R<bool> {
        let d = &self.mvars[m as usize];
        if d.kind == MKind::SyntheticOpaque || self.is_assigned(m) {
            return Ok(false);
        }
        let ty = d.ty;
        let lctx = d.lctx;
        if self.is_class(ty).is_none() {
            return Ok(false);
        }
        if self.synth.pending_depth > self.opts.max_synth_pending_depth {
            return Ok(false);
        }
        self.synth.pending_depth += 1;
        let saved = self.lctx;
        self.lctx = lctx;
        let r = self.synth_instance(ty);
        self.lctx = saved;
        self.synth.pending_depth -= 1;
        match r {
            Ok(Some(v)) => {
                if self.is_assigned(m) {
                    return Ok(false);
                }
                self.assign(m, v);
                Ok(true)
            }
            Ok(None) | Err(Ex::Stuck) => Ok(false),
            Err(e) => Err(e),
        }
    }
}
