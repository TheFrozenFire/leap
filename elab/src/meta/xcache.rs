//! Instance answers reused across declarations. Lean caches `synthInstance?` per declaration, keyed by the
//! goal and the local instances; across declarations the same problem comes back with other free variables
//! and metavariables. Here a problem is keyed by its goal and local instances with free variables and
//! metavariables numbered by first occurrence, the types and values of those variables, the instance scope,
//! the options that change unification, and the synthPending depth. Keys and answers are serialized, since
//! a declaration's terms are discarded after it.
//!
//! A declaration must not see its target, which is hidden. An answer is stored with the constants the
//! declaration that found it had looked up (by then or later, with all their prefixes), which include all its
//! search consulted directly or through the declaration's own caches, and a declaration whose target is among
//! them does not read it: a search elsewhere depends on an instance only by trying it, which looks it up. A
//! search that tried to look up its own declaration's target is not stored, nor one that had a hidden instance
//! among its candidates, which elsewhere it would have had. Nor is a search that started others inside it
//! (`synthPending` while unifying): those read and filled the declaration's own cache, whose answers Lean reuses
//! for later goals equal up to binder names, binder names included, which an answer replayed elsewhere would skip.
//!
//! The key assumes a fixed environment, as in the benchmark, where every declaration is elaborated against the
//! same snapshot. Where the environment grows, as when a file declares instances or changes reducibility,
//! entries must be keyed by, or cleared on, every change to the instances and the reducibility of constants.
use super::Meta;
use super::synth::Cached;
use crate::expr::{BI, E, Expr};
use crate::level::{LNode, Level};
use crate::name::Name;
use rustc_hash::FxHashMap;
use std::rc::Rc;

#[derive(Default)]
pub struct XCache {
    map: FxHashMap<Vec<u32>, (Option<XAnswer>, super::Found)>,
    /// The hidden target last checked, and whether it is an instance or a prefix of one.
    hidden_inst: Option<(Name, bool)>,
    /// The instances' names and all their prefixes.
    inst_prefixes: crate::shared::Shared<rustc_hash::FxHashSet<Name>>,
    /// The serialized local instances of the contexts met in this declaration (see `xkey`).
    inst_blocks: FxHashMap<Vec<u32>, Rc<InstBlock>>,
    /// The declaration `inst_blocks` belong to, by its set of looked-up constants.
    blocks_of: super::Found,
    /// The namespaces that have scoped instances.
    scoped: crate::shared::Shared<rustc_hash::FxHashSet<Name>>,
    pub hits: u64,
    pub stores: u64,
    /// Answers not read because the declaration that found them looked up the hidden target.
    pub refused: u64,
}

type InstBlock = (Vec<u32>, Vec<(bool, u32)>, Vec<u32>);

impl XCache {
    /// Whether namespace `ns` has scoped instances.
    pub(super) fn has_scoped(&self, ns: &Name) -> bool {
        self.scoped.contains(ns)
    }
    /// Drop the answers kept for later declarations.
    pub fn clear_answers(&mut self) {
        self.map.clear();
    }
}

#[derive(Clone)]
struct XAnswer {
    expr: Vec<u32>,
    num_mvars: u32,
    lparams: Vec<Name>,
}

/// A problem's key, and its variables in key order: free variables and metavariables (`true` for free
/// variables), and universe metavariables.
pub struct XKey {
    toks: Vec<u32>,
    vars: Vec<(bool, u32)>,
    lvars: Vec<u32>,
}

const TC_FVAR_BASE: u32 = 0xF000_0000;

/// The most tokens a key has: a larger problem's answer is not shared across declarations.
const MAX_KEY_TOKENS: usize = 1 << 20;

impl Meta {
    /// The indexes of the environment's instances that sharing across declarations consults; built with the
    /// environment, as they depend only on it.
    pub fn prepare_instance_indexes(&mut self) {
        let registered = self.info.instances.len() - self.local.local_count;
        for i in self.local.base..registered {
            let i = &self.info.instances[i];
            let mut n = i.name;
            while n != Name::ANON && !self.xcache.inst_prefixes.contains(&n) {
                self.xcache.inst_prefixes.insert(n);
                n = self.st.names.prefix(n);
            }
            if let Some(ns) = i.scope && !self.xcache.scoped.contains(&ns) { self.xcache.scoped.insert(ns); }
        }
        self.prepare_instance_lparams();
        self.prepare_local_instances(registered);
    }

    /// Count `n` and its prefixes among the instances' names, for a local instance.
    pub(super) fn note_instance_name(&mut self, n: Name) {
        let mut n = n;
        while n != Name::ANON && !self.xcache.inst_prefixes.contains(&n) {
            self.xcache.inst_prefixes.insert(n);
            n = self.st.names.prefix(n);
        }
        self.xcache.hidden_inst = None;
    }

    /// Starts a computation whose result may be shared with later declarations (see `shared_end`).
    pub fn shared_begin(&mut self) -> bool {
        self.searching += 1;
        self.searched_hidden.replace(false)
    }
    /// Ends the computation `shared_begin` started, given its mark: the constants this declaration has looked
    /// up, by then or later, under which the result may be shared, or `None` when it tried to look up the hidden
    /// target.
    pub fn shared_end(&mut self, outer: bool) -> Option<super::Found> {
        self.searching -= 1;
        let hidden = self.searched_hidden.replace(outer || self.searched_hidden.get());
        (!hidden).then(|| self.found.clone())
    }
    /// Whether a result shared under `found` may be used in this declaration: no hidden constant is among them,
    /// and the declaration that stored it did not read an auxiliary declaration of its own.
    pub fn shared_readable(&self, found: &super::Found) -> bool {
        !found.borrow().aux && self.shared_readable_without_aux(found)
    }
    /// [`Meta::shared_readable`] for a result whose computation read no auxiliary declaration of the declaration that
    /// made it (`shared_end` gives none for one that did), so that one it read later does not matter.
    pub fn shared_readable_without_aux(&self, found: &super::Found) -> bool {
        let f = found.borrow();
        !self.hidden_names().any(|h| f.contains(h))
            && (!self.branch_viewing || !self.branch_view.keys().any(|&n| f.contains(n)))
    }

    /// Whether a hidden constant is an instance or a prefix of one, so that it may hide instances.
    pub(crate) fn hidden_may_be_instance(&mut self) -> bool {
        let Some(h) = self.hidden else { return false };
        if let Some((n, inst)) = self.xcache.hidden_inst
            && n == h
        {
            return inst;
        }
        let inst = self.hidden_names().any(|h| self.xcache.inst_prefixes.contains(&h));
        self.xcache.hidden_inst = Some((h, inst));
        inst
    }

    pub(crate) fn xkey(&mut self, key_ty: Expr, insts: &[u32]) -> Option<XKey> {
        // The local instances and the variables they mention, the same for every problem in this context, then
        // the goal and the variables it adds.
        if !Rc::ptr_eq(&self.xcache.blocks_of, &self.found) {
            self.xcache.inst_blocks.clear();
            self.xcache.blocks_of = self.found.clone();
        }
        let (mut toks, mut vars, mut lvars) = match self.xcache.inst_blocks.get(insts) {
            Some(b) => (b.0.clone(), b.1.clone(), b.2.clone()),
            None => {
                let mut toks = Vec::with_capacity(64);
                let mut vars: Vec<(bool, u32)> = insts.iter().map(|&x| (true, x)).collect();
                let mut lvars: Vec<u32> = Vec::new();
                self.ser_vars(0, &mut toks, &mut vars, &mut lvars)?;
                // Types with metavariables may change; others are fixed for the declaration.
                if lvars.is_empty() && vars.iter().all(|v| v.0) {
                    self.xcache.inst_blocks.insert(insts.to_vec(), Rc::new((toks.clone(), vars.clone(), lvars.clone())));
                }
                (toks, vars, lvars)
            }
        };
        toks.push(u32::MAX - 2);
        let from = vars.len();
        self.ser(key_ty, &mut toks, &mut vars, &mut lvars)?;
        self.ser_vars(from, &mut toks, &mut vars, &mut lvars)?;
        toks.push(u32::MAX);
        for &u in &lvars {
            toks.push(self.depth.saturating_sub(self.lmvars[u as usize].depth));
        }
        // Level normalization orders metavariables by creation order. A goal renamed by first
        // occurrence can reuse an answer only when the renaming also preserves that order.
        if lvars.len() > 1 {
            let mut order: smallvec::SmallVec<[u32; 4]> = (0..lvars.len() as u32).collect();
            order.sort_unstable_by_key(|&i| lvars[i as usize]);
            toks.extend(order);
        }
        toks.push(u32::MAX - 1);
        toks.push(self.synth.pending_depth);
        // Whether synthPending may nest further depends on the option as well as the depth.
        toks.push(self.opts.max_synth_pending_depth as u32);
        toks.push(self.cfg.bits());
        toks.push(self.opts.synth_options_key() as u32);
        // Of the open namespaces only those with scoped instances change answers.
        let scoped = &self.xcache.scoped;
        let mut active: Vec<u32> = self.active_ns.iter().filter(|n| scoped.contains(n)).map(|n| n.0).collect();
        active.sort();
        toks.push(active.len() as u32);
        toks.extend(active);
        toks.push(self.local_insts.len() as u32);
        for &(n, prio) in &self.local_insts {
            toks.extend([n.0, prio]);
        }
        toks.push(self.erased_insts.len() as u32);
        toks.extend(self.erased_insts.iter().map(|n| n.0));
        toks.push(self.public_scope() as u32);
        Some(XKey { toks, vars, lvars })
    }

    /// The types (and values, kinds and depths) of the variables from `vars[from]` on, adding the variables
    /// they mention.
    fn ser_vars(&mut self, from: usize, toks: &mut Vec<u32>, vars: &mut Vec<(bool, u32)>, lvars: &mut Vec<u32>) -> Option<()> {
        let mut k = from;
        while k < vars.len() {
            let (fv, i) = vars[k];
            toks.push(u32::MAX);
            if fv {
                let d = &self.fvars[i as usize];
                let (ty, val, bi) = (d.ty, d.val, d.bi);
                let ty = self.instantiate_mvars(ty);
                let val = val.map(|v| self.instantiate_mvars(v));
                toks.push(bi_code(bi));
                self.ser(ty, toks, vars, lvars)?;
                if let Some(v) = val {
                    self.ser(v, toks, vars, lvars)?;
                }
            } else {
                let d = &self.mvars[i as usize];
                let (ty, kind, depth) = (d.ty, d.kind, d.depth);
                let ty = self.instantiate_mvars(ty);
                toks.push(kind as u32);
                toks.push(self.depth.saturating_sub(depth));
                if self.assignment(i).is_some() || self.dassign.contains_key(&i) {
                    return None;
                }
                self.ser(ty, toks, vars, lvars)?;
            }
            k += 1;
        }
        Some(())
    }

    pub(crate) fn xcache_get(&mut self, k: &XKey) -> Option<Option<Cached>> {
        let (a, found) = self.xcache.map.get(&k.toks)?;
        if !self.shared_readable(found) {
            self.xcache.refused += 1;
            return None;
        }
        let a = a.clone();
        self.xcache.hits += 1;
        Some(a.map(|a| {
            let mut p = 0;
            let expr = self.deser(&a.expr, &mut p, &k.vars, &k.lvars);
            Cached { expr, num_mvars: a.num_mvars, lparams: a.lparams }
        }))
    }

    pub(crate) fn xcache_put(&mut self, k: XKey, v: &Option<Cached>) {
        let a = match v {
            None => None,
            Some(c) => {
                // An answer mentioning a metavariable of the problem depends on how it is solved.
                if self.st.has_mvar(c.expr) {
                    return;
                }
                let mut toks = Vec::with_capacity(64);
                let mut vars = k.vars.clone();
                let mut lvars = k.lvars.clone();
                let (n, ln) = (vars.len(), lvars.len());
                // An answer mentioning variables the key does not determine is not reused.
                if self.ser(c.expr, &mut toks, &mut vars, &mut lvars).is_none() || vars.len() > n || lvars.len() > ln {
                    return;
                }
                Some(XAnswer { expr: toks, num_mvars: c.num_mvars, lparams: c.lparams.clone() })
            }
        };
        self.xcache.stores += 1;
        let found = self.found.clone();
        self.xcache.map.insert(k.toks, (a, found));
    }

    /// `e` as tokens, with variables numbered by first occurrence in `vars`, and terms made before the
    /// declarations by their ids; `None` for universe metavariables, and strings and large literals of the
    /// declaration.
    pub(super) fn ser(&mut self, e: Expr, out: &mut Vec<u32>, vars: &mut Vec<(bool, u32)>, lvars: &mut Vec<u32>) -> Option<()> {
        // A key written as a tree can be exponentially larger than its term (shared subterms, such as the let values
        // of a well-founded definition's unfolding, are written each time): past this size the problem is not
        // shared.
        if out.len() > MAX_KEY_TOKENS {
            return None;
        }
        let var = |fv: bool, i: u32, vars: &mut Vec<(bool, u32)>| match vars.iter().position(|&v| v == (fv, i)) {
            Some(k) => k as u32,
            None => {
                vars.push((fv, i));
                vars.len() as u32 - 1
            }
        };
        // A term made before the declarations is the only term of its shape, as the store is hash-consed. A
        // persisted term is written by its shape, which it had before it was persisted.
        if self.st.ex.is_before_checkpoint(e) && !self.st.ex.has_fvar(e) && !self.st.ex.has_any_mvar(e) {
            out.extend([14, e.0]);
            return Some(());
        }
        match self.st.get(e) {
            E::BVar(i) => out.extend([0, i]),
            E::FVar(i) if i >= TC_FVAR_BASE - 1 => out.extend([13, i]),
            E::FVar(i) => {
                let k = var(true, i, vars);
                out.extend([1, k]);
            }
            E::MVar(i) => {
                let k = var(false, i, vars);
                out.extend([2, k]);
            }
            E::Sort(l) => {
                out.push(3);
                self.ser_level(l, out, lvars)?;
            }
            E::Const(n, us) => {
                let k = self.st.lv.list_get(us).len();
                out.extend([4, n.0, k as u32]);
                for i in 0..k {
                    let l = self.st.lv.list_get(us)[i];
                    self.ser_level(l, out, lvars)?;
                }
            }
            E::App(f, a) => {
                out.push(5);
                self.ser(f, out, vars, lvars)?;
                self.ser(a, out, vars, lvars)?;
            }
            E::Lam(x, bi, t, b) | E::Pi(x, bi, t, b) => {
                out.extend([if matches!(self.st.get(e), E::Lam(..)) { 6 } else { 7 }, x.0, bi_code(bi)]);
                self.ser(t, out, vars, lvars)?;
                self.ser(b, out, vars, lvars)?;
            }
            E::Let(x, t, v, b, nd) => {
                out.extend([8, x.0, nd as u32]);
                self.ser(t, out, vars, lvars)?;
                self.ser(v, out, vars, lvars)?;
                self.ser(b, out, vars, lvars)?;
            }
            E::Nat(k) => out.extend([9, k as u32, (k >> 32) as u32]),
            E::Proj(s, i, x) => {
                out.extend([12, s.0, i.small()?]);
                self.ser(x, out, vars, lvars)?;
            }
            E::BigNat(_) | E::Str(_) | E::MData(..) => return None,
        }
        Some(())
    }
    fn ser_level(&mut self, l: Level, out: &mut Vec<u32>, lvars: &mut Vec<u32>) -> Option<()> {
        let l = self.instantiate_level(l);
        self.ser_level_go(l, out, lvars);
        Some(())
    }
    fn ser_level_go(&self, l: Level, out: &mut Vec<u32>, lvars: &mut Vec<u32>) {
        match self.st.lv.get(l) {
            LNode::Zero => out.push(0),
            LNode::Succ(a) => {
                out.push(1);
                self.ser_level_go(a, out, lvars);
            }
            LNode::Max(a, b) | LNode::IMax(a, b) => {
                out.push(if matches!(self.st.lv.get(l), LNode::Max(..)) { 2 } else { 3 });
                self.ser_level_go(a, out, lvars);
                self.ser_level_go(b, out, lvars);
            }
            LNode::Param(n) => out.extend([4, n.0]),
            LNode::MVar(i) => {
                let k = match lvars.iter().position(|&u| u == i) {
                    Some(k) => k,
                    None => {
                        lvars.push(i);
                        lvars.len() - 1
                    }
                };
                out.extend([5, k as u32]);
            }
        }
    }

    fn deser(&mut self, t: &[u32], p: &mut usize, vars: &[(bool, u32)], lvars: &[u32]) -> Expr {
        let tag = t[*p];
        *p += 1;
        let next = |p: &mut usize| {
            let x = t[*p];
            *p += 1;
            x
        };
        match tag {
            0 => {
                let i = next(p);
                self.st.bvar(i)
            }
            1 | 2 => {
                let (fv, i) = vars[next(p) as usize];
                if fv { self.st.fvar(i) } else { self.st.mvar(i) }
            }
            13 => {
                let i = next(p);
                self.st.fvar(i)
            }
            14 => Expr(next(p)),
            3 => {
                let l = self.deser_level(t, p, lvars);
                self.st.sort(l)
            }
            4 => {
                let n = Name(next(p));
                let k = next(p) as usize;
                let ls: Vec<Level> = (0..k).map(|_| self.deser_level(t, p, lvars)).collect();
                self.st.cnst(n, &ls)
            }
            5 => {
                let f = self.deser(t, p, vars, lvars);
                let a = self.deser(t, p, vars, lvars);
                self.st.app(f, a)
            }
            6 | 7 => {
                let x = Name(next(p));
                let bi = BI::of_code(next(p) as u8);
                let ty = self.deser(t, p, vars, lvars);
                let b = self.deser(t, p, vars, lvars);
                if tag == 6 { self.st.lam(x, bi, ty, b) } else { self.st.pi(x, bi, ty, b) }
            }
            8 => {
                let x = Name(next(p));
                let nd = next(p) != 0;
                let ty = self.deser(t, p, vars, lvars);
                let v = self.deser(t, p, vars, lvars);
                let b = self.deser(t, p, vars, lvars);
                self.st.mk(E::Let(x, ty, v, b, nd))
            }
            9 => {
                let lo = next(p) as u64;
                let hi = next(p) as u64;
                self.st.nat_lit(lo | hi << 32)
            }
            12 => {
                let s = Name(next(p));
                let i = next(p);
                let x = self.deser(t, p, vars, lvars);
                self.st.proj(s, i, x)
            }
            _ => unreachable!("instance cache: bad token"),
        }
    }
    fn deser_level(&mut self, t: &[u32], p: &mut usize, lvars: &[u32]) -> Level {
        let tag = t[*p];
        *p += 1;
        match tag {
            0 => Level(0),
            1 => {
                let a = self.deser_level(t, p, lvars);
                self.st.lv.succ(a)
            }
            2 | 3 => {
                let a = self.deser_level(t, p, lvars);
                let b = self.deser_level(t, p, lvars);
                if tag == 2 { self.st.lv.max_raw(a, b) } else { self.st.lv.imax_raw(a, b) }
            }
            4 => {
                let n = Name(t[*p]);
                *p += 1;
                self.st.lv.param(n)
            }
            _ => {
                let u = lvars[t[*p] as usize];
                *p += 1;
                self.st.lv.mvar(u)
            }
        }
    }
}

fn bi_code(bi: BI) -> u32 {
    bi.code() as u32
}

impl XCache {
    pub(super) fn environment(&self) -> Self {
        Self { inst_prefixes: self.inst_prefixes.clone(), scoped: self.scoped.clone(), ..Self::default() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Store};

    #[test]
    fn instance_cache_key_preserves_relative_universe_order() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let class = m.n("Class");
        let u = m.new_lmvar();
        let v = m.new_lmvar();
        let forward = m.st.cnst(class, &[u, v]);
        let reversed = m.st.cnst(class, &[v, u]);
        let u = m.new_lmvar();
        let v = m.new_lmvar();
        let fresh = m.st.cnst(class, &[u, v]);

        let forward = m.xkey(forward, &[]).unwrap();
        let reversed = m.xkey(reversed, &[]).unwrap();
        let fresh = m.xkey(fresh, &[]).unwrap();
        assert_ne!(forward.toks, reversed.toks);
        assert_eq!(forward.toks, fresh.toks);
    }

    #[test]
    fn instance_cache_answer_preserves_universe_nodes() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let class = m.n("Class");
        let instance = m.n("instance");
        let name = m.n("u");
        let u = m.st.lv.param(name);
        let one = m.st.lv.one();
        let succ_u = m.st.lv.succ(u);
        let max = m.st.lv.max_raw(one, succ_u);
        let imax = m.st.lv.imax_raw(one, succ_u);
        let goal = m.st.cnst(class, &[u]);
        let expr = m.st.cnst(instance, &[max, imax]);

        let key = m.xkey(goal, &[]).unwrap();
        m.xcache_put(key, &Some(Cached { expr, num_mvars: 0, lparams: Vec::new() }));
        let key = m.xkey(goal, &[]).unwrap();

        assert_eq!(m.xcache_get(&key).flatten().unwrap().expr, expr);
    }
}
