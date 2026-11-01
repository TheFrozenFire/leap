use crate::arena::{Arena, Interner};
use num_bigint::BigUint;
use rustc_hash::FxHashMap;
use std::sync::Arc;

pub type Expr = u32;
pub type Level = u32;
pub type Name = u32;

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub enum Univ {
    Zero,
    Param(Name),
    Succ(Level),
    Max(Level, Level),
    IMax(Level, Level),
}
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub enum Node {
    Bound(u32),
    Free(u32),
    Sort(Level),
    Const(Name, Arc<[Level]>),
    App(Expr, Expr),
    Lam(Expr, Expr),
    Pi(Expr, Expr),
    Let(Expr, Expr, Expr),
    Proj(Name, u32, Expr),
    Nat(BigUint),
    Str(Arc<str>),
}
#[derive(Default)]
pub struct Terms {
    pub nodes: Arena<Node>,
    pub levels: Arena<Univ>,
    node_map: Interner<Node>,
    level_map: Interner<Univ>,
    pub loose: Arena<u32>,
    free: Arena<u32>,
    polymorphic: Arena<bool>,
    abstract_cache: FxHashMap<(Expr, u32, u32), Expr>,
    subst_cache: FxHashMap<(Expr, Expr, u32), Expr>,
}
impl Terms {
    pub fn new() -> Self {
        let mut s = Self::default();
        s.level(Univ::Zero);
        s
    }
    pub fn has_free(&self, e: Expr) -> bool {
        self.free[e as usize] > 0
    }
    pub fn fork(&self) -> Self {
        Self {
            nodes: self.nodes.fork(),
            levels: self.levels.fork(),
            node_map: self.node_map.fork(),
            level_map: self.level_map.fork(),
            loose: self.loose.fork(),
            free: self.free.fork(),
            polymorphic: self.polymorphic.fork(),
            abstract_cache: FxHashMap::default(),
            subst_cache: FxHashMap::default(),
        }
    }
    pub fn checkpoint(&self) -> (usize, usize) {
        (self.nodes.len(), self.levels.len())
    }
    pub fn rewind(&mut self, (nodes, levels): (usize, usize)) {
        self.subst_cache.clear();
        self.abstract_cache.clear();
        for n in self.nodes.drain_from(nodes) {
            self.node_map.remove(&n);
        }
        self.loose.truncate(nodes);
        self.free.truncate(nodes);
        self.polymorphic.truncate(nodes);
        for l in self.levels.drain_from(levels) {
            self.level_map.remove(&l);
        }
    }
    pub fn node(&mut self, n: Node) -> Expr {
        if let Some(&id) = self.node_map.get(&n) {
            return id;
        }
        let l = match &n {
            Node::Bound(i) => i.saturating_add(1),
            Node::App(a, b) => self.loose[*a as usize].max(self.loose[*b as usize]),
            Node::Pi(a, b) | Node::Lam(a, b) => {
                self.loose[*a as usize].max(self.loose[*b as usize].saturating_sub(1))
            }
            Node::Let(a, b, c) => self.loose[*a as usize]
                .max(self.loose[*b as usize])
                .max(self.loose[*c as usize].saturating_sub(1)),
            Node::Proj(_, _, a) => self.loose[*a as usize],
            _ => 0,
        };
        let free = match &n {
            Node::Free(i) => i + 1,
            Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                self.free[*a as usize].max(self.free[*b as usize])
            }
            Node::Let(a, b, c) => self.free[*a as usize]
                .max(self.free[*b as usize])
                .max(self.free[*c as usize]),
            Node::Proj(_, _, a) => self.free[*a as usize],
            _ => 0,
        };
        fn has_param(t: &Terms, l: Level) -> bool {
            match t.levels[l as usize] {
                Univ::Zero => false,
                Univ::Param(_) => true,
                Univ::Succ(a) => has_param(t, a),
                Univ::Max(a, b) | Univ::IMax(a, b) => has_param(t, a) || has_param(t, b),
            }
        }
        let poly = match &n {
            Node::Sort(l) => has_param(self, *l),
            Node::Const(_, us) => us.iter().any(|&l| has_param(self, l)),
            Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                self.polymorphic[*a as usize] || self.polymorphic[*b as usize]
            }
            Node::Let(a, b, c) => {
                self.polymorphic[*a as usize]
                    || self.polymorphic[*b as usize]
                    || self.polymorphic[*c as usize]
            }
            Node::Proj(_, _, a) => self.polymorphic[*a as usize],
            _ => false,
        };
        let id = self.nodes.len() as Expr;
        self.nodes.push(n.clone());
        self.loose.push(l);
        self.free.push(free);
        self.polymorphic.push(poly);
        self.node_map.insert(n, id);
        id
    }
    pub fn level(&mut self, n: Univ) -> Level {
        if let Some(&id) = self.level_map.get(&n) {
            return id;
        }
        let id = self.levels.len() as Level;
        self.levels.push(n.clone());
        self.level_map.insert(n, id);
        id
    }
    pub fn succ(&mut self, a: Level) -> Level {
        self.level(Univ::Succ(a))
    }
    pub fn max(&mut self, a: Level, b: Level) -> Level {
        if a == 0 || a == b {
            return b;
        }
        if b == 0 {
            return a;
        }
        self.level(Univ::Max(a, b))
    }
    pub fn imax(&mut self, a: Level, b: Level) -> Level {
        if b == 0 {
            return 0;
        }
        if a == 0 || a == b {
            return b;
        }
        if self.positive(b) {
            return self.max(a, b);
        }
        self.level(Univ::IMax(a, b))
    }
    pub fn positive(&self, a: Level) -> bool {
        match self.levels[a as usize] {
            Univ::Succ(_) => true,
            Univ::Max(a, b) => self.positive(a) || self.positive(b),
            Univ::IMax(_, b) => self.positive(b),
            _ => false,
        }
    }
    pub fn app(&mut self, f: Expr, a: Expr) -> Expr {
        self.node(Node::App(f, a))
    }
    pub fn apps(&mut self, mut f: Expr, args: &[Expr]) -> Expr {
        for &a in args {
            f = self.app(f, a);
        }
        f
    }
    pub fn spine(&self, mut e: Expr) -> (Expr, Vec<Expr>) {
        let mut args = Vec::new();
        while let Node::App(f, a) = self.nodes[e as usize] {
            args.push(a);
            e = f;
        }
        args.reverse();
        (e, args)
    }
    pub fn constant(&mut self, n: Name, us: &[Level]) -> Expr {
        self.node(Node::Const(n, us.into()))
    }
    pub fn subst(&mut self, e: Expr, val: Expr) -> Expr {
        self.subst_at(e, val, 0)
    }
    /// Simultaneous instantiation avoids copying a binder body once per argument.
    pub fn subst_many(&mut self, e: Expr, values: &[Expr]) -> Expr {
        fn go(
            t: &mut Terms,
            e: Expr,
            values: &[Expr],
            depth: u32,
            cache: &mut FxHashMap<(Expr, u32), Expr>,
        ) -> Expr {
            if t.loose[e as usize] <= depth {
                return e;
            }
            if let Some(&r) = cache.get(&(e, depth)) {
                return r;
            }
            let n = match t.nodes[e as usize].clone() {
                Node::Bound(i) => {
                    let i = i - depth;
                    if (i as usize) < values.len() {
                        return t.shift(values[values.len() - 1 - i as usize], 0, depth);
                    }
                    Node::Bound(i + depth - values.len() as u32)
                }
                Node::App(a, b) => Node::App(
                    go(t, a, values, depth, cache),
                    go(t, b, values, depth, cache),
                ),
                Node::Lam(a, b) => Node::Lam(
                    go(t, a, values, depth, cache),
                    go(t, b, values, depth + 1, cache),
                ),
                Node::Pi(a, b) => Node::Pi(
                    go(t, a, values, depth, cache),
                    go(t, b, values, depth + 1, cache),
                ),
                Node::Let(a, b, c) => Node::Let(
                    go(t, a, values, depth, cache),
                    go(t, b, values, depth, cache),
                    go(t, c, values, depth + 1, cache),
                ),
                Node::Proj(n, i, a) => Node::Proj(n, i, go(t, a, values, depth, cache)),
                n => n,
            };
            let r = t.node(n);
            cache.insert((e, depth), r);
            r
        }
        if values.len() == 1 {
            return self.subst(e, values[0]);
        }
        go(self, e, values, 0, &mut FxHashMap::default())
    }
    fn subst_at(&mut self, e: Expr, val: Expr, depth: u32) -> Expr {
        if self.loose[e as usize] <= depth {
            return e;
        }
        if let Some(&r) = self.subst_cache.get(&(e, val, depth)) {
            return r;
        }
        let n = match self.nodes[e as usize].clone() {
            Node::Bound(i) if i == depth => return self.shift(val, 0, depth),
            Node::Bound(i) => Node::Bound(i - 1),
            Node::App(a, b) => {
                Node::App(self.subst_at(a, val, depth), self.subst_at(b, val, depth))
            }
            Node::Pi(a, b) => Node::Pi(
                self.subst_at(a, val, depth),
                self.subst_at(b, val, depth + 1),
            ),
            Node::Lam(a, b) => Node::Lam(
                self.subst_at(a, val, depth),
                self.subst_at(b, val, depth + 1),
            ),
            Node::Let(a, b, c) => Node::Let(
                self.subst_at(a, val, depth),
                self.subst_at(b, val, depth),
                self.subst_at(c, val, depth + 1),
            ),
            Node::Proj(n, i, a) => Node::Proj(n, i, self.subst_at(a, val, depth)),
            n => n,
        };
        let r = self.node(n);
        if self.subst_cache.len() > 1_000_000 {
            self.subst_cache.clear();
        }
        self.subst_cache.insert((e, val, depth), r);
        r
    }
    fn shift(&mut self, e: Expr, cutoff: u32, amount: u32) -> Expr {
        if amount == 0 || self.loose[e as usize] <= cutoff {
            return e;
        }
        let n = match self.nodes[e as usize].clone() {
            Node::Bound(i) => Node::Bound(i + amount),
            Node::App(a, b) => {
                Node::App(self.shift(a, cutoff, amount), self.shift(b, cutoff, amount))
            }
            Node::Pi(a, b) => Node::Pi(
                self.shift(a, cutoff, amount),
                self.shift(b, cutoff + 1, amount),
            ),
            Node::Lam(a, b) => Node::Lam(
                self.shift(a, cutoff, amount),
                self.shift(b, cutoff + 1, amount),
            ),
            Node::Let(a, b, c) => Node::Let(
                self.shift(a, cutoff, amount),
                self.shift(b, cutoff, amount),
                self.shift(c, cutoff + 1, amount),
            ),
            Node::Proj(n, i, a) => Node::Proj(n, i, self.shift(a, cutoff, amount)),
            n => n,
        };
        self.node(n)
    }
    pub fn abstract_free(&mut self, e: Expr, var: u32, depth: u32) -> Expr {
        if self.free[e as usize] <= var {
            return e;
        }
        if let Some(&r) = self.abstract_cache.get(&(e, var, depth)) {
            return r;
        }
        let n = match self.nodes[e as usize].clone() {
            Node::Free(i) if i == var => Node::Bound(depth),
            Node::App(a, b) => Node::App(
                self.abstract_free(a, var, depth),
                self.abstract_free(b, var, depth),
            ),
            Node::Pi(a, b) => Node::Pi(
                self.abstract_free(a, var, depth),
                self.abstract_free(b, var, depth + 1),
            ),
            Node::Lam(a, b) => Node::Lam(
                self.abstract_free(a, var, depth),
                self.abstract_free(b, var, depth + 1),
            ),
            Node::Let(a, b, c) => Node::Let(
                self.abstract_free(a, var, depth),
                self.abstract_free(b, var, depth),
                self.abstract_free(c, var, depth + 1),
            ),
            Node::Proj(n, i, a) => Node::Proj(n, i, self.abstract_free(a, var, depth)),
            n => n,
        };
        let r = self.node(n);
        self.abstract_cache.insert((e, var, depth), r);
        r
    }
    pub fn instantiate_levels(&mut self, e: Expr, ps: &[Name], us: &[Level]) -> Expr {
        fn go(
            t: &mut Terms,
            e: Expr,
            ps: &[Name],
            us: &[Level],
            cache: &mut FxHashMap<Expr, Expr>,
        ) -> Expr {
            if !t.polymorphic[e as usize] {
                return e;
            }
            if let Some(&r) = cache.get(&e) {
                return r;
            }
            let n = match t.nodes[e as usize].clone() {
                Node::Sort(l) => Node::Sort(t.subst_level(l, ps, us)),
                Node::Const(n, ls) => {
                    Node::Const(n, ls.iter().map(|&l| t.subst_level(l, ps, us)).collect())
                }
                Node::App(a, b) => Node::App(go(t, a, ps, us, cache), go(t, b, ps, us, cache)),
                Node::Pi(a, b) => Node::Pi(go(t, a, ps, us, cache), go(t, b, ps, us, cache)),
                Node::Lam(a, b) => Node::Lam(go(t, a, ps, us, cache), go(t, b, ps, us, cache)),
                Node::Let(a, b, c) => Node::Let(
                    go(t, a, ps, us, cache),
                    go(t, b, ps, us, cache),
                    go(t, c, ps, us, cache),
                ),
                Node::Proj(n, i, a) => Node::Proj(n, i, go(t, a, ps, us, cache)),
                n => n,
            };
            let r = t.node(n);
            cache.insert(e, r);
            r
        }
        if ps.is_empty() {
            e
        } else {
            go(self, e, ps, us, &mut FxHashMap::default())
        }
    }
    pub fn subst_level(&mut self, l: Level, ps: &[Name], us: &[Level]) -> Level {
        match self.levels[l as usize] {
            Univ::Zero => 0,
            Univ::Param(n) => ps.iter().position(|&p| p == n).map_or(l, |i| us[i]),
            Univ::Succ(a) => {
                let a = self.subst_level(a, ps, us);
                self.succ(a)
            }
            Univ::Max(a, b) => {
                let a = self.subst_level(a, ps, us);
                let b = self.subst_level(b, ps, us);
                self.max(a, b)
            }
            Univ::IMax(a, b) => {
                let a = self.subst_level(a, ps, us);
                let b = self.subst_level(b, ps, us);
                self.imax(a, b)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn simultaneous_substitution_preserves_binder_scope() {
        let mut terms = Terms::new();
        let sort = terms.node(Node::Sort(0));
        let inner = terms.node(Node::Bound(1));
        let outer = terms.node(Node::Bound(2));
        let app = terms.app(outer, inner);
        let body = terms.node(Node::Lam(sort, app));
        let loose = terms.node(Node::Bound(0));
        let free = terms.node(Node::Free(0));
        let result = terms.subst_many(body, &[loose, free]);
        let shifted = terms.node(Node::Bound(1));
        let app = terms.app(shifted, free);
        let expected = terms.node(Node::Lam(sort, app));
        assert_eq!(result, expected);
    }
    #[test]
    fn worker_scratch_is_isolated_and_can_be_reused() {
        let mut input = Terms::new();
        let sort = input.node(Node::Sort(0));
        let mut left = input.fork();
        let mut right = input.fork();
        let checkpoint = left.checkpoint();
        let a = left.node(Node::Free(5));
        let b = right.node(Node::Free(8));
        assert_eq!(a, b);
        assert_ne!(left.nodes[a as usize], right.nodes[b as usize]);
        left.rewind(checkpoint);
        assert_eq!(left.node(Node::Sort(0)), sort);
        assert_eq!(input.nodes.len(), 1);
    }
}
