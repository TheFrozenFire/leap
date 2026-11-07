//! The discrimination tree of global instances (Lean's `DiscrTree`), with
//! instance keys from the export and query keys computed as Lean does.
use super::{Ex, MKind, Meta, R, Transparency as T};
use crate::expr::{E, Expr};
use crate::name::{Name, Names};
use rustc_hash::FxHashMap;

/// The order in which a depth-first `getMatch` over one tree visits two matched paths: at their
/// first difference, the wildcard first.
pub fn dfs_order(a: &[Key], b: &[Key]) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    for (x, y) in a.iter().zip(b) {
        if x != y {
            return if *x == Key::Star { Ordering::Less } else if *y == Key::Star { Ordering::Greater } else { Ordering::Equal };
        }
    }
    Ordering::Equal
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum Key {
    Star,
    Other,
    Arrow,
    Lit(u64),
    /// A literal beyond `u64`: its index in `Info::big_lits` (`u32::MAX` for one no key has).
    BigLit(u32),
    Str,
    Const(Name, u32),
    FVar(u32, u32),
    Proj(Name, u32, u32),
}

impl Key {
    pub fn arity(self) -> u32 {
        match self {
            Key::Const(_, a) | Key::FVar(_, a) => a,
            Key::Arrow => 1,
            Key::Proj(_, _, a) => 1 + a,
            _ => 0,
        }
    }
}

#[derive(Default, serde::Serialize, serde::Deserialize)]
struct Node {
    vals: Vec<u32>,
    star: Option<u32>,
    children: Vec<(Key, u32)>,
    /// `children` by key, kept for nodes with many children.
    index: FxHashMap<Key, u32>,
}

/// Nodes with at least this many children also index them by key.
const INDEX_MIN: usize = 8;

#[derive(serde::Serialize, serde::Deserialize)]
pub struct Trie {
    nodes: Vec<Node>,
}

impl Default for Trie {
    fn default() -> Trie {
        Trie::new()
    }
}

/// Parse a name rendered by `Name.toString` (with `«»` escapes).
pub fn parse_name(names: &mut Names, s: &str) -> Name {
    let mut n = Name::ANON;
    let mut cur = String::new();
    let mut esc = false;
    let mut escaped_comp = false;
    for ch in s.chars() {
        match ch {
            '«' => {
                esc = true;
                escaped_comp = true;
            }
            '»' => esc = false,
            '.' if !esc => {
                n = push_comp(names, n, &cur, escaped_comp);
                cur.clear();
                escaped_comp = false;
            }
            c => cur.push(c),
        }
    }
    push_comp(names, n, &cur, escaped_comp)
}

fn push_comp(names: &mut Names, n: Name, c: &str, escaped: bool) -> Name {
    if !escaped && !c.is_empty() && c.bytes().all(|b| b.is_ascii_digit()) {
        names.num(n, c.parse().unwrap())
    } else {
        names.str(n, c)
    }
}

pub fn parse_key(names: &mut Names, big_lits: &mut FxHashMap<num_bigint::BigUint, u32>, s: &str) -> Key {
    match s {
        "*" => return Key::Star,
        "other" => return Key::Other,
        "arrow" => return Key::Arrow,
        _ => {}
    }
    if let Some(r) = s.strip_prefix("const:") {
        let (n, a) = r.rsplit_once(':').unwrap();
        return Key::Const(parse_name(names, n), a.parse().unwrap());
    }
    if let Some(r) = s.strip_prefix("proj:") {
        let (r, a) = r.rsplit_once(':').unwrap();
        let (n, i) = r.rsplit_once(':').unwrap();
        return Key::Proj(parse_name(names, n), i.parse().unwrap(), a.parse().unwrap());
    }
    if let Some(r) = s.strip_prefix("lit:") {
        if let Ok(k) = r.parse() {
            return Key::Lit(k);
        }
        return match r.parse::<num_bigint::BigUint>() {
            Ok(b) => {
                let n = big_lits.len() as u32;
                Key::BigLit(*big_lits.entry(b).or_insert(n))
            }
            Err(_) => Key::Str,
        };
    }
    Key::Other
}

impl Trie {
    pub fn new() -> Trie {
        Trie { nodes: vec![Node::default()] }
    }
    pub fn insert(&mut self, keys: &[Key], v: u32) {
        let mut n = 0u32;
        for &k in keys {
            n = self.child_or_new(n, k);
        }
        self.nodes[n as usize].vals.push(v);
    }
    /// Remove `v`, the last value inserted at the leaf of `keys`.
    pub fn pop(&mut self, keys: &[Key], v: u32) {
        let mut n = 0u32;
        for &k in keys {
            n = if k == Key::Star { self.nodes[n as usize].star } else { self.child(n, k) }.expect("inserted keys");
        }
        assert_eq!(self.nodes[n as usize].vals.pop(), Some(v));
    }
    fn child_or_new(&mut self, n: u32, k: Key) -> u32 {
        if k == Key::Star {
            if let Some(c) = self.nodes[n as usize].star {
                return c;
            }
            let c = self.nodes.len() as u32;
            self.nodes.push(Node::default());
            self.nodes[n as usize].star = Some(c);
            return c;
        }
        if let Some(c) = self.child(n, k) {
            return c;
        }
        let c = self.nodes.len() as u32;
        self.nodes.push(Node::default());
        let node = &mut self.nodes[n as usize];
        node.children.push((k, c));
        if node.children.len() == INDEX_MIN {
            node.index = node.children.iter().copied().collect();
        } else if node.children.len() > INDEX_MIN {
            node.index.insert(k, c);
        }
        c
    }
    fn child(&self, n: u32, k: Key) -> Option<u32> {
        let node = &self.nodes[n as usize];
        if node.children.len() >= INDEX_MIN {
            return node.index.get(&k).copied();
        }
        node.children.iter().find(|(k2, _)| *k2 == k).map(|&(_, c)| c)
    }
    /// Lean's `mayMatchPrefix`: whether a pattern's root is the head of key `k` with fewer arguments.
    fn may_match_prefix(&self, k: Key) -> bool {
        match k {
            Key::Const(c, a) => (0..a).any(|i| self.child(0, Key::Const(c, i)).is_some()),
            Key::FVar(x, a) => (0..a).any(|i| self.child(0, Key::FVar(x, i)).is_some()),
            Key::Proj(s, j, a) => (0..a).any(|i| self.child(0, Key::Proj(s, j, i)).is_some()),
            _ => false,
        }
    }
}

impl Meta {
    /// Lean's `DiscrTree.reduceDT`.
    fn dt_reduce(&mut self, e: Expr, root: bool) -> Expr {
        let mut e = e;
        loop {
            let e1 = self.whnf_core(e);
            match self.unfold_definition(e1) {
                Some(e2) => {
                    if root {
                        let f = self.st.app_fn(e2);
                        let bad = !matches!(self.st.get(f), E::Nat(_) | E::BigNat(_) | E::Str(_) | E::Const(..) | E::FVar(_) | E::Proj(..) | E::Pi(..));
                        if bad {
                            return self.eta_strict_reduce(e1, root);
                        }
                    }
                    e = e2;
                }
                None => return self.eta_strict_reduce(e1, root),
            }
        }
    }
    fn eta_strict_reduce(&mut self, e: Expr, root: bool) -> Expr {
        // `fun xs => f xs` with `f` not mentioning `xs` (Lean's `etaExpandedStrict?`).
        let mut n = 0u32;
        let mut b = e;
        while let E::Lam(_, _, _, body) = self.st.get(b) {
            b = body;
            n += 1;
        }
        if n == 0 {
            return e;
        }
        let (f, args) = self.st.app_args(b);
        if args.len() < n as usize {
            return e;
        }
        let k = args.len() - n as usize;
        for (i, &a) in args[k..].iter().enumerate() {
            if self.st.get(a) != E::BVar(n - 1 - i as u32) {
                return e;
            }
        }
        let g = self.st.apps(f, &args[..k]);
        if self.st.ex.lbr(g) > 0 {
            return e;
        }
        self.dt_reduce(g, root)
    }

    /// The key of a numeral: a literal, `Nat.zero`, `Nat.succ` of a numeral, or `OfNat.ofNat _ n _`.
    fn numeral_key(&self, e: Expr) -> Option<Key> {
        match self.st.get(e) {
            E::Nat(k) => Some(Key::Lit(k)),
            E::BigNat(i) => Some(self.big_lit_key(i)),
            _ => {
                let (f, args) = self.st.app_args(e);
                let c = self.st.const_name(f)?;
                if c == self.k.nat_succ && args.len() == 1 {
                    return match self.numeral_key(args[0])? {
                        Key::Lit(k) => k.checked_add(1).map(Key::Lit),
                        _ => None,
                    };
                }
                if c == self.k.of_nat && args.len() == 3 {
                    return self.numeral_key(args[1]);
                }
                if c == self.k.nat_zero && args.is_empty() {
                    return Some(Key::Lit(0));
                }
                None
            }
        }
    }

    fn big_lit_key(&self, i: u32) -> Key {
        Key::BigLit(self.info.big_lits.get(&self.st.ex.bignats[i as usize]).copied().unwrap_or(u32::MAX))
    }

    /// The key of a query term and its arguments to visit (last first).
    fn dt_key_args(&mut self, e: Expr, root: bool) -> R<(Key, Vec<Expr>)> {
        self.dt_key_args_mode(e, root, false)
    }
    /// The key of `e` and its arguments to visit (last first); in match mode (`getMatch`) a
    /// metavariable is `other`, so that only patterns' wildcards match it.
    fn dt_key_args_mode(&mut self, e: Expr, root: bool, is_match: bool) -> R<(Key, Vec<Expr>)> {
        // Without metavariables the key depends only on the term and the reduction settings, fixed in a declaration.
        if self.st.ex.has_any_mvar(e) {
            return self.dt_key_args_mode_go(e, root, is_match);
        }
        let mk = (e, root as u32 | (is_match as u32) << 1 | (self.transparency as u32) << 2 | self.cfg.bits() << 8);
        if let Some(r) = self.caches.dt_key.get(&mk) {
            return Ok(r.clone());
        }
        let r = self.dt_key_args_mode_go(e, root, is_match)?;
        self.caches.dt_key.insert(mk, r.clone());
        Ok(r)
    }
    fn dt_key_args_mode_go(&mut self, e: Expr, root: bool, is_match: bool) -> R<(Key, Vec<Expr>)> {
        let e = self.dt_reduce(e, root);
        if !root && let Some(k) = self.numeral_key(e) {
            return Ok((k, Vec::new()));
        }
        let (f, args) = self.st.app_args(e);
        let mut rev: Vec<Expr> = args.iter().rev().copied().collect();
        match self.st.get(f) {
            E::Nat(k) => Ok((Key::Lit(k), Vec::new())),
            E::BigNat(i) => Ok((self.big_lit_key(i), Vec::new())),
            E::Str(_) => Ok((Key::Str, Vec::new())),
            E::Const(c, _) => {
                if self.cfg.stuck_ex && self.st.has_mvar(e) {
                    if self.info.red(c) == crate::info::Red::Reducible {
                        return Err(Ex::Stuck);
                    }
                    if let Some(mi) = self.info.matchers.get(&c) {
                        let first = (mi.num_params + 1) as usize;
                        let n = mi.num_discrs as usize;
                        if args.iter().skip(first).take(n).any(|&a| self.st.has_mvar(a)) {
                            return Err(Ex::Stuck);
                        }
                    } else if matches!(self.const_kind(c), Some(crate::env::Kind::Rec { .. })) {
                        return Err(Ex::Stuck);
                    }
                }
                Ok((Key::Const(c, args.len() as u32), rev))
            }
            E::FVar(x) => Ok((Key::FVar(x, args.len() as u32), rev)),
            E::MVar(m) => {
                if is_match {
                    return Ok((Key::Other, Vec::new()));
                }
                if self.cfg.stuck_ex {
                    return Ok((Key::Star, Vec::new()));
                }
                if !self.is_assignable(m) || self.mvars[m as usize].kind == MKind::SyntheticOpaque {
                    Ok((Key::Other, Vec::new()))
                } else {
                    Ok((Key::Star, Vec::new()))
                }
            }
            E::Proj(s, i, a) => {
                let mut v = vec![a];
                v.append(&mut rev);
                Ok((Key::Proj(s, i, args.len() as u32), v))
            }
            E::Pi(_, _, d, _) => Ok((Key::Arrow, vec![d])),
            _ => Ok((Key::Other, Vec::new())),
        }
    }

    /// Candidates of the trie that may unify with `e`, in Lean's traversal order.
    pub fn dt_get_unify(&mut self, trie: &Trie, e: Expr) -> R<Vec<u32>> {
        self.with_transparency(T::Reducible, |m| {
            let (k, args) = m.dt_key_args(e, true)?;
            let mut out = Vec::new();
            if k == Key::Star {
                // Every entry.
                m.dt_all(trie, 0, &mut out);
                return Ok(out);
            }
            if let Some(s) = trie.nodes[0].star {
                out.extend_from_slice(&trie.nodes[s as usize].vals);
            }
            if let Some(c) = trie.child(0, k) {
                let mut todo = args;
                m.dt_process(trie, 0, &mut todo, c, &mut out)?;
            }
            Ok(out)
        })
    }
    fn dt_all(&self, trie: &Trie, n: u32, out: &mut Vec<u32>) {
        let node = &trie.nodes[n as usize];
        out.extend_from_slice(&node.vals);
        if let Some(s) = node.star {
            self.dt_all(trie, s, out);
        }
        for &(_, c) in &node.children {
            self.dt_all(trie, c, out);
        }
    }
    /// Lean's `getUnify` traversal from node `n`, with `todo` the terms still to match (restored on return).
    fn dt_process(&mut self, trie: &Trie, skip: u32, todo: &mut Vec<Expr>, n: u32, out: &mut Vec<u32>) -> R<()> {
        let node = &trie.nodes[n as usize];
        if skip > 0 {
            if let Some(s) = node.star {
                self.dt_process(trie, skip - 1, todo, s, out)?;
            }
            for &(k, c) in &node.children {
                self.dt_process(trie, skip - 1 + k.arity(), todo, c, out)?;
            }
            return Ok(());
        }
        if todo.is_empty() {
            out.extend_from_slice(&node.vals);
            return Ok(());
        }
        if node.star.is_none() && node.children.is_empty() {
            return Ok(());
        }
        let e = todo.pop().unwrap();
        let (k, args) = self.dt_key_args(e, false)?;
        if let Some(s) = node.star {
            self.dt_process(trie, 0, todo, s, out)?;
        }
        if k == Key::Star {
            // The star edge was visited above; now every other edge, skipping its arguments.
            for &(k2, c) in &node.children {
                self.dt_process(trie, k2.arity(), todo, c, out)?;
            }
        } else if let Some(c) = trie.child(n, k) {
            let len = todo.len();
            todo.extend(args);
            self.dt_process(trie, 0, todo, c, out)?;
            todo.truncate(len);
        }
        todo.push(e);
        Ok(())
    }

    /// Lean's `getMatch`: the values of patterns that `e` is an instance of, at reducible
    /// transparency.
    pub fn dt_get_match(&mut self, trie: &Trie, e: Expr) -> R<Vec<u32>> {
        Ok(self.dt_get_match_core(trie, e)?.1)
    }
    /// The matches of `e` and the key of `e` (Lean's `getMatchCore`).
    fn dt_get_match_core(&mut self, trie: &Trie, e: Expr) -> R<(Key, Vec<u32>)> {
        self.with_transparency(T::Reducible, |m| {
            let mut out = Vec::new();
            if let Some(s) = trie.nodes[0].star {
                out.extend_from_slice(&trie.nodes[s as usize].vals);
            }
            let (k, args) = m.dt_key_args_mode(e, true, true)?;
            if k != Key::Star && let Some(c) = trie.child(0, k) {
                let mut todo = args;
                m.dt_match_loop(trie, &mut todo, c, &mut out)?;
            }
            Ok((k, out))
        })
    }
    fn dt_match_loop(&mut self, trie: &Trie, todo: &mut Vec<Expr>, n: u32, out: &mut Vec<u32>) -> R<()> {
        let node = &trie.nodes[n as usize];
        if todo.is_empty() {
            out.extend_from_slice(&node.vals);
            return Ok(());
        }
        if node.star.is_none() && node.children.is_empty() {
            return Ok(());
        }
        let e = todo.pop().unwrap();
        if let Some(s) = node.star {
            self.dt_match_loop(trie, todo, s, out)?;
        }
        let (k, args) = self.dt_key_args_mode(e, false, true)?;
        if k != Key::Star && let Some(c) = trie.child(n, k) {
            let len = todo.len();
            todo.extend(args);
            self.dt_match_loop(trie, todo, c, out)?;
            todo.truncate(len);
        }
        todo.push(e);
        Ok(())
    }
    /// Lean's `getMatchWithExtra`: matches of `e` and of its application prefixes, with the number of
    /// arguments left out.
    pub fn dt_get_match_with_extra(&mut self, trie: &Trie, e: Expr) -> R<Vec<(u32, u32)>> {
        let (k, found) = self.dt_get_match_core(trie, e)?;
        let mut out: Vec<(u32, u32)> = found.into_iter().map(|v| (v, 0)).collect();
        if !matches!(self.st.get(e), E::App(..)) || !trie.may_match_prefix(k) {
            return Ok(out);
        }
        let (mut p, mut extra) = (e, 0);
        while let E::App(f, _) = self.st.get(p) {
            (p, extra) = (f, extra + 1);
            for v in self.dt_get_match(trie, p)? {
                out.push((v, extra));
            }
        }
        Ok(out)
    }
    /// Lean's `mkPath` for a pattern (metavariables are wildcards; instance arguments, proofs and
    /// implicit arguments that are not types too).
    /// The path of a pattern (Lean's `mkPath`): arguments `ignoreArg` drops become stars.
    pub fn dt_path(&mut self, e: Expr) -> R<Vec<Key>> {
        self.with_transparency(T::Reducible, |m| {
            let mut keys = Vec::new();
            let mut todo = vec![(e, false)];
            let mut root = true;
            while let Some((e, ignore)) = todo.pop() {
                if ignore {
                    keys.push(Key::Star);
                    continue;
                }
                let was_root = root;
                // `shouldAddAsStar`: a nested offset term is a wildcard, so that `Nat.succ x` and
                // `x + 1` match each other and numerals.
                if !was_root {
                    let r = m.dt_reduce(e, false);
                    if m.numeral_key(r).is_none() && m.dt_is_offset(r) {
                        keys.push(Key::Star);
                        continue;
                    }
                }
                let (k, args) = m.dt_key_args(e, root)?;
                root = false;
                keys.push(k);
                // `args` is last first; for an application key, the head's parameters decide.
                let infos = match k {
                    Key::Const(..) | Key::FVar(..) => {
                        let r = m.dt_reduce(e, was_root);
                        let (f, all) = m.st.app_args(r);
                        Some(m.fun_info(f, all.len()))
                    }
                    _ => None,
                };
                let n = args.len();
                for (j, a) in args.into_iter().enumerate() {
                    let i = n - 1 - j;
                    let ign = m.dt_ignore_arg(a, infos.as_ref().and_then(|fi| fi.get(i)).map(|p| p.bi));
                    todo.push((a, ign));
                }
            }
            Ok(keys)
        })
    }

    /// Lean's `DiscrTree.isOffset`: `Nat.succ _`, or `_ + k` for a numeral `k` by `Nat.add`, or by
    /// `Add.add`/`HAdd.hAdd` at `Nat`.
    fn dt_is_offset(&mut self, e: Expr) -> bool {
        let (f, args) = self.st.app_args(e);
        let Some(c) = self.st.const_name(f) else { return false };
        let is_nat = |m: &mut Self, t: Expr| {
            let t = m.whnf(t);
            m.st.is_const_of(t, m.k.nat)
        };
        if c == self.k.nat_succ {
            args.len() == 1
        } else if c == self.k.nat_add && args.len() == 2 {
            self.numeral_key(args[1]).is_some()
        } else if c == self.k.add_add && args.len() == 4 {
            is_nat(self, args[0]) && self.numeral_key(args[3]).is_some()
        } else if c == self.k.hadd && args.len() == 6 {
            is_nat(self, args[1]) && self.numeral_key(args[5]).is_some()
        } else {
            false
        }
    }

    /// Lean's `DiscrTree.ignoreArg`: instance arguments, implicit arguments that are not types,
    /// and proofs.
    fn dt_ignore_arg(&mut self, a: Expr, bi: Option<crate::expr::BI>) -> bool {
        use crate::expr::BI;
        match bi {
            Some(BI::Inst) => true,
            Some(BI::Implicit | BI::StrictImplicit) => !self.is_type(a),
            _ => self.dt_ignore(a),
        }
    }

    fn dt_ignore(&mut self, e: Expr) -> bool {
        let e2 = self.instantiate_mvars(e);
        if matches!(self.st.get(e2), E::MVar(_)) {
            return false;
        }
        self.is_proof(e2)
    }
}
