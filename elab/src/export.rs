//! Writing elaborated declarations as lean4export records for the gate.
use crate::expr::{BI, E, Expr};
use crate::level::{LNode, Level};
use crate::env::Store;
use crate::name::{Name, Part};
use rustc_hash::FxHashMap;
use serde_json::json;
use std::fmt::Write;

pub struct Writer<'a> {
    st: &'a Store,
    names: FxHashMap<Name, u64>,
    levels: FxHashMap<Level, u64>,
    exprs: FxHashMap<Expr, u64>,
    next: u64,
    pub out: String,
    /// Constants written under another name.
    rename: FxHashMap<Name, Name>,
}

fn bi(b: BI) -> &'static str {
    match b {
        BI::Default => "default",
        BI::Implicit => "implicit",
        BI::StrictImplicit => "strictImplicit",
        BI::Inst => "instImplicit",
    }
}

impl<'a> Writer<'a> {
    /// A writer whose fresh indices start at `base` (so blocks do not collide).
    pub fn new(st: &'a Store, base: u64) -> Self {
        let mut names = FxHashMap::default();
        names.insert(Name::ANON, 0);
        let mut levels = FxHashMap::default();
        levels.insert(Level(0), 0);
        Writer { st, names, levels, exprs: FxHashMap::default(), next: base, out: String::new(), rename: FxHashMap::default() }
    }
    /// Write `from` as `to` from now on. Terms written before keep their records; the ones written later are
    /// written afresh, as a cached term may mention `from`.
    pub fn rename(&mut self, from: Name, to: Name) {
        self.rename.insert(from, to);
        self.exprs.clear();
    }
    fn fresh(&mut self) -> u64 {
        self.next += 1;
        self.next
    }
    /// Start a part (the line `header`) that defines every name, level and term it uses, so that the gate may
    /// skip any part. Indices stay fresh across parts.
    pub fn part(&mut self, header: &str) {
        self.names.clear();
        self.names.insert(Name::ANON, 0);
        self.levels.clear();
        self.levels.insert(Level(0), 0);
        self.exprs.clear();
        self.line(header);
    }
    pub fn line(&mut self, s: &str) {
        self.out.push_str(s);
        self.out.push('\n');
    }
    pub fn name(&mut self, n: Name) -> u64 {
        if let Some(&i) = self.names.get(&n) {
            return i;
        }
        let pre = self.st.names.prefix(n);
        let p = self.name(pre);
        let i = self.fresh();
        let l = match self.st.names.part(n) {
            Part::Str(s) => json!({"in": i, "str": {"pre": p, "str": self.st.names.sym_str(s)}}),
            Part::Num(k) => json!({"in": i, "num": {"i": k, "pre": p}}),
        };
        self.line(&l.to_string());
        self.names.insert(n, i);
        i
    }
    pub fn level(&mut self, l: Level) -> u64 {
        if let Some(&i) = self.levels.get(&l) {
            return i;
        }
        let r = match self.st.lv.get(l) {
            LNode::Zero => return 0,
            LNode::Succ(a) => {
                let a = self.level(a);
                format!("\"succ\":{a}")
            }
            LNode::Max(a, b) => {
                let (a, b) = (self.level(a), self.level(b));
                format!("\"max\":[{a},{b}]")
            }
            LNode::IMax(a, b) => {
                let (a, b) = (self.level(a), self.level(b));
                format!("\"imax\":[{a},{b}]")
            }
            LNode::Param(n) => {
                let n = self.name(n);
                format!("\"param\":{n}")
            }
            LNode::MVar(_) => panic!("level metavariable in exported term"),
        };
        let i = self.fresh();
        let s = format!("{{\"il\":{i},{r}}}");
        self.line(&s);
        self.levels.insert(l, i);
        i
    }
    pub fn expr(&mut self, e: Expr) -> u64 {
        if let Some(&i) = self.exprs.get(&e) {
            return i;
        }
        // Children first, iteratively, to bound the native stack.
        let mut stack = vec![(e, false)];
        while let Some((x, done)) = stack.pop() {
            if self.exprs.contains_key(&x) {
                continue;
            }
            let kids: Vec<Expr> = match self.st.get(x) {
                E::App(f, a) => vec![f, a],
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => vec![t, b],
                E::Let(_, t, v, b, _) => vec![t, v, b],
                E::Proj(_, _, y) => vec![y],
                _ => vec![],
            };
            if !done && kids.iter().any(|k| !self.exprs.contains_key(k)) {
                stack.push((x, true));
                for k in kids {
                    if !self.exprs.contains_key(&k) {
                        stack.push((k, false));
                    }
                }
                continue;
            }
            let body = match self.st.get(x) {
                E::BVar(i) => format!("\"bvar\":{i}"),
                E::Sort(l) => {
                    let l = self.level(l);
                    format!("\"sort\":{l}")
                }
                E::Const(c, us) => {
                    let c = self.name(self.rename.get(&c).copied().unwrap_or(c));
                    let us: Vec<u64> = self.st.lv.list_get(us).to_vec().into_iter().map(|l| self.level(l)).collect();
                    format!("\"const\":{{\"name\":{c},\"us\":{:?}}}", us)
                }
                E::App(f, a) => format!("\"app\":{{\"arg\":{},\"fn\":{}}}", self.exprs[&a], self.exprs[&f]),
                E::Lam(n, b, t, body) | E::Pi(n, b, t, body) => {
                    let n = self.name(n);
                    let key = if matches!(self.st.get(x), E::Lam(..)) { "lam" } else { "forallE" };
                    format!(
                        "\"{key}\":{{\"binderInfo\":\"{}\",\"body\":{},\"name\":{n},\"type\":{}}}",
                        bi(b),
                        self.exprs[&body],
                        self.exprs[&t]
                    )
                }
                E::Let(n, t, v, b, nd) => {
                    let n = self.name(n);
                    format!(
                        "\"letE\":{{\"body\":{},\"name\":{n},\"nondep\":{nd},\"type\":{},\"value\":{}}}",
                        self.exprs[&b], self.exprs[&t], self.exprs[&v]
                    )
                }
                E::Proj(s, i, y) => {
                    let s = self.name(s);
                    format!("\"proj\":{{\"idx\":{i},\"struct\":{},\"typeName\":{s}}}", self.exprs[&y])
                }
                E::Nat(k) => format!("\"natVal\":\"{k}\""),
                E::BigNat(i) => format!("\"natVal\":\"{}\"", self.st.ex.bignats[i as usize]),
                E::Str(i) => format!("\"strVal\":{}", serde_json::to_string(&*self.st.ex.strs[i as usize]).unwrap()),
                E::FVar(_) | E::MVar(_) => panic!("free or meta variable in exported term"),
                E::MData(..) => panic!("metadata in exported term: lean4export removes it"),
            };
            let i = self.fresh();
            let mut s = String::new();
            write!(s, "{{\"ie\":{i},{body}}}").unwrap();
            self.line(&s);
            self.exprs.insert(x, i);
        }
        self.exprs[&e]
    }
    pub fn names_list(&mut self, ns: &[Name]) -> Vec<u64> {
        ns.iter().map(|&n| self.name(n)).collect()
    }
    pub fn def(&mut self, name: Name, lparams: &[Name], ty: Expr, value: Expr) {
        let n = self.name(name);
        let ps = self.names_list(lparams);
        let t = self.expr(ty);
        let v = self.expr(value);
        let l = json!({"def": {"name": n, "levelParams": ps, "type": t, "value": v, "hints": {"regular": 1}, "safety": "safe", "all": [n]}});
        self.line(&l.to_string());
    }
    pub fn opaque(&mut self, name: Name, lparams: &[Name], ty: Expr, value: Expr) {
        let n = self.name(name);
        let ps = self.names_list(lparams);
        let t = self.expr(ty);
        let v = self.expr(value);
        let l = json!({"opaque": {"name": n, "levelParams": ps, "type": t, "value": v, "isUnsafe": false, "all": [n]}});
        self.line(&l.to_string());
    }
    pub fn thm(&mut self, name: Name, lparams: &[Name], ty: Expr, value: Expr) {
        let n = self.name(name);
        let ps = self.names_list(lparams);
        let t = self.expr(ty);
        let v = self.expr(value);
        let l = json!({"thm": {"name": n, "levelParams": ps, "type": t, "value": v, "all": [n]}});
        self.line(&l.to_string());
    }

    /// The records of the constants `cs` as they are (kind, reducibility hints, safety), in order; an inductive
    /// type comes with its block (`blocks`: the block's types, constructors and recursors, by type name), written
    /// where its first type is. A definition's, theorem's or opaque's mutual block is not kept and is written as
    /// itself alone.
    pub fn constants(&mut self, cs: &[&crate::env::Const]) {
        use crate::env::{Hints, Kind};
        let by_name: FxHashMap<Name, &crate::env::Const> = cs.iter().map(|c| (c.name, *c)).collect();
        let mut done = rustc_hash::FxHashSet::default();
        for c in cs {
            if !done.insert(c.name) {
                continue;
            }
            let n = self.name(c.name);
            let ps = self.names_list(&c.lparams);
            let t = self.expr(c.ty);
            let l = match &c.kind {
                Kind::Axiom => json!({"axiom": {"name": n, "levelParams": ps, "type": t, "isUnsafe": c.unsafe_}}),
                Kind::Def { value, hints } => {
                    let v = self.expr(*value);
                    let h = match hints {
                        Hints::Opaque => json!("opaque"),
                        Hints::Abbrev => json!("abbrev"),
                        Hints::Regular(k) => json!({"regular": k}),
                    };
                    let safety = if c.unsafe_ { "unsafe" } else { "safe" };
                    json!({"def": {"name": n, "levelParams": ps, "type": t, "value": v, "hints": h, "safety": safety, "all": [n]}})
                }
                Kind::Thm { value } => {
                    let v = self.expr(*value);
                    json!({"thm": {"name": n, "levelParams": ps, "type": t, "value": v, "all": [n]}})
                }
                Kind::Opaque { value } => {
                    let v = self.expr(*value);
                    json!({"opaque": {"name": n, "levelParams": ps, "type": t, "value": v, "isUnsafe": c.unsafe_, "all": [n]}})
                }
                Kind::Quot(k) => {
                    let kind = ["type", "ctor", "lift", "ind"][*k as usize];
                    json!({"quot": {"name": n, "levelParams": ps, "type": t, "kind": kind}})
                }
                Kind::Induct { all, .. } | Kind::Rec { all, .. } => {
                    let block: Vec<&crate::env::Const> = all.iter().map(|x| by_name[x]).collect();
                    let ctors: Vec<&crate::env::Const> = (block.iter())
                        .flat_map(|ty| match &ty.kind {
                            Kind::Induct { ctors, .. } => ctors.iter().map(|x| by_name[x]).collect(),
                            _ => Vec::new(),
                        })
                        .collect();
                    let recs: Vec<&crate::env::Const> = cs.iter().copied().filter(|r| matches!(&r.kind, Kind::Rec { all: a, .. } if a == all)).collect();
                    for x in block.iter().chain(&ctors).chain(&recs) {
                        done.insert(x.name);
                    }
                    self.inductive(&block, &ctors, &recs)
                }
                Kind::Ctor { .. } => continue,
            };
            self.line(&l.to_string());
        }
    }

    /// An inductive block's record: its types, constructors and recursors.
    fn inductive(&mut self, types: &[&crate::env::Const], ctors: &[&crate::env::Const], recs: &[&crate::env::Const]) -> serde_json::Value {
        use crate::env::Kind;
        let mut ts = Vec::new();
        for c in types {
            let Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } = &c.kind else { unreachable!() };
            let (n, ps, t) = (self.name(c.name), self.names_list(&c.lparams), self.expr(c.ty));
            let (all, ctors) = (self.names_list(all), self.names_list(ctors));
            ts.push(json!({"name": n, "levelParams": ps, "type": t, "numParams": nparams, "numIndices": nindices, "all": all,
                "ctors": ctors, "numNested": nnested, "isRec": is_rec, "isReflexive": reflexive, "isUnsafe": c.unsafe_}));
        }
        let mut cs = Vec::new();
        for c in ctors {
            let Kind::Ctor { induct, cidx, nparams, nfields } = &c.kind else { unreachable!() };
            let (n, ps, t, i) = (self.name(c.name), self.names_list(&c.lparams), self.expr(c.ty), self.name(*induct));
            cs.push(json!({"name": n, "levelParams": ps, "type": t, "induct": i, "cidx": cidx, "numParams": nparams, "numFields": nfields, "isUnsafe": c.unsafe_}));
        }
        let mut rs = Vec::new();
        for c in recs {
            let Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } = &c.kind else { unreachable!() };
            let (n, ps, t, all) = (self.name(c.name), self.names_list(&c.lparams), self.expr(c.ty), self.names_list(all));
            let rules: Vec<serde_json::Value> = (rules.iter())
                .map(|r| {
                    let (ctor, rhs) = (self.name(r.ctor), self.expr(r.rhs));
                    json!({"ctor": ctor, "nfields": r.nfields, "rhs": rhs})
                })
                .collect();
            rs.push(json!({"name": n, "levelParams": ps, "type": t, "all": all, "numParams": nparams, "numIndices": nindices,
                "numMotives": nmotives, "numMinors": nminors, "rules": rules, "k": k, "isUnsafe": c.unsafe_}));
        }
        json!({"inductive": {"types": ts, "ctors": cs, "recs": rs}})
    }
}
