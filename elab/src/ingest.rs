//! Building the environment snapshot from a lean4export NDJSON stream.
use crate::env::{Const, Env, Hints, Kind, RecRule, Store};
use crate::expr::{Base, E, Expr, Exprs, Node, BI};
use crate::level::{LNode, Level, LevelStore};
use crate::name::{Name, Names};
use num_bigint::BigUint;
use rustc_hash::FxHashMap;
use serde_json::Value;
use std::io::BufRead;

struct Builder {
    st: Store,
    consts: Vec<Const>,
    index: FxHashMap<Name, u32>,
    names: Vec<Name>,
    levels: Vec<Level>,
    exprs: Vec<Expr>,
    nats: FxHashMap<BigUint, u32>,
    strs: FxHashMap<String, u32>,
}

fn u(v: &Value) -> u64 {
    v.as_u64().unwrap_or_else(|| panic!("expected integer, got {v}"))
}

impl Builder {
    fn name(&self, v: &Value) -> Name {
        self.names[u(v) as usize]
    }
    fn level(&self, v: &Value) -> Level {
        self.levels[u(v) as usize]
    }
    fn expr(&self, v: &Value) -> Expr {
        self.exprs[u(v) as usize]
    }
    fn names_of(&self, v: &Value) -> Vec<Name> {
        v.as_array().unwrap().iter().map(|x| self.name(x)).collect()
    }
    fn push<T>(v: &mut Vec<T>, i: u64, x: T) {
        assert_eq!(v.len() as u64, i, "export indices must be dense");
        v.push(x);
    }
    fn mk(&mut self, e: E) -> Expr {
        let n = Node::of(e);
        self.st.ex.intern(&self.st.lv, n)
    }
    fn add(&mut self, c: Const) {
        let i = self.consts.len() as u32;
        assert!(self.index.insert(c.name, i).is_none(), "duplicate constant");
        self.consts.push(c);
    }
    fn line(&mut self, v: &Value) {
        let o = v.as_object().unwrap();
        if let Some(i) = o.get("in") {
            let n = if let Some(s) = o.get("str") {
                let pre = self.name(&s["pre"]);
                self.st.names.str(pre, s["str"].as_str().unwrap())
            } else {
                let s = &o["num"];
                let pre = self.name(&s["pre"]);
                self.st.names.num(pre, u(&s["i"]))
            };
            Self::push(&mut self.names, u(i), n);
        } else if let Some(i) = o.get("il") {
            let lv = &mut self.st.lv;
            let l = if let Some(a) = o.get("succ") {
                let a = self.levels[u(a) as usize];
                lv.mk(LNode::Succ(a))
            } else if let Some(a) = o.get("max") {
                let (x, y) = (self.levels[u(&a[0]) as usize], self.levels[u(&a[1]) as usize]);
                lv.mk(LNode::Max(x, y))
            } else if let Some(a) = o.get("imax") {
                let (x, y) = (self.levels[u(&a[0]) as usize], self.levels[u(&a[1]) as usize]);
                lv.mk(LNode::IMax(x, y))
            } else if let Some(a) = o.get("param") {
                let n = self.names[u(a) as usize];
                lv.mk(LNode::Param(n))
            } else {
                panic!("unknown level record {v}")
            };
            Self::push(&mut self.levels, u(i), l);
        } else if let Some(i) = o.get("ie") {
            let e = self.expr_record(o);
            Self::push(&mut self.exprs, u(i), e);
        } else if let Some(d) = o.get("def") {
            let hints = match &d["hints"] {
                Value::String(s) if s == "abbrev" => Hints::Abbrev,
                Value::String(s) if s == "opaque" => Hints::Opaque,
                h => Hints::Regular(u(&h["regular"]) as u32),
            };
            let c = Const {
                name: self.name(&d["name"]),
                lparams: self.names_of(&d["levelParams"]),
                ty: self.expr(&d["type"]),
                kind: Kind::Def { value: self.expr(&d["value"]), hints },
                unsafe_: d["safety"].as_str() != Some("safe"),
            };
            self.add(c);
        } else if let Some(d) = o.get("thm") {
            let c = Const {
                name: self.name(&d["name"]),
                lparams: self.names_of(&d["levelParams"]),
                ty: self.expr(&d["type"]),
                kind: Kind::Thm { value: self.expr(&d["value"]) },
                unsafe_: false,
            };
            self.add(c);
        } else if let Some(d) = o.get("axiom").or(o.get("opaque")) {
            let kind = if o.contains_key("axiom") { Kind::Axiom } else { Kind::Opaque { value: self.expr(&d["value"]) } };
            let c = Const {
                name: self.name(&d["name"]),
                lparams: self.names_of(&d["levelParams"]),
                ty: self.expr(&d["type"]),
                kind,
                unsafe_: d["isUnsafe"].as_bool().unwrap_or(false),
            };
            self.add(c);
        } else if let Some(d) = o.get("quot") {
            let k = match d["kind"].as_str().unwrap() {
                "type" => 0,
                "ctor" => 1,
                "lift" => 2,
                _ => 3,
            };
            let c = Const {
                name: self.name(&d["name"]),
                lparams: self.names_of(&d["levelParams"]),
                ty: self.expr(&d["type"]),
                kind: Kind::Quot(k),
                unsafe_: false,
            };
            self.add(c);
        } else if let Some(d) = o.get("inductive") {
            for t in d["types"].as_array().unwrap() {
                let c = Const {
                    name: self.name(&t["name"]),
                    lparams: self.names_of(&t["levelParams"]),
                    ty: self.expr(&t["type"]),
                    kind: Kind::Induct {
                        nparams: u(&t["numParams"]) as u32,
                        nindices: u(&t["numIndices"]) as u32,
                        all: self.names_of(&t["all"]),
                        ctors: self.names_of(&t["ctors"]),
                        is_rec: t["isRec"].as_bool().unwrap(),
                        reflexive: t["isReflexive"].as_bool().unwrap(),
                        nnested: u(&t["numNested"]) as u32,
                    },
                    unsafe_: t["isUnsafe"].as_bool().unwrap(),
                };
                self.add(c);
            }
            for t in d["ctors"].as_array().unwrap() {
                let c = Const {
                    name: self.name(&t["name"]),
                    lparams: self.names_of(&t["levelParams"]),
                    ty: self.expr(&t["type"]),
                    kind: Kind::Ctor {
                        induct: self.name(&t["induct"]),
                        cidx: u(&t["cidx"]) as u32,
                        nparams: u(&t["numParams"]) as u32,
                        nfields: u(&t["numFields"]) as u32,
                    },
                    unsafe_: t["isUnsafe"].as_bool().unwrap(),
                };
                self.add(c);
            }
            for t in d["recs"].as_array().unwrap() {
                let rules = t["rules"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|r| RecRule { ctor: self.name(&r["ctor"]), nfields: u(&r["nfields"]) as u32, rhs: self.expr(&r["rhs"]) })
                    .collect();
                let c = Const {
                    name: self.name(&t["name"]),
                    lparams: self.names_of(&t["levelParams"]),
                    ty: self.expr(&t["type"]),
                    kind: Kind::Rec {
                        all: self.names_of(&t["all"]),
                        nparams: u(&t["numParams"]) as u32,
                        nindices: u(&t["numIndices"]) as u32,
                        nmotives: u(&t["numMotives"]) as u32,
                        nminors: u(&t["numMinors"]) as u32,
                        rules,
                        k: t["k"].as_bool().unwrap(),
                    },
                    unsafe_: t["isUnsafe"].as_bool().unwrap(),
                };
                self.add(c);
            }
        } else if o.contains_key("meta") {
        } else {
            panic!("unknown record {v}");
        }
    }
    fn binfo(v: &Value) -> BI {
        match v.as_str().unwrap() {
            "default" => BI::Default,
            "implicit" => BI::Implicit,
            "strictImplicit" => BI::StrictImplicit,
            _ => BI::Inst,
        }
    }
    fn expr_record(&mut self, o: &serde_json::Map<String, Value>) -> Expr {
        if let Some(a) = o.get("app") {
            let e = E::App(self.expr(&a["fn"]), self.expr(&a["arg"]));
            return self.mk(e);
        }
        if let Some(b) = o.get("forallE").or(o.get("lam")) {
            let (x, bi, t, body) = (self.name(&b["name"]), Self::binfo(&b["binderInfo"]), self.expr(&b["type"]), self.expr(&b["body"]));
            let e = if o.contains_key("lam") { E::Lam(x, bi, t, body) } else { E::Pi(x, bi, t, body) };
            return self.mk(e);
        }
        if let Some(c) = o.get("const") {
            let n = self.name(&c["name"]);
            let us: Vec<Level> = c["us"].as_array().unwrap().iter().map(|l| self.level(l)).collect();
            let us = self.st.lv.list(&us);
            return self.mk(E::Const(n, us));
        }
        if let Some(i) = o.get("bvar") {
            return self.mk(E::BVar(u(i) as u32));
        }
        if let Some(l) = o.get("sort") {
            let l = self.level(l);
            return self.mk(E::Sort(l));
        }
        if let Some(l) = o.get("letE") {
            let e = E::Let(
                self.name(&l["name"]),
                self.expr(&l["type"]),
                self.expr(&l["value"]),
                self.expr(&l["body"]),
                l["nondep"].as_bool().unwrap_or(false),
            );
            return self.mk(e);
        }
        if let Some(p) = o.get("proj") {
            let e = E::Proj(self.name(&p["typeName"]), u(&p["idx"]) as u32, self.expr(&p["struct"]));
            return self.mk(e);
        }
        if let Some(n) = o.get("natVal") {
            let n: BigUint = n.as_str().unwrap().parse().unwrap();
            let e = match u64::try_from(&n) {
                Ok(k) => E::Nat(k),
                Err(_) => {
                    let next = self.st.ex.bignats.len() as u32;
                    let i = *self.nats.entry(n.clone()).or_insert(next);
                    if i == next {
                        self.st.ex.bignats.push(n);
                    }
                    E::BigNat(i)
                }
            };
            return self.mk(e);
        }
        if let Some(s) = o.get("strVal") {
            let s = s.as_str().unwrap();
            let next = self.st.ex.strs.len() as u32;
            let i = *self.strs.entry(s.to_string()).or_insert(next);
            if i == next {
                self.st.ex.strs.push(s.into());
            }
            return self.mk(E::Str(i));
        }
        if let Some(m) = o.get("mdata") {
            return self.expr(&m["expr"]);
        }
        panic!("unknown expression record {o:?}")
    }
}

pub fn build(input: impl BufRead) -> (Store, Env) {
    let ex = Exprs::new(Base { nodes: &[], info: &[], table: &[] }, Vec::new(), Vec::new());
    let mut b = Builder {
        st: Store { names: Names::new(), lv: LevelStore::new(), ex, pool: Default::default() },
        consts: Vec::new(),
        index: FxHashMap::default(),
        names: vec![Name::ANON],
        levels: vec![LevelStore::ZERO],
        exprs: Vec::new(),
        nats: FxHashMap::default(),
        strs: FxHashMap::default(),
    };
    for (i, line) in input.split(b'\n').enumerate() {
        let line = line.expect("read");
        if line.is_empty() {
            continue;
        }
        let v: Value = serde_json::from_slice(&line).unwrap_or_else(|e| panic!("line {}: {e}", i + 1));
        b.line(&v);
        if i % 10_000_000 == 0 && i > 0 {
            eprintln!("{} M lines, {} nodes", i / 1_000_000, b.st.ex.len());
        }
    }
    (b.st, Env { consts: b.consts, index: b.index })
}
