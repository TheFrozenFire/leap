//! A module's declarations as a lean4export 3.1 NDJSON fragment: the trusted stock input of the kernel's bootstrap
//! section of a dependency module. Names, levels and terms are numbered from the fragment's start (the anonymous name
//! and the zero level are 0 without a record); a constant of another module is named by its structural name record
//! only. Declarations keep stock's order and blocks: an inductive block is one record with its types, constructors and
//! recursors, at the place of its first type; metadata is dropped, as stock's export drops it.
use crate::env::{Block, Const, Hints, Kind, Store};
use crate::expr::{BI, E, Expr};
use crate::level::{LNode, Level};
use crate::name::{Name, Part};
use rustc_hash::FxHashMap;
use serde_json::{Value, json};
use std::fmt::Write as _;

/// The fragment of the declarations `consts`, a module's in stock's order.
pub fn module_fragment(st: &Store, consts: &[&Const]) -> Vec<u8> {
    let mut w = W { st, out: String::new(), names: FxHashMap::default(), levels: FxHashMap::default(), exprs: FxHashMap::default() };
    w.record(json!({"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"}, "format": {"version": "3.1.0"},
        "lean": {"githash": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc", "version": "4.35.0"}}}));
    let by_name: FxHashMap<Name, &Const> = consts.iter().map(|&c| (c.name, c)).collect();
    let mut done = rustc_hash::FxHashSet::default();
    for &c in consts {
        if done.contains(&c.name) { continue; }
        match &c.kind {
            Kind::Induct { all, .. } | Kind::Rec { all, .. } => {
                let members: Vec<&Const> = all.iter().map(|n| *by_name.get(n).unwrap_or_else(|| panic!("an inductive block outside its module: {}", st.names.display(*n)))).collect();
                let ctors: Vec<&Const> = members.iter().flat_map(|t| match &t.kind {
                    Kind::Induct { ctors, .. } => ctors.iter().map(|n| by_name[n]).collect::<Vec<_>>(),
                    _ => panic!("{} is not an inductive type", st.names.display(t.name)),
                }).collect();
                let recs: Vec<&Const> = consts.iter().copied().filter(|r| matches!(&r.kind, Kind::Rec { all: a, .. } if a == all)).collect();
                for d in members.iter().chain(&ctors).chain(&recs) { done.insert(d.name); }
                let types: Vec<Value> = members.iter().map(|t| w.induct(t)).collect();
                let ctors: Vec<Value> = ctors.iter().map(|k| w.ctor(k)).collect();
                let recs: Vec<Value> = recs.iter().map(|r| w.rec(r)).collect();
                w.record(json!({"inductive": {"types": types, "ctors": ctors, "recs": recs}}));
            }
            Kind::Ctor { .. } => panic!("the constructor {} before its type", st.names.display(c.name)),
            _ => {
                done.insert(c.name);
                let decl = w.decl(c);
                w.record(decl);
            }
        }
    }
    w.out.into_bytes()
}

struct W<'a> {
    st: &'a Store,
    out: String,
    names: FxHashMap<Name, u64>,
    levels: FxHashMap<Level, u64>,
    exprs: FxHashMap<Expr, u64>,
}

fn binder(bi: BI) -> &'static str {
    match bi {
        BI::Default => "default",
        BI::Implicit => "implicit",
        BI::StrictImplicit => "strictImplicit",
        BI::Inst => "instImplicit",
    }
}

impl W<'_> {
    fn record(&mut self, v: Value) {
        writeln!(self.out, "{v}").expect("write to a string");
    }

    fn name(&mut self, n: Name) -> u64 {
        if n == Name::ANON { return 0; }
        if let Some(&i) = self.names.get(&n) { return i; }
        let pre = self.name(self.st.names.prefix(n));
        let i = self.names.len() as u64 + 1;
        let v = match self.st.names.part(n) {
            Part::Str(s) => json!({"in": i, "str": {"pre": pre, "str": self.st.names.sym_str(s)}}),
            Part::Num(k) => json!({"in": i, "num": {"i": k, "pre": pre}}),
        };
        self.record(v);
        self.names.insert(n, i);
        i
    }

    fn names(&mut self, ns: &[Name]) -> Vec<u64> {
        ns.iter().map(|&n| self.name(n)).collect()
    }

    fn level(&mut self, l: Level) -> u64 {
        let node = self.st.lv.get(l);
        if matches!(node, LNode::Zero) { return 0; }
        if let Some(&i) = self.levels.get(&l) { return i; }
        let v = match node {
            LNode::Succ(a) => json!({"succ": self.level(a)}),
            LNode::Max(a, b) => json!({"max": [self.level(a), self.level(b)]}),
            LNode::IMax(a, b) => json!({"imax": [self.level(a), self.level(b)]}),
            LNode::Param(p) => json!({"param": self.name(p)}),
            LNode::Zero | LNode::MVar(_) => panic!("a level metavariable in a declaration"),
        };
        let i = self.levels.len() as u64 + 1;
        let mut v = v;
        v["il"] = json!(i);
        self.record(v);
        self.levels.insert(l, i);
        i
    }

    /// The term `e` without its metadata, its subterms first; iterative, as declarations' terms nest deeply.
    fn expr(&mut self, e: Expr) -> u64 {
        let mut todo = vec![(e, false)];
        while let Some((e, ready)) = todo.pop() {
            if self.exprs.contains_key(&e) { continue; }
            let view = self.st.ex.get(e);
            let children: Vec<Expr> = match view {
                E::App(f, a) => vec![f, a],
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => vec![t, b],
                E::Let(_, t, v, b, _) => vec![t, v, b],
                E::Proj(_, _, x) | E::MData(_, x) => vec![x],
                _ => Vec::new(),
            };
            if !ready && children.iter().any(|c| !self.exprs.contains_key(c)) {
                todo.push((e, true));
                todo.extend(children.into_iter().map(|c| (c, false)));
                continue;
            }
            if let E::MData(_, x) = view {
                let i = self.exprs[&x];
                self.exprs.insert(e, i);
                continue;
            }
            let id = |w: &Self, x: Expr| w.exprs[&x];
            let mut v = match view {
                E::BVar(i) => json!({"bvar": i}),
                E::Sort(l) => json!({"sort": self.level(l)}),
                E::Const(n, us) => {
                    let us: Vec<Level> = self.st.lv.list_get(us).to_vec();
                    let us: Vec<u64> = us.into_iter().map(|u| self.level(u)).collect();
                    json!({"const": {"name": self.name(n), "us": us}})
                }
                E::App(f, a) => json!({"app": {"arg": id(self, a), "fn": id(self, f)}}),
                E::Lam(n, bi, t, b) => json!({"lam": {"binderInfo": binder(bi), "body": id(self, b), "name": self.name(n), "type": id(self, t)}}),
                E::Pi(n, bi, t, b) => json!({"forallE": {"binderInfo": binder(bi), "body": id(self, b), "name": self.name(n), "type": id(self, t)}}),
                E::Let(n, t, val, b, nondep) => json!({"letE": {"body": id(self, b), "name": self.name(n), "nondep": nondep, "type": id(self, t), "value": id(self, val)}}),
                E::Nat(k) => json!({"natVal": k.to_string()}),
                E::BigNat(i) => json!({"natVal": self.st.ex.bignats[i as usize].to_string()}),
                E::Str(i) => json!({"strVal": &*self.st.ex.strs[i as usize]}),
                E::Proj(n, i, x) => json!({"proj": {"idx": i, "struct": id(self, x), "typeName": self.name(n)}}),
                E::FVar(_) | E::MVar(_) => panic!("a free or metavariable in a declaration"),
                E::MData(..) => unreachable!("metadata is dropped above"),
            };
            let i = self.exprs.len() as u64;
            v["ie"] = json!(i);
            self.record(v);
            self.exprs.insert(e, i);
        }
        self.exprs[&e]
    }

    fn header(&mut self, c: &Const) -> (u64, Vec<u64>, u64) {
        (self.name(c.name), self.names(&c.lparams), self.expr(c.ty))
    }

    fn all(&mut self, c: &Const, all: &Block) -> Vec<u64> {
        match all {
            Block::Alone => vec![self.name(c.name)],
            Block::Mutual(ns) => self.names(ns),
        }
    }

    fn decl(&mut self, c: &Const) -> Value {
        let (name, lparams, ty) = self.header(c);
        match &c.kind {
            Kind::Axiom => json!({"axiom": {"isUnsafe": c.unsafe_, "levelParams": lparams, "name": name, "type": ty}}),
            Kind::Def { value, hints, all, partial } => {
                let value = self.expr(*value);
                let all = self.all(c, all);
                let hints = match hints {
                    Hints::Opaque => json!("opaque"),
                    Hints::Abbrev => json!("abbrev"),
                    Hints::Regular(h) => json!({"regular": h}),
                };
                let safety = if *partial { "partial" } else if c.unsafe_ { "unsafe" } else { "safe" };
                json!({"def": {"all": all, "hints": hints, "levelParams": lparams, "name": name, "safety": safety, "type": ty, "value": value}})
            }
            Kind::Thm { value, all } => {
                let value = self.expr(*value);
                let all = self.all(c, all);
                json!({"thm": {"all": all, "levelParams": lparams, "name": name, "type": ty, "value": value}})
            }
            Kind::Opaque { value, all } => {
                let value = self.expr(*value);
                let all = self.all(c, all);
                json!({"opaque": {"all": all, "isUnsafe": c.unsafe_, "levelParams": lparams, "name": name, "type": ty, "value": value}})
            }
            Kind::Quot(k) => {
                let kind = ["type", "ctor", "lift", "ind"][*k as usize];
                json!({"quot": {"kind": kind, "levelParams": lparams, "name": name, "type": ty}})
            }
            Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Rec { .. } => unreachable!("inductive blocks are records of their own"),
        }
    }

    fn induct(&mut self, c: &Const) -> Value {
        let (name, lparams, ty) = self.header(c);
        let Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } = &c.kind else { unreachable!("an inductive type") };
        json!({"all": self.names(all), "ctors": self.names(ctors), "isRec": is_rec, "isReflexive": reflexive, "isUnsafe": c.unsafe_,
            "levelParams": lparams, "name": name, "numIndices": nindices, "numNested": nnested, "numParams": nparams, "type": ty})
    }

    fn ctor(&mut self, c: &Const) -> Value {
        let (name, lparams, ty) = self.header(c);
        let Kind::Ctor { induct, cidx, nparams, nfields } = &c.kind else { unreachable!("a constructor") };
        json!({"cidx": cidx, "induct": self.name(*induct), "isUnsafe": c.unsafe_, "levelParams": lparams, "name": name,
            "numFields": nfields, "numParams": nparams, "type": ty})
    }

    fn rec(&mut self, c: &Const) -> Value {
        let (name, lparams, ty) = self.header(c);
        let Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } = &c.kind else { unreachable!("a recursor") };
        let rules: Vec<Value> = rules.iter().map(|r| json!({"ctor": self.name(r.ctor), "nfields": r.nfields, "rhs": self.expr(r.rhs)})).collect();
        json!({"all": self.names(all), "isUnsafe": c.unsafe_, "k": k, "levelParams": lparams, "name": name, "numIndices": nindices,
            "numMinors": nminors, "numMotives": nmotives, "numParams": nparams, "rules": rules, "type": ty})
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::RecRule;
    use crate::level::LevelStore;

    /// A module with an inductive type, a definition over it and a theorem: the kernel's own reader accepts its fragment.
    #[test]
    fn a_fragment_reads_back_in_the_kernel() {
        let mut st = Store::empty();
        let n = st.names.of("Nt");
        let z = st.names.of("Nt.z");
        let s = st.names.of("Nt.s");
        let rec = st.names.of("Nt.rec");
        let u = st.names.of("u");
        let x = st.names.of("x");
        let motive = st.names.of("motive");
        let one = st.lv.succ(LevelStore::ZERO);
        let ty1 = st.sort(one);
        let nt = st.cnst(n, &[]);
        let z_ty = nt;
        let s_ty = st.pi(x, BI::Default, nt, nt);
        let param = st.lv.param(u);
        let sort_u = st.sort(param);
        let motive_ty = st.pi(x, BI::Default, nt, sort_u);
        // rec : {motive : Nt → Sort u} → motive Nt.z → ((x : Nt) → motive x → motive (Nt.s x)) → (t : Nt) → motive t
        let zc = st.cnst(z, &[]);
        let sc = st.cnst(s, &[]);
        let b0 = st.bvar(0);
        let b1 = st.bvar(1);
        let b2 = st.bvar(2);
        let b3 = st.bvar(3);
        let mz = st.app(b0, zc);
        let mx = st.app(b2, b0);
        let sx = st.app(sc, b1);
        let msx = st.app(b3, sx);
        let ih = st.pi(x, BI::Default, mx, msx);
        let minor_s = st.pi(x, BI::Default, nt, ih);
        let mt = st.app(b3, b0);
        let t_body = st.pi(x, BI::Default, nt, mt);
        let after_s = st.pi(x, BI::Default, minor_s, t_body);
        let after_z = st.pi(x, BI::Default, mz, after_s);
        let rec_ty = st.pi(motive, BI::Implicit, motive_ty, after_z);
        // rules: z ↦ fun motive hz hs => hz;  s ↦ fun motive hz hs n => hs n (Nt.rec hz hs n)
        let rz = st.lam(x, BI::Default, minor_s, b1);
        let rz = st.lam(x, BI::Default, mz, rz);
        let rz = st.lam(motive, BI::Default, motive_ty, rz);
        let rcall = st.cnst(rec, &[param]);
        let rcall = st.apps(rcall, &[b3, b2, b1, b0]);
        let rbody = st.apps(b1, &[b0, rcall]);
        let rs = st.lam(x, BI::Default, nt, rbody);
        let rs = st.lam(x, BI::Default, minor_s, rs);
        let rs = st.lam(x, BI::Default, mz, rs);
        let rs = st.lam(motive, BI::Default, motive_ty, rs);
        let induct = Const { name: n, lparams: vec![], ty: ty1, unsafe_: false,
            kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![n], ctors: vec![z, s], is_rec: true, reflexive: false, nnested: 0 } };
        let cz = Const { name: z, lparams: vec![], ty: z_ty, unsafe_: false, kind: Kind::Ctor { induct: n, cidx: 0, nparams: 0, nfields: 0 } };
        let cs = Const { name: s, lparams: vec![], ty: s_ty, unsafe_: false, kind: Kind::Ctor { induct: n, cidx: 1, nparams: 0, nfields: 1 } };
        let cr = Const { name: rec, lparams: vec![u], ty: rec_ty, unsafe_: false, kind: Kind::Rec { all: vec![n], nparams: 0, nindices: 0, nmotives: 1, nminors: 2,
            rules: vec![RecRule { ctor: z, nfields: 0, rhs: rz }, RecRule { ctor: s, nfields: 1, rhs: rs }], k: false } };
        let two = st.names.of("Nt.two");
        let one_val = st.app(sc, zc);
        let two_val = st.app(sc, one_val);
        let def = Const { name: two, lparams: vec![], ty: nt, unsafe_: false, kind: Kind::Def { value: two_val, hints: Hints::Regular(1), all: Block::Alone, partial: false } };
        let bytes = module_fragment(&st, &[&induct, &cz, &cs, &cr, &def]);
        let text = String::from_utf8(bytes.clone()).unwrap();
        assert_eq!(text.lines().filter(|l| l.contains("\"inductive\"")).count(), 1, "{text}");
        // The kernel's trusted reader, the one its bootstrap sections read fragments with, takes the fragment.
        let dir = std::env::temp_dir().join(format!("leap-fragment-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("fragment.ndjson");
        std::fs::write(&path, &bytes).unwrap();
        leap_kernel::snapshot::create(&path).unwrap_or_else(|e| panic!("{e}\n{text}"));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
