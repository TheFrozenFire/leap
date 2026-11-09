//! The equivalence check of a file build (bench/file-build.md): a module's output from our stack against stock's
//! export of the same module. Both are read into one store, so that equal terms are one term. The constants must be
//! the same names, private and auxiliary ones included, with the same universe parameters, kinds and fields, the
//! same types, and the same values for all but theorems; the elaboration-data records (`TermElab.lean meta`) must be
//! the same set.
use crate::env::{Const, Kind, Store};
use crate::name::Name;
use rustc_hash::FxHashMap;

/// How a module's output differs from stock's.
#[derive(Default)]
pub struct Report {
    /// Constants stock's module has and ours does not.
    pub missing: Vec<Name>,
    /// Constants ours has and stock's does not.
    pub extra: Vec<Name>,
    /// Constants of both that differ, with the first field that does.
    pub differ: Vec<(Name, &'static str)>,
    /// Elaboration-data records stock's has and ours does not.
    pub missing_records: Vec<String>,
    /// Elaboration-data records ours has and stock's does not.
    pub extra_records: Vec<String>,
}

impl Report {
    pub fn equivalent(&self) -> bool {
        self.missing.is_empty()
            && self.extra.is_empty()
            && self.differ.is_empty()
            && self.missing_records.is_empty()
            && self.extra_records.is_empty()
    }
}

/// The first field in which `a` and `b`, constants of one name in one store, differ.
fn difference(a: &Const, b: &Const) -> Option<&'static str> {
    if a.lparams != b.lparams {
        return Some("universe parameters");
    }
    if a.ty != b.ty {
        return Some("type");
    }
    let same = match (&a.kind, &b.kind) {
        (Kind::Axiom, Kind::Axiom) => true,
        (Kind::Def { value: v, hints: h }, Kind::Def { value: w, hints: g }) => {
            if v != w {
                return Some("value");
            }
            if h != g {
                return Some("reducibility hints");
            }
            true
        }
        // A theorem's value is its proof, which may differ.
        (Kind::Thm { .. }, Kind::Thm { .. }) => true,
        (Kind::Opaque { value: v }, Kind::Opaque { value: w }) => {
            if v != w {
                return Some("value");
            }
            true
        }
        (Kind::Quot(x), Kind::Quot(y)) => x == y,
        (
            Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested },
            Kind::Induct { nparams: p, nindices: i, all: a2, ctors: c2, is_rec: r, reflexive: f, nnested: n },
        ) => (nparams, nindices, all, ctors, is_rec, reflexive, nnested) == (p, i, a2, c2, r, f, n),
        (Kind::Ctor { induct, cidx, nparams, nfields }, Kind::Ctor { induct: d, cidx: c, nparams: p, nfields: f }) => {
            (induct, cidx, nparams, nfields) == (d, c, p, f)
        }
        (
            Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k },
            Kind::Rec { all: a2, nparams: p, nindices: i, nmotives: m, nminors: n, rules: r2, k: k2 },
        ) => {
            (all, nparams, nindices, nmotives, nminors, k) == (a2, p, i, m, n, k2)
                && rules.len() == r2.len()
                && rules.iter().zip(r2).all(|(x, y)| (x.ctor, x.nfields, x.rhs) == (y.ctor, y.nfields, y.rhs))
        }
        _ => return Some("kind"),
    };
    if !same {
        return Some("kind's fields");
    }
    (a.unsafe_ != b.unsafe_).then_some("safety")
}

/// The check of the constants: `stock` and `ours` are module outputs in the binary form of the per-module export.
pub fn constants(st: Store, stock: &[u8], ours: &[u8]) -> (Store, Report) {
    let (st, s) = crate::ingest::read_module(st, stock);
    let (st, o) = crate::ingest::read_module(st, ours);
    let ours: FxHashMap<Name, &Const> = o.iter().map(|c| (c.name, c)).collect();
    let stock: FxHashMap<Name, &Const> = s.iter().map(|c| (c.name, c)).collect();
    let mut r = Report::default();
    for c in &s {
        match ours.get(&c.name) {
            None => r.missing.push(c.name),
            Some(d) => {
                if let Some(f) = difference(c, d) {
                    r.differ.push((c.name, f));
                }
            }
        }
    }
    r.extra = o.iter().filter(|c| !stock.contains_key(&c.name)).map(|c| c.name).collect();
    (st, r)
}

/// `v` as JSON with each object's keys in order.
fn canonical(v: &serde_json::Value) -> String {
    match v {
        serde_json::Value::Object(o) => {
            let mut ks: Vec<&String> = o.keys().collect();
            ks.sort();
            let fields: Vec<String> = ks.iter().map(|k| format!("{}:{}", serde_json::Value::String((*k).clone()), canonical(&o[*k]))).collect();
            format!("{{{}}}", fields.join(","))
        }
        serde_json::Value::Array(a) => format!("[{}]", a.iter().map(canonical).collect::<Vec<_>>().join(",")),
        _ => v.to_string(),
    }
}

/// The check of the elaboration-data records, JSON lines compared as values.
pub fn records(stock: &str, ours: &str, r: &mut Report) {
    let set = |s: &str| -> FxHashMap<String, usize> {
        let mut m = FxHashMap::default();
        for l in s.lines().filter(|l| !l.is_empty()) {
            let v: serde_json::Value = serde_json::from_str(l).expect("a JSON record");
            *m.entry(canonical(&v)).or_default() += 1;
        }
        m
    };
    let (a, b) = (set(stock), set(ours));
    for (k, &n) in &a {
        for _ in b.get(k).copied().unwrap_or(0)..n {
            r.missing_records.push(k.clone());
        }
    }
    for (k, &n) in &b {
        for _ in a.get(k).copied().unwrap_or(0)..n {
            r.extra_records.push(k.clone());
        }
    }
}
