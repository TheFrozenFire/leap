//! File-build evidence independent of the exact auxiliary diagnostic (bench/file-build.md).
//! Structural checks are sufficient evidence for the represented exports; a difference is not a proof of
//! semantic incompatibility. Export coverage is explicit, so incomplete evidence cannot pass the milestone.
use super::equiv;
use crate::env::{Const, Kind, Store};
use crate::expr::{E, Expr};
use crate::modules::Exported;
use crate::name::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Outcome {
    Passed,
    Different,
    Unchecked,
}

impl Outcome {
    /// A difference takes precedence over missing evidence. Only all passed evidence passes.
    pub fn combine(self, other: Self) -> Self {
        match (self, other) {
            (Self::Different, _) | (_, Self::Different) => Self::Different,
            (Self::Unchecked, _) | (_, Self::Unchecked) => Self::Unchecked,
            _ => Self::Passed,
        }
    }
}

#[derive(Serialize)]
pub struct Check {
    pub status: Outcome,
    pub detail: &'static str,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Difference {
    pub name: String,
    pub change: String,
    pub class: &'static str,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Evidence {
    pub status: Outcome,
    pub checks: BTreeMap<&'static str, Check>,
    pub differences: Vec<Difference>,
    pub private_proof_differences: usize,
}

struct Visibility<'a> {
    module: bool,
    absent: &'a [Value],
    axioms: &'a [Value],
    unknown: &'a [Value],
}

impl<'a> Visibility<'a> {
    fn read(v: &'a Value) -> Option<Self> {
        Some(Self {
            module: v["module"].as_bool()?,
            absent: v["absent"].as_array()?,
            axioms: v["axioms"].as_array()?,
            unknown: v.get("unknown").and_then(Value::as_array).map_or(&[], Vec::as_slice),
        })
    }
    fn form(&self, st: &Store, n: Name) -> Option<Exported> {
        let n = crate::run::name_json(&st.names, n);
        if self.unknown.contains(&n) {
            return None;
        }
        Some(if !self.module {
            Exported::AsIs
        } else if self.absent.contains(&n) {
            Exported::Absent
        } else if self.axioms.contains(&n) {
            Exported::Axiom
        } else {
            Exported::AsIs
        })
    }
}

/// The actual exported forms, including adopted constants; unknown ownership remains explicit.
pub fn visibility(m: &crate::meta::Meta, consts: &[&Const]) -> Value {
    let mut absent = Vec::new();
    let mut axioms = Vec::new();
    let mut unknown = Vec::new();
    for c in consts {
        let form = m.modules.as_ref().and_then(|ms| {
            let (i, _) = m.env.get_indexed(c.name)?;
            ms.exported_form(ms.current?, i)
        });
        let n = crate::run::name_json(&m.st.names, c.name);
        match form {
            Some(Exported::Absent) => absent.push(n),
            Some(Exported::Axiom) => axioms.push(n),
            Some(Exported::AsIs) => {}
            None => unknown.push(n),
        }
    }
    json!({"module": true, "absent": absent, "axioms": axioms, "unknown": unknown})
}

/// Parser-extension entries in import order. Import access flags are checked separately from this model.
pub fn parser_entries(names: &crate::name::Names, module: &crate::parse::state::Module) -> Value {
    use crate::parse::{engine::Behavior, state::Entry};
    let n = |n| crate::run::name_json(names, n);
    Value::Array(
        module
            .entries
            .iter()
            .map(|(scope, e)| {
                let mut v = match e {
                    Entry::Token(t) => json!({"token": t.as_ref()}),
                    Entry::Kind(k) => json!({"kind": n(*k)}),
                    Entry::Category { cat, decl, behavior } => json!({"category": n(*cat), "decl": n(*decl), "behavior": match behavior {
                        Behavior::Default => "default", Behavior::Symbol => "symbol", Behavior::Both => "both",
                    }}),
                    Entry::Parser { cat, decl, prio } => json!({"parser": n(*decl), "cat": n(*cat), "prio": prio}),
                };
                if let Some(ns) = scope {
                    v["scoped"] = n(*ns);
                }
                v
            })
            .collect(),
    )
}

fn expr_refs(st: &Store, root: Expr, seen: &mut FxHashSet<Expr>, refs: &mut FxHashSet<Name>) {
    let mut todo = vec![root];
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        match st.ex.get(e) {
            E::Const(n, _) => {
                refs.insert(n);
            }
            E::Proj(n, _, e) => {
                refs.insert(n);
                todo.push(e);
            }
            E::App(f, x) => todo.extend([f, x]),
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => todo.extend([t, b]),
            E::Let(_, t, v, b, _) => todo.extend([t, v, b]),
            E::MData(_, e) => todo.push(e),
            _ => {}
        }
    }
}

/// All declaration types and computational bodies, including private definitions and recursor rules.
/// Theorem proof bodies may use private proofs: the kernel checks our replacement proofs independently.
fn observable_refs(st: &Store, cs: &[Const]) -> FxHashSet<Name> {
    let mut refs = FxHashSet::default();
    let mut seen = FxHashSet::default();
    for c in cs {
        expr_refs(st, c.ty, &mut seen, &mut refs);
        match &c.kind {
            Kind::Def { value, .. } | Kind::Opaque { value } => expr_refs(st, *value, &mut seen, &mut refs),
            Kind::Rec { all, rules, .. } => {
                refs.extend(all);
                for r in rules {
                    refs.insert(r.ctor);
                    expr_refs(st, r.rhs, &mut seen, &mut refs);
                }
            }
            Kind::Induct { all, ctors, .. } => {
                refs.extend(all);
                refs.extend(ctors);
            }
            Kind::Ctor { induct, .. } => {
                refs.insert(*induct);
            }
            _ => {}
        }
    }
    refs
}

fn mentions(v: &Value, name: &Value, printed: &str) -> bool {
    if v == name {
        return true;
    }
    match v {
        Value::Array(a) => a.iter().any(|v| mentions(v, name, printed)),
        Value::Object(o) => o.iter().any(|(k, v)| k.contains(printed) || mentions(v, name, printed)),
        Value::String(s) => s.contains(printed),
        _ => false,
    }
}

/// Evidence for the captured exports. Full extension coverage and import-access semantics have no certificate
/// in the export format, and remain unchecked even when every represented record agrees.
pub fn compare(
    st: &Store,
    stock: &[Const],
    ours: &[Const],
    r: &equiv::Report,
    stock_visibility: &Value,
    our_visibility: &Value,
    stock_meta: &str,
    our_meta: &str,
    stock_parser: Option<&Value>,
    our_parser: Option<&Value>,
) -> Evidence {
    let sv = Visibility::read(stock_visibility);
    let ov = Visibility::read(our_visibility);
    let srefs = observable_refs(st, stock);
    let orefs = observable_refs(st, ours);
    let meta: Vec<Value> = stock_meta.lines().chain(our_meta.lines()).filter(|l| !l.is_empty()).map(|l| serde_json::from_str(l).expect("an elaboration record")).collect();
    let private = |c: &Const, vis: Option<&Visibility<'_>>, refs: &FxHashSet<Name>| {
        let n = crate::run::name_json(&st.names, c.name);
        let printed = st.names.display(c.name);
        vis.and_then(|v| v.form(st, c.name)) == Some(Exported::Absent)
            && matches!(c.kind, Kind::Thm { .. })
            && !c.unsafe_
            && !refs.contains(&c.name)
            && !srefs.contains(&c.name)
            && !orefs.contains(&c.name)
            && stock_parser.is_some()
            && our_parser.is_some()
            && !meta.iter().chain(stock_parser).chain(our_parser).any(|v| mentions(v, &n, &printed))
    };
    let sb: FxHashMap<_, _> = stock.iter().map(|c| (c.name, c)).collect();
    let ob: FxHashMap<_, _> = ours.iter().map(|c| (c.name, c)).collect();
    let renamed: FxHashMap<_, _> = r.renamed.iter().copied().collect();
    let mut differences = Vec::new();
    let mut private_proof_differences = 0;
    let mut declaration_differences = 0;
    for (n, change, a, b) in r
        .missing
        .iter()
        .map(|n| (*n, "missing", sb.get(n).copied(), None))
        .chain(r.extra.iter().map(|n| (*n, "extra", None, ob.get(n).copied())))
        .chain(r.differ.iter().map(|(n, f)| (*n, *f, sb.get(n).copied(), ob.get(renamed.get(n).unwrap_or(n)).copied())))
    {
        let forms_known = a.is_none_or(|c| sv.as_ref().and_then(|v| v.form(st, c.name)).is_some()) && b.is_none_or(|c| ov.as_ref().and_then(|v| v.form(st, c.name)).is_some());
        let class = if a.is_none_or(|c| private(c, sv.as_ref(), &srefs)) && b.is_none_or(|c| private(c, ov.as_ref(), &orefs)) {
            private_proof_differences += 1;
            "private-proof-only-in-captured-exports"
        } else {
            declaration_differences += 1;
            if !forms_known {
                "visibility-unchecked"
            } else if a.is_some_and(|c| sv.as_ref().and_then(|v| v.form(st, c.name)) != Some(Exported::Absent))
                || b.is_some_and(|c| ov.as_ref().and_then(|v| v.form(st, c.name)) != Some(Exported::Absent))
            {
                "public-declaration"
            } else if a.into_iter().chain(b).any(|c| !matches!(c.kind, Kind::Thm { .. })) {
                "private-computational-declaration"
            } else {
                "private-proof-with-observable-or-unchecked-references"
            }
        };
        differences.push(Difference { name: st.names.display(n), change: change.into(), class });
    }
    let mut checks = BTreeMap::new();
    let mut add = |key, status, detail| {
        checks.insert(key, Check { status, detail });
    };
    let mut unknown = sv.is_none() || ov.is_none();
    let project = |cs: &[Const], v: Option<&Visibility<'_>>, unknown: &mut bool| -> Vec<Const> {
        cs.iter()
            .filter_map(|c| match v.and_then(|v| v.form(st, c.name)) {
                Some(Exported::Absent) => None,
                Some(Exported::Axiom) => Some(Const { kind: Kind::Axiom, ..c.clone() }),
                Some(Exported::AsIs) => Some(c.clone()),
                None => {
                    *unknown = true;
                    None
                }
            })
            .collect()
    };
    let sp = project(stock, sv.as_ref(), &mut unknown);
    let op = project(ours, ov.as_ref(), &mut unknown);
    let interface = equiv::declarations(st, &sp, &op, &r.renamed);
    // Distinguish a theorem exported as an axiom from the same declaration exposed as a definition/axiom.
    let mut forms_differ = false;
    for c in stock {
        let n = renamed.get(&c.name).copied().unwrap_or(c.name);
        if let Some(d) = ob.get(&n) {
            if let (Some(a), Some(b)) = (sv.as_ref().and_then(|v| v.form(st, c.name)), ov.as_ref().and_then(|v| v.form(st, d.name))) {
                if a != b {
                    forms_differ = true;
                    differences.push(Difference { name: st.names.display(c.name), change: format!("exported form {a:?} -> {b:?}"), class: "export-visibility" });
                }
            }
        }
    }
    add(
        "publicInterface",
        if unknown {
            Outcome::Unchecked
        } else if interface.equivalent() && !forms_differ {
            Outcome::Passed
        } else {
            Outcome::Different
        },
        "Exported names, forms, universes, types, safety and exposed bodies compare structurally under the diagnostic hygienic renaming; includes public generated declarations.",
    );
    add(
        "declarationContent",
        if declaration_differences == 0 { Outcome::Passed } else { Outcome::Different },
        "All declaration fields compare structurally except theorem proof bodies and classified absent theorems unreferenced by types, computation, captured records or parser entries. A structural difference needs semantic investigation.",
    );
    add(
        "elaborationRecords",
        if r.missing_records.is_empty() && r.extra_records.is_empty() { Outcome::Passed } else { Outcome::Different },
        "The complete captured JSON record multisets agree under the diagnostic hygienic renaming; registrations are retained.",
    );
    add(
        "parserEntries",
        match (stock_parser, our_parser) {
            (Some(a), Some(b)) if equiv::ordered_records(&st.names, a, b, r) => Outcome::Passed,
            (Some(_), Some(_)) => Outcome::Different,
            _ => Outcome::Unchecked,
        },
        "Ordered exported parser entries, including scope, category, declaration, priority and token.",
    );
    add("importAccess", Outcome::Unchecked, "The build uses the stock import layout; independent source-header agreement for public/all/meta flags is not certified.");
    add("extensionCoverage", Outcome::Unchecked, "TermElab's export captures known extensions; completeness against all persistent environment extensions is not certified.");
    let status = checks.values().fold(Outcome::Passed, |s, c| s.combine(c.status));
    Evidence { status, checks, differences, private_proof_differences }
}

/// Full unchanged differential diagnostics, persisted alongside the independent compatibility evidence.
pub fn differential(st: &Store, r: &equiv::Report) -> Value {
    let names = |ns: &[Name]| ns.iter().map(|n| st.names.display(*n)).collect::<Vec<_>>();
    json!({"equivalent": r.equivalent(), "exact": r.exact(), "missing": names(&r.missing), "extra": names(&r.extra),
        "differ": r.differ.iter().map(|(n, f)| json!({"name": st.names.display(*n), "field": f})).collect::<Vec<_>>(),
        "missingRecords": r.missing_records, "extraRecords": r.extra_records,
        "renamed": r.renamed.iter().map(|(a, b)| [st.names.display(*a), st.names.display(*b)]).collect::<Vec<_>>()})
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Fixture {
        st: Store,
        proof: Const,
        public: Const,
        absent: Value,
        exported: Value,
    }
    impl Fixture {
        fn new() -> Self {
            let mut st = Store::empty();
            let p = st.names.of("True");
            let intro = st.names.of("True.intro");
            let ty = st.cnst(p, &[]);
            let value = st.cnst(intro, &[]);
            let proof = Const { name: st.names.of("M._proof_1"), lparams: vec![], ty, kind: Kind::Thm { value }, unsafe_: false };
            let public = Const { name: st.names.of("M.result"), ..proof.clone() };
            let absent = json!({"module": true, "absent": [crate::run::name_json(&st.names, proof.name)], "axioms": []});
            let exported = json!({"module": true, "absent": [], "axioms": []});
            Self { st, proof, public, absent, exported }
        }
        fn check(&self, s: &[Const], o: &[Const], sv: &Value, ov: &Value, sm: &str, om: &str, parser: Option<&Value>) -> Evidence {
            let mut r = equiv::declarations(&self.st, s, o, &[]);
            equiv::records(&self.st.names, sm, om, &mut r);
            compare(&self.st, s, o, &r, sv, ov, sm, om, parser, parser)
        }
    }

    #[test]
    fn absent_theorem_difference_is_classified_without_relaxing_diagnostic() {
        let f = Fixture::new();
        let s = vec![f.proof.clone(), f.public.clone()];
        let o = vec![f.public.clone()];
        let r = equiv::declarations(&f.st, &s, &o, &[]);
        assert!(!r.equivalent());
        let e = f.check(&s, &o, &f.absent, &f.exported, "", "", Some(&json!([])));
        assert_eq!(e.private_proof_differences, 1);
        assert_eq!(e.checks["publicInterface"].status, Outcome::Passed);
        assert_eq!(e.checks["declarationContent"].status, Outcome::Passed);
        assert_eq!(e.status, Outcome::Unchecked); // Missing completeness evidence cannot become a pass.
    }

    #[test]
    fn public_generated_proof_and_equation_lemma_remain_required() {
        let mut f = Fixture::new();
        for name in ["M._proof_1", "M.decodeList.eq_def"] {
            f.proof.name = f.st.names.of(name);
            let e = f.check(&[f.proof.clone()], &[], &f.exported, &f.exported, "", "", Some(&json!([])));
            assert_eq!(e.checks["publicInterface"].status, Outcome::Different);
            assert_eq!(e.private_proof_differences, 0);
            assert_eq!(e.differences[0].class, "public-declaration");
        }
    }

    #[test]
    fn private_computation_and_type_dependencies_cannot_be_discarded() {
        let mut f = Fixture::new();
        let reference = f.st.cnst(f.proof.name, &[]);
        for in_type in [true, false] {
            let mut public = f.public.clone();
            if in_type {
                public.ty = reference;
            } else {
                public.kind = Kind::Def { value: reference, hints: crate::env::Hints::Opaque };
            }
            let e = f.check(&[f.proof.clone(), public.clone()], &[public], &f.absent, &f.exported, "", "", Some(&json!([])));
            assert_eq!(e.private_proof_differences, 0);
            assert_eq!(e.checks["declarationContent"].status, Outcome::Different);
        }
        let mut computational = f.proof.clone();
        computational.kind = Kind::Def { value: f.public.value().unwrap(), hints: crate::env::Hints::Opaque };
        let e = f.check(&[computational], &[], &f.absent, &f.exported, "", "", Some(&json!([])));
        assert_eq!(e.differences[0].class, "private-computational-declaration");
    }

    #[test]
    fn registrations_and_parser_references_protect_private_proofs() {
        let f = Fixture::new();
        let n = crate::run::name_json(&f.st.names, f.proof.name);
        let record = format!("{}\n", json!({"simp": ["simp"], "proof": n}));
        let e = f.check(&[f.proof.clone()], &[], &f.absent, &f.exported, &record, "", Some(&json!([])));
        assert_eq!(e.private_proof_differences, 0);
        assert_eq!(e.checks["elaborationRecords"].status, Outcome::Different);
        let e = f.check(&[f.proof.clone()], &[], &f.absent, &f.exported, "", "", Some(&json!([{"parser": n}])));
        assert_eq!(e.private_proof_differences, 0);
        let e = f.check(&[f.proof.clone()], &[], &f.absent, &f.exported, "", "", None);
        assert_eq!(e.private_proof_differences, 0);
        assert_eq!(e.checks["parserEntries"].status, Outcome::Unchecked);
    }

    #[test]
    fn visibility_changes_are_independent_of_constant_equivalence() {
        let f = Fixture::new();
        let cs = vec![f.proof.clone()];
        assert!(equiv::declarations(&f.st, &cs, &cs, &[]).equivalent());
        let axiom = json!({"module": true, "absent": [], "axioms": [crate::run::name_json(&f.st.names, f.proof.name)]});
        let e = f.check(&cs, &cs, &axiom, &f.exported, "", "", Some(&json!([])));
        assert_eq!(e.checks["publicInterface"].status, Outcome::Different);
        assert_eq!(e.differences[0].class, "export-visibility");
        let e = f.check(&cs, &cs, &Value::Null, &f.exported, "", "", Some(&json!([])));
        assert_eq!(e.checks["publicInterface"].status, Outcome::Unchecked);
    }

    #[test]
    fn parser_order_and_scope_and_metadata_multiplicity_matter() {
        let f = Fixture::new();
        let mut r = equiv::Report::default();
        equiv::records(&f.st.names, "{\"namespace\":[\"M\"]}\n{\"namespace\":[\"M\"]}\n", "{\"namespace\":[\"M\"]}\n", &mut r);
        assert_eq!(r.missing_records.len(), 1);
        let s = json!([{"token": "foo"}, {"token": "bar", "scoped": ["M"]}]);
        let o = json!([{"token": "bar", "scoped": ["M"]}, {"token": "foo"}]);
        let e = compare(&f.st, &[], &[], &r, &f.exported, &f.exported, "", "", Some(&s), Some(&o));
        assert_eq!(e.checks["parserEntries"].status, Outcome::Different);
    }

    #[test]
    fn unchecked_chain_never_passes() {
        assert_eq!(Outcome::Passed.combine(Outcome::Unchecked), Outcome::Unchecked);
        assert_eq!(Outcome::Unchecked.combine(Outcome::Different), Outcome::Different);
    }
}
