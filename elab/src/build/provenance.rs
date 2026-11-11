//! Proof checking applies to original module declarations. Exported-as-axiom views are visibility data, not
//! declarations submitted to the kernel or written in the module's binary output.
use crate::env::{Const, Kind, Store};
use serde_json::{Value, json};

/// Called only after the module's original declarations have passed the kernel transaction. Empty modules may
/// reach the writer without a loaded kernel; their proof-check evidence remains unchecked.
pub fn report(st: &Store, consts: &[&Const], visibility: &Value, kernel_loaded: bool) -> Value {
    let mut theorems = Vec::new();
    let mut axioms = Vec::new();
    let mut seen = rustc_hash::FxHashSet::default();
    for c in consts {
        if !seen.insert(c.name) {
            continue;
        }
        let name = crate::run::name_json(&st.names, c.name);
        match c.kind {
            Kind::Thm { .. } => {
                let exported = if visibility["unknown"].as_array().is_some_and(|a| a.contains(&name)) {
                    "unchecked"
                } else if visibility["absent"].as_array().is_some_and(|a| a.contains(&name)) {
                    "absent"
                } else if visibility["axioms"].as_array().is_some_and(|a| a.contains(&name)) {
                    "axiom"
                } else {
                    "as-is"
                };
                theorems.push(json!({"name": name, "exportedAs": exported}));
            }
            Kind::Axiom => axioms.push(name),
            _ => {}
        }
    }
    json!({"checker": "leap-kernel", "status": if !kernel_loaded { "unchecked" } else if theorems.is_empty() { "vacuous" } else { "passed" },
        "declarations": "original", "theoremBodies": "retained-in-module-bin", "theorems": theorems, "originalAxiomDeclarations": axioms})
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::ToKernel;
    use leap_kernel::parse::Input;
    use std::num::NonZeroUsize;

    fn axiom(st: &mut Store, name: &str, ty: crate::expr::Expr) -> Const {
        Const { name: st.names.of(name), lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }
    }

    #[test]
    fn axiom_export_view_keeps_original_proof_in_output_and_kernel_check() {
        let mut st = Store::empty();
        let prop = st.prop();
        let p = axiom(&mut st, "P", prop);
        let q = axiom(&mut st, "Q", prop);
        let pty = st.cnst(p.name, &[]);
        let qty = st.cnst(q.name, &[]);
        let hq = axiom(&mut st, "hq", qty);
        let proof = st.cnst(hq.name, &[]);
        let bad = Const { name: st.names.of("bad"), lparams: vec![], ty: pty, kind: Kind::Thm { value: proof }, unsafe_: false };
        let visibility = json!({"module": true, "absent": [], "axioms": [crate::run::name_json(&st.names, bad.name)], "unknown": []});
        let bin = super::super::write::Writer::module(&st, &[&bad]);
        let (read, cs) = crate::ingest::read_module(Store::empty(), &bin);
        assert!(matches!(cs[0].kind, Kind::Thm { .. }));
        assert_eq!(read.names.display(cs[0].name), "bad");
        assert_eq!(report(&st, &[&bad], &visibility, false)["status"], "unchecked");
        let mut k = Input::new(NonZeroUsize::MIN);
        let mut to = ToKernel::new();
        to.constants(&st, &mut k, &[&p, &q, &hq]).unwrap();
        // The actual driver/kernel conversion receives the original theorem, independent of its public view.
        assert!(to.constants(&st, &mut k, &[&bad]).is_err());
        to.reset();
        let hp = axiom(&mut st, "hp", pty);
        to.constants(&st, &mut k, &[&hp]).unwrap();
        let good = Const { kind: Kind::Thm { value: st.cnst(hp.name, &[]) }, ..bad.clone() };
        to.constants(&st, &mut k, &[&good]).unwrap();
        let r = report(&st, &[&good], &visibility, true);
        assert_eq!(r["status"], "passed");
        assert_eq!(r["theorems"][0]["exportedAs"], "axiom");
        assert_eq!(r["originalAxiomDeclarations"], json!([]));
        // Already checked declarations cannot conceal a different, invalid proof under the same name.
        assert!(to.constants(&st, &mut k, &[&bad]).is_err());
    }

    #[test]
    fn original_axiom_is_an_assumption_not_a_checked_theorem() {
        let mut st = Store::empty();
        let prop = st.prop();
        let a = axiom(&mut st, "assumption", prop);
        let r = report(&st, &[&a], &json!({"absent": [], "axioms": [], "unknown": []}), true);
        assert_eq!(r["status"], "vacuous");
        assert_eq!(r["theorems"], json!([]));
        assert_eq!(r["originalAxiomDeclarations"], json!([["assumption"]]));
    }
}
