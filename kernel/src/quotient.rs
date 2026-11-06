use crate::{
    check::{Checker, Result},
    env::*,
    ingest::exactly,
    json::Value,
    parse::*,
    term::*,
};
pub fn add(input: &mut Input, v: Value<'_>) -> Result<()> {
    input.checks = crate::nbe::Store::default();
    exactly(v, &["name", "levelParams", "type", "kind"])?;
    let kind = v.field("kind")?.as_str()?;
    let kind = &*kind;
    let d = input.base_decl(v, Kind::Quot(kind.into()))?;
    let expected = match kind {
        "type" => "Quot",
        "ctor" => "Quot.mk",
        "lift" => "Quot.lift",
        "ind" => "Quot.ind",
        _ => return Err("unknown quotient kind".into()),
    };
    if input.env.names[d.name as usize].as_ref() != expected {
        return Err("invalid quotient name".into());
    }
    // Quotient package types are built from the primitive dependent type operations.
    let count = if kind == "lift" { 2 } else { 1 };
    if d.params.len() != count {
        return Err("quotient universe arity".into());
    }
    let u = input.t.level(Univ::Param(d.params[0]));
    let v = if count == 2 {
        input.t.level(Univ::Param(d.params[1]))
    } else {
        0
    };
    let quot = input.env.name("Quot");
    let mk = input.env.name("Quot.mk");
    let eq = input.env.name("Eq");
    let eq_info = input.env.get(eq)?;
    let Kind::Inductive {
        ctors,
        params: 2,
        indices: 1,
        ..
    } = &eq_info.kind
    else {
        return Err("quotient package requires the primitive Eq inductive".into());
    };
    if eq_info.params.len() != 1 || ctors.len() != 1 {
        return Err("quotient package requires the primitive Eq signature".into());
    }
    let eq_ctor = input.env.get(ctors[0])?;
    let eu = input.t.level(Univ::Param(eq_info.params[0]));
    let mut eqcheck = Checker::new(
        &mut input.t,
        &input.env,
        &mut input.checks,
        eq_info.params.clone(),
    );
    let sort = eqcheck.t.node(Node::Sort(eu));
    let prop = eqcheck.t.node(Node::Sort(0));
    let a = eqcheck.local(sort, None);
    let x = eqcheck.local(a, None);
    let y = eqcheck.local(a, None);
    let expected_eq = eqcheck.bind(&[a, x, y], prop, false);
    if !eqcheck.t.same_structure(expected_eq, eq_info.ty) {
        return Err("quotient package Eq type mismatch".into());
    }
    let ef = eqcheck.t.constant(eq, &[eu]);
    let et = eqcheck.t.apps(ef, &[a, x, x]);
    let expected_ctor = eqcheck.bind(&[a, x], et, false);
    let actual_ctor = eqcheck
        .t
        .instantiate_levels(eq_ctor.ty, &eq_ctor.params, &[eu]);
    if !eqcheck.t.same_structure(expected_ctor, actual_ctor) {
        return Err("quotient package Eq constructor type mismatch".into());
    }
    drop(eqcheck);
    let mut ck = Checker::new(
        &mut input.t,
        &input.env,
        &mut input.checks,
        d.params.clone(),
    );
    let su = ck.t.node(Node::Sort(u));
    let prop = ck.t.node(Node::Sort(0));
    let alpha = ck.local(su, None);
    let a = ck.local(alpha, None);
    let b = ck.local(alpha, None);
    let rt = ck.bind(&[a, b], prop, false);
    let rel = ck.local(rt, None);
    let q = ck.t.constant(quot, &[u]);
    let q = ck.t.apps(q, &[alpha, rel]);
    let expected = match kind {
        "type" => ck.bind(&[alpha, rel], su, false),
        "ctor" => ck.bind(&[alpha, rel, a], q, false),
        "lift" => {
            let sv = ck.t.node(Node::Sort(v));
            let beta = ck.local(sv, None);
            let ft = ck.bind(&[a], beta, false);
            let f = ck.local(ft, None);
            let rab = ck.t.apps(rel, &[a, b]);
            let h = ck.local(rab, None);
            let fa = ck.t.app(f, a);
            let fb = ck.t.app(f, b);
            let eq = ck.t.constant(eq, &[v]);
            let eq = ck.t.apps(eq, &[beta, fa, fb]);
            let ht = ck.bind(&[a, b, h], eq, false);
            let h = ck.local(ht, None);
            let x = ck.local(q, None);
            ck.bind(&[alpha, rel, beta, f, h, x], beta, false)
        }
        "ind" => {
            let x = ck.local(q, None);
            let bt = ck.bind(&[x], prop, false);
            let beta = ck.local(bt, None);
            let ctor = ck.t.constant(mk, &[u]);
            let ctor = ck.t.apps(ctor, &[alpha, rel, a]);
            let ba = ck.t.app(beta, ctor);
            let ht = ck.bind(&[a], ba, false);
            let h = ck.local(ht, None);
            let x = ck.local(q, None);
            let bx = ck.t.app(beta, x);
            ck.bind(&[alpha, rel, beta, h, x], bx, false)
        }
        _ => unreachable!(),
    };
    if !ck.defeq(d.ty, expected)? {
        return Err("quotient declaration type mismatch".into());
    }
    ck.infer_sort(d.ty, true)?;
    drop(ck);
    input.env.insert(d)
}
