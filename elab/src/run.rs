//! The corpus driver: elaborate each declaration of the term-elab corpus and
//! write the gate's fragments and per-declaration results.
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::decl::{AuxKind, DeclKind};
use crate::export::Writer;
use crate::expr::{BI, Expr};
use crate::meta::Ex;
use crate::name::Name;
use crate::syntax;
use serde::Deserialize;
use serde_json::{Value, json};
use std::io::{BufRead, Write};

pub struct Options {
    pub only: Option<Vec<usize>>,
    pub verbose: bool,
    /// Whether each declaration sees its module's environment (`Meta::enter_module`) rather than the snapshot's.
    pub module_env: bool,
}

pub fn run(e: &mut Elab<crate::meta::Meta>, corpus: &str, out_dir: &str, opts: &Options) {
    std::fs::create_dir_all(out_dir).expect("out dir");
    crate::elab::lean_meta::preload::<crate::meta::Meta>();
    let lines: Vec<String> = std::io::BufReader::new(std::fs::File::open(corpus).expect("corpus")).lines().map(|l| l.unwrap()).collect();
    let mut frag = std::io::BufWriter::new(std::fs::File::create(format!("{out_dir}/fragments.ndjson")).unwrap());
    let mut res = std::io::BufWriter::new(std::fs::File::create(format!("{out_dir}/elab.jsonl")).unwrap());
    let mut total_instr = 0u64;
    let mut ok = 0;
    let mut n = 0;
    for (i, line) in lines.iter().enumerate() {
        if let Some(only) = &opts.only
            && !only.contains(&i)
        {
            continue;
        }
        n += 1;
        // Syntax trees nest deeper than serde_json's default limit.
        let mut de = serde_json::Deserializer::from_str(line);
        de.disable_recursion_limit();
        let v = Value::deserialize(&mut de).unwrap();
        let target = syntax::name_of_json(&mut e.m.st().names, &v["name"]);
        let module = crate::info::name(&mut e.m.st().names, &Value::Array(
            v["module"].as_str().unwrap().split('.').map(|s| Value::String(s.into())).collect(),
        ));
        let preamble: Vec<syntax::Syntax> = v["preamble"].as_array().unwrap().iter().map(|p| syntax::of_json(&mut e.m.st().names, p)).collect();
        let decl = syntax::of_json(&mut e.m.st().names, &v["decl"]);
        crate::elab::lean_meta::end_declaration::<crate::meta::Meta>();
        e.reset();
        crate::stack::take_exceeded();
        if opts.module_env && e.module != module {
            e.m.enter_module(module);
            let view = e.m.module_view();
            crate::elab::lean_meta::enter_module(e, &view);
            // Theorems made of constants under one module's entries.
            e.simp_const_thms.clear();
        }
        e.module = module;
        let mut hidden = vec![target];
        if let Some(aux) = v["aux"].as_array() {
            hidden.extend(aux.iter().map(|a| syntax::name_of_json(&mut e.m.st().names, a)));
        }
        e.m.set_hidden(&hidden);
        e.decl_name = target;
        e.aux_name_base = target;
        e.aux_name_idx = 1;
        // Lean's `elabMutualDef`: a private declaration is elaborated outside the exporting context.
        e.exporting = e.m.st_ref().names.display(e.m.st_ref().names.root(target)) != "_private";
        e.module_file = v["moduleFile"].as_bool().unwrap_or(false);
        e.module_matchers = v["matchers"].as_array().map_or(Vec::new(), |ms| ms.iter().map(|m| syntax::name_of_json(&mut e.m.st().names, m)).collect());
        e.module_aux_lemmas = v["auxLemmas"].as_array().map_or(Vec::new(), |ms| ms.iter().map(|m| syntax::name_of_json(&mut e.m.st().names, m)).collect());
        e.m.qlog_start(i);
        let i0 = crate::instr::count();
        let r = (|| {
            let vars = e.process_preamble(&preamble)?;
            e.m.set_scope(&e.scope.active.clone(), &e.scope.local_instances.clone(), &e.scope.erased_instances.clone());
            if v["predefDev"].as_bool() == Some(true) { e.predef_dev(&hidden) } else { e.elab_declaration(&decl, &vars) }
        })();
        let i1 = crate::instr::count();
        let instr = i1 - i0;
        total_instr += instr;
        let tname = e.m.st().names.display(target);
        let added: Vec<Value> = hidden[1..].iter().map(|&a| name_json(&e.m.st_ref().names, a)).collect();
        let header = |err: Option<String>| json!({"leapGate": {"index": i, "target": v["name"], "aux": added, "error": err}}).to_string();
        match r {
            Ok(mut d) => {
                ok += 1;
                d.ty = e.m.st().strip_mdata(d.ty);
                d.value = e.m.st().strip_mdata(d.value);
                let gate = e.m.st().names.of("leap.gate");
                let me = e.m.st().names.str(gate, &format!("d{i}"));
                let ty_name = e.m.st().names.str(me, "ty");
                let val_name = e.m.st().names.str(me, "val");
                let us: Vec<_> = d.lparams.iter().map(|&p| e.m.st().lv.param(p)).collect();
                let x = e.m.st().cnst(target, &us);
                let check = if !matches!(d.kind, DeclKind::Theorem | DeclKind::Opaque) { Some(val_check(e, d.ty, x, d.value)) } else { None };
                let mut aux = std::mem::take(&mut e.aux_decls);
                for a in aux.iter_mut() {
                    a.ty = e.m.st().strip_mdata(a.ty);
                    a.value = e.m.st().strip_mdata(a.value);
                }
                // The stock constant each one stands for: the replay's of that name under its gate name
                // `leap.gate.dI.replay ++ name` when the line has the replay's, otherwise the export's of that name.
                let replay = v.get("replayAux").is_some().then(|| e.m.st().names.str(me, "replay"));
                let aux_parts: Vec<_> = aux
                    .iter()
                    .enumerate()
                    .map(|(k, a)| {
                        let an = e.m.st().names.str(me, &format!("aux{k}"));
                        let an_ty = e.m.st().names.str(an, "ty");
                        let an_val = e.m.st().names.str(an, "val");
                        let us: Vec<_> = a.lparams.iter().map(|&p| e.m.st().lv.param(p)).collect();
                        let reference = match replay {
                            Some(r) => e.m.st().names.append(r, a.name),
                            None => a.name,
                        };
                        let x = e.m.st().cnst(reference, &us);
                        let check = matches!(a.kind, AuxKind::Def(_)).then(|| val_check(e, a.ty, x, a.value));
                        (an, an_ty, an_val, x, check, name_json(&e.m.st_ref().names, a.name))
                    })
                    .collect();
                let mut w = Writer::new(e.m.st_ref(), (1u64 << 40) + ((i as u64) << 28));
                w.line(&header(None));
                // Each auxiliary declaration under its gate name, checked against the stock constant it stands
                // for; the later parts mention it by its gate name, and the target by its own once it is written.
                let write_aux = |w: &mut Writer, k: usize| {
                    let (a, (an, an_ty, an_val, x, check, stock)) = (&aux[k], &aux_parts[k]);
                    w.part(&json!({"leapPart": "aux", "stock": stock}).to_string());
                    match a.kind {
                        AuxKind::Thm => w.thm(*an, &a.lparams, a.ty, a.value),
                        AuxKind::Def(_) => w.def(*an, &a.lparams, a.ty, a.value),
                        AuxKind::Opaque => w.opaque(*an, &a.lparams, a.ty, a.value),
                    }
                    // `auxty : T := @X.{us}`.
                    w.part(r#"{"leapPart":"auxty"}"#);
                    w.def(*an_ty, &a.lparams, a.ty, *x);
                    if let Some((vt, vv)) = check {
                        w.part(r#"{"leapPart":"auxval"}"#);
                        w.thm(*an_val, &a.lparams, *vt, *vv);
                    }
                    w.rename(a.name, *an);
                };
                for k in 0..d.aux_before {
                    write_aux(&mut w, k);
                }
                w.part(r#"{"leapPart":"decl"}"#);
                match d.kind {
                    DeclKind::Theorem => w.thm(me, &d.lparams, d.ty, d.value),
                    DeclKind::Opaque => w.opaque(me, &d.lparams, d.ty, d.value),
                    _ => w.def(me, &d.lparams, d.ty, d.value),
                }
                // `ty : T := @X.{us}`.
                w.part(r#"{"leapPart":"ty"}"#);
                w.def(ty_name, &d.lparams, d.ty, x);
                if let Some((vt, vv)) = check {
                    // `val : ∀ P : T → Prop, P X → P v := fun P h => h`.
                    w.part(r#"{"leapPart":"val"}"#);
                    w.thm(val_name, &d.lparams, vt, vv);
                }
                w.rename(target, me);
                for k in d.aux_before..aux.len() {
                    write_aux(&mut w, k);
                }
                frag.write_all(w.out.as_bytes()).unwrap();
                frag.flush().unwrap();
                let core = crate::elab::lean_meta::core_tactics_json(&crate::elab::lean_meta::take_core_tactics::<crate::meta::Meta>());
                let r = json!({"index": i, "name": tname, "ok": true, "instructions": instr, "coreTactics": core});
                writeln!(res, "{r}").unwrap();
                res.flush().unwrap();
                if opts.verbose {
                    eprintln!("[{i}] ok {tname} ({} M) : {}", instr / 1_000_000, crate::pp::pp(&e.m, d.ty, 40));
                }
            }
            Err(x) => {
                let msg = match x {
                    _ if crate::stack::take_exceeded() => "declined: recursion depth".to_string(),
                    Ex::Error(s) => s,
                    Ex::Postpone => "postponed".to_string(),
                    Ex::Stuck => "stuck".to_string(),
                    Ex::AutoBound(n) => format!("unknown identifier '{}'", e.m.st().names.display(n)),
                };
                frag.write_all(header(Some(msg.clone())).as_bytes()).unwrap();
                frag.write_all(b"\n").unwrap();
                frag.flush().unwrap();
                let core = crate::elab::lean_meta::core_tactics_json(&crate::elab::lean_meta::take_core_tactics::<crate::meta::Meta>());
                let r = json!({"index": i, "name": tname, "ok": false, "error": msg, "instructions": instr, "coreTactics": core});
                writeln!(res, "{r}").unwrap();
                res.flush().unwrap();
                if opts.verbose {
                    eprintln!("[{i}] FAIL {tname}: {}", msg.chars().take(300).collect::<String>());
                }
            }
        }
    }
    crate::elab::lean_meta::end_declaration::<crate::meta::Meta>();
    e.m.qlog_finish();
    frag.flush().unwrap();
    res.flush().unwrap();
    eprintln!("elaborated {ok} of {n}; {:.3} G instructions", total_instr as f64 / 1e9);
}

/// A name as the JSON array of its components, as the corpus writes names.
pub fn name_json(names: &crate::name::Names, n: Name) -> Value {
    let mut parts = Vec::new();
    let mut cur = n;
    while cur != Name::ANON {
        parts.push(match names.part(cur) {
            crate::name::Part::Str(s) => Value::String(names.sym_str(s).to_string()),
            crate::name::Part::Num(k) => json!(k),
        });
        cur = names.prefix(cur);
    }
    parts.reverse();
    Value::Array(parts)
}

/// The type and value of `∀ P : T → Prop, P x → P v := fun P h => h`.
fn val_check<C: Core>(e: &mut Elab<C>, t: Expr, x: Expr, v: Expr) -> (Expr, Expr) {
    let st = &mut e.m.st();
    let prop = st.prop();
    let pn = st.names.of("P");
    let hn = st.names.of("h");
    let pt = st.pi(Name::ANON, BI::Default, t, prop);
    // Under binder P (#0): `P x → P v`, with `P` as #0 then #1.
    let p0 = st.bvar(0);
    let px = st.app(p0, x);
    let p1 = st.bvar(1);
    let pv = st.app(p1, v);
    let inner = st.pi(hn, BI::Default, px, pv);
    let ty = st.pi(pn, BI::Default, pt, inner);
    let h0 = st.bvar(0);
    let lam_h = st.lam(hn, BI::Default, px, h0);
    let val = st.lam(pn, BI::Default, pt, lam_h);
    (ty, val)
}
