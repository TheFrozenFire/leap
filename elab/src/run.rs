//! The corpus driver: elaborate each declaration of the term-elab corpus, write its result, and check it with the
//! gate (`crate::gate`). With `LEAP_RUN_FROM` set (by the gate's restart), it goes on from that corpus line, appending
//! to the results.
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::decl::{AuxKind, DeclKind};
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

pub fn run(e: &mut Elab<crate::meta::Meta>, corpus: &str, export: &str, out_dir: &str, opts: &Options) {
    std::fs::create_dir_all(out_dir).expect("out dir");
    let from: usize = std::env::var("LEAP_RUN_FROM").ok().map_or(0, |v| v.parse().expect("LEAP_RUN_FROM"));
    let mut gated = crate::gate::Gate::new(std::path::Path::new(export), std::path::Path::new(&format!("{out_dir}/gate.jsonl")), from > 0);
    crate::elab::lean_meta::preload::<crate::meta::Meta>();
    let lines: Vec<String> = std::io::BufReader::new(std::fs::File::open(corpus).expect("corpus")).lines().map(|l| l.unwrap()).collect();
    let results = format!("{out_dir}/elab.jsonl");
    let file = if from > 0 { std::fs::OpenOptions::new().append(true).open(&results) } else { std::fs::File::create(&results) };
    let mut res = std::io::BufWriter::new(file.expect("elab.jsonl"));
    let mut total_instr = 0u64;
    let mut ok = 0;
    let mut n = 0;
    let profiling = std::env::var_os("LEAP_PROFILE_BUILD").is_some();
    for (i, line) in lines.iter().enumerate() {
        if i < from || opts.only.as_ref().is_some_and(|only| !only.contains(&i)) {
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
        let decl = strip_attributes(&decl);
        crate::elab::lean_meta::end_declaration::<crate::meta::Meta>();
        e.reset();
        // Each declaration is a command of the replay: its own heartbeat budget.
        e.m.begin_heartbeats();
        crate::stack::take_exceeded();
        if opts.module_env && e.module != module {
            e.m.enter_module(module);
            let (view, order) = (e.m.module_view(), e.m.module_import_order());
            crate::elab::lean_meta::enter_module(e, &view, &order);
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
        // The replay this line is checked against imports the module, whose `mkAuxLemma` cache is not in its
        // `.olean`: the declaration starts from an empty cache.
        e.module_aux_lemmas = Vec::new();
        e.m.qlog_start(i);
        if opts.module_env { e.m.inst_trie.prepare_reads(); }
        if profiling { profile_declaration(i, true); }
        let i0 = crate::instr::count();
        let r = (|| {
            let vars = e.process_preamble(&preamble)?;
            e.m.set_scope(&e.scope.active.clone(), &e.scope.local_instances.clone(), &e.scope.erased_instances.clone());
            if v["predefDev"].as_bool() == Some(true) {
                e.predef_dev(&hidden)
            } else {
                // Outside the header and body, on the command's name generator, as a file build elaborates it.
                e.command_aux_name_idx = 1;
                e.with_command_aux_names(|e| e.elab_declaration(&decl, &vars))
            }
        })();
        let i1 = crate::instr::count();
        if profiling { profile_declaration(i, false); }
        let instr = i1 - i0;
        total_instr += instr;
        let tname = e.m.st().names.display(target);
        let replay = v.get("replayAux").map(|r| r.as_array().expect("replayAux").as_slice());
        let block = |error: Option<String>, steps: Vec<crate::gate::Step>| crate::gate::Block { index: i, target, aux: &hidden[1..], error, steps, replay };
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
                        (an, an_ty, an_val, x, check)
                    })
                    .collect();
                use crate::gate::{Part, Step, decl};
                let mut steps = Vec::new();
                // Each auxiliary declaration under its gate name, checked against the stock constant it stands
                // for; the later parts mention it by its gate name, and the target by its own once it is declared.
                let aux_steps = |steps: &mut Vec<Step>, k: usize| {
                    let (a, (an, an_ty, an_val, x, check)) = (&aux[k], &aux_parts[k]);
                    steps.push(Step::Part("aux", Some(a.name)));
                    let kind = match a.kind {
                        AuxKind::Thm | AuxKind::ExposedThm => Part::Thm,
                        AuxKind::Def(_) => Part::Def,
                        AuxKind::Opaque => Part::Opaque,
                    };
                    steps.push(Step::Decl(decl(*an, &a.lparams, a.ty, a.value, kind)));
                    // `auxty : T := @X.{us}`.
                    steps.push(Step::Part("auxty", None));
                    steps.push(Step::Decl(decl(*an_ty, &a.lparams, a.ty, *x, Part::Def)));
                    if let Some((vt, vv)) = check {
                        steps.push(Step::Part("auxval", None));
                        steps.push(Step::Decl(decl(*an_val, &a.lparams, *vt, *vv, Part::Thm)));
                    }
                    steps.push(Step::Rename(a.name, *an));
                };
                for k in 0..d.aux_before {
                    aux_steps(&mut steps, k);
                }
                steps.push(Step::Part("decl", None));
                let kind = match d.kind {
                    DeclKind::Theorem => Part::Thm,
                    DeclKind::Opaque => Part::Opaque,
                    _ => Part::Def,
                };
                steps.push(Step::Decl(decl(me, &d.lparams, d.ty, d.value, kind)));
                // `ty : T := @X.{us}`.
                steps.push(Step::Part("ty", None));
                steps.push(Step::Decl(decl(ty_name, &d.lparams, d.ty, x, Part::Def)));
                if let Some((vt, vv)) = check {
                    // `val : ∀ P : T → Prop, P X → P v := fun P h => h`.
                    steps.push(Step::Part("val", None));
                    steps.push(Step::Decl(decl(val_name, &d.lparams, vt, vv, Part::Thm)));
                }
                steps.push(Step::Rename(target, me));
                for k in d.aux_before..aux.len() {
                    aux_steps(&mut steps, k);
                }
                let core = crate::elab::lean_meta::core_tactics_json(&crate::elab::lean_meta::take_core_tactics::<crate::meta::Meta>());
                let r = json!({"index": i, "name": tname, "ok": true, "instructions": instr, "coreTactics": core});
                writeln!(res, "{r}").unwrap();
                res.flush().unwrap();
                gated.check(e.m.st_ref(), &block(None, steps));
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
                let core = crate::elab::lean_meta::core_tactics_json(&crate::elab::lean_meta::take_core_tactics::<crate::meta::Meta>());
                let r = json!({"index": i, "name": tname, "ok": false, "error": msg, "instructions": instr, "coreTactics": core});
                writeln!(res, "{r}").unwrap();
                res.flush().unwrap();
                gated.check(e.m.st_ref(), &block(Some(msg.clone()), Vec::new()));
                if opts.verbose {
                    eprintln!("[{i}] FAIL {tname}: {}", msg.chars().take(300).collect::<String>());
                }
            }
        }
    }
    crate::elab::lean_meta::end_declaration::<crate::meta::Meta>();
    e.m.qlog_finish();
    res.flush().unwrap();
    eprintln!("elaborated {ok} of {n}; {:.3} G instructions", total_instr as f64 / 1e9);
}

fn profile_declaration(index: usize, entering: bool) {
    let mut clock = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    assert_eq!(unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut clock) }, 0);
    eprintln!("declaration profile: {}.{:09} {} {index}", clock.tv_sec, clock.tv_nsec, if entering { "begin" } else { "end" });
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

/// The declaration as the replay elaborates it (`TermElab.stripForReplay`): without attributes.
fn strip_attributes(d: &syntax::Syntax) -> syntax::Syntax {
    if d.nargs() < 2 || d.arg(0).nargs() < 2 {
        return d.clone();
    }
    let mut mods = d.arg(0).args().to_vec();
    mods[1] = syntax::Syntax::node(crate::name::Name::ANON, vec![]);
    let mut args = d.args().to_vec();
    args[0] = syntax::Syntax::node(d.arg(0).kind(), mods);
    syntax::Syntax::node(d.kind(), args)
}
