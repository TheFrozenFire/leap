//! `leap-elab build PROJECT EXPORT META PARSE OUT` (bench/file-build.md): builds every module of the project checked
//! out at PROJECT, in import order. The environment starts as the project's dependencies alone, from their stock
//! export (EXPORT, per module, their elaboration data in META, and their parser-extension entries in PARSE,
//! `ParseExport.lean`'s output, of which the project's own modules are dropped); a project module sees its imports only as our own
//! outputs, and stock's version of a project module is never loaded. Each module is parsed, every command
//! elaborated, every constant it adds checked with leap-kernel, and its output written to OUT (`M.bin` in the
//! per-module export's binary form, `M.jsonl` its elaboration data), then compared with stock's. A module whose
//! import was not built is blocked by it. `OUT/status.jsonl` has a line per project module: its status, the stage
//! and command it stopped at and why, the import that blocked it, and the user instructions of each stage.
use super::layout::Layout;
use serde_json::json;
use std::io::Write;
use std::path::Path;

/// How far a module got.
enum Status {
    Built { equivalent: bool, first_difference: Option<String> },
    Failed { stage: &'static str, command: Option<usize>, kind: Option<String>, reason: String },
    Blocked { by: String },
}

/// The stages of a module's build, with their user instructions.
#[derive(Default)]
struct Stages {
    load: u64,
    parse: u64,
    elaborate: u64,
    check: u64,
    write: u64,
}

pub fn build(project: &Path, export: &Path, meta: &Path, parse: &Path, out: &Path) {
    std::fs::create_dir_all(out).expect("create OUT");
    let layout = Layout::new(export, project);
    let deps = out.join("deps");
    let (dexport, dmeta) = layout.deps_dirs(export, meta, &deps);
    let snap = deps.join("snap");
    deps_snapshot(&dexport, &dmeta, &snap);
    let i0 = crate::instr::count();
    let mut m = crate::load(snap.to_str().expect("a path in UTF-8"));
    let mut modules = crate::modules::Modules::load(&snap, &mut m.st.names, &m.env);
    for k in layout.deps..layout.names.len() {
        let name = crate::info::name(&mut m.st.names, &serde_json::Value::Array(
            layout.names[k].split('.').map(|c| serde_json::Value::String(c.into())).collect()));
        let imports: Vec<(u32, bool, bool)> = layout.imports[k].iter().map(|(j, f)| (*j as u32, f.contains('p'), f.contains('a'))).collect();
        // Every project module is a `module` file: the build checks it against the header it parses.
        modules.add_module(name, &imports, true);
    }
    m.modules = Some(modules);
    let mut pexport = crate::parse::state::Export::load(parse.to_str().expect("a path in UTF-8"), &mut m.st.names);
    for k in layout.deps..layout.names.len() {
        pexport.modules.remove(&layout.names[k]);
    }
    let st = &mut m.st;
    let mut src = crate::parse::parsers::Src { names: &mut st.names, ex: &st.ex, env: &m.env };
    let ps = crate::parse::parsers::Parsers::new(&mut src, &pexport);
    let load = crate::instr::count() - i0;
    eprintln!("dependencies loaded: {} constants, {:.2} G instructions", m.env.len(), load as f64 / 1e9);
    let e = crate::elab::Elab::new(m);
    let mut cx = Cx { e, ps, export: pexport, stock_export: export.to_path_buf(), stock_meta: meta.to_path_buf(), out: out.to_path_buf() };
    let mut status = std::io::BufWriter::new(std::fs::File::create(out.join("status.jsonl")).expect("status.jsonl"));
    let mut built = vec![false; layout.names.len()];
    for k in layout.deps..layout.names.len() {
        let m = &layout.names[k];
        let blocker = layout.imports[k].iter().map(|&(j, _)| j).find(|&j| j >= layout.deps && !built[j]);
        let mut stages = Stages::default();
        let s = match blocker {
            Some(j) => Status::Blocked { by: layout.names[j].clone() },
            None => {
                let exported: Vec<String> = (layout.imports[k].iter()).filter(|(_, f)| f.contains('p')).map(|(j, _)| layout.names[*j].clone()).collect();
                module(&mut cx, project, m, layout.stock[k], exported, &mut stages)
            }
        };
        built[k] = matches!(s, Status::Built { .. });
        let line = match s {
            Status::Built { equivalent, first_difference } => {
                json!({"module": m, "status": "built", "equivalent": equivalent, "firstDifference": first_difference})
            }
            Status::Failed { stage, command, kind, reason } => {
                json!({"module": m, "status": "failed", "stage": stage, "command": command, "kind": kind, "reason": reason})
            }
            Status::Blocked { by } => json!({"module": m, "status": "blocked", "by": by}),
        };
        let mut line = line;
        line["instructions"] = json!({"load": stages.load, "parse": stages.parse, "elaborate": stages.elaborate,
            "check": stages.check, "write": stages.write});
        writeln!(status, "{line}").expect("write status");
    }
    status.flush().expect("write status");
}

/// The snapshot of the dependencies in `snap`, built from their export (reusing what `snap` has of it).
fn deps_snapshot(export: &Path, meta: &Path, snap: &Path) {
    let (mut st, env, modules, table) = crate::ingest::build(export, snap);
    let env_names = st.names.len() as u32;
    let info = crate::info::Info::load(&mut st.names, meta);
    let stamp = crate::env::save(snap, &st, &env, env_names, export, &modules, &table).expect("save the dependencies' snapshot");
    info.save(snap, stamp).expect("save the dependencies' elaboration data");
}

/// What the build keeps across modules: the environment, the parsers and the parser-extension entries of the modules
/// built so far.
struct Cx {
    e: crate::elab::Elab<crate::meta::Meta>,
    ps: crate::parse::parsers::Parsers,
    export: crate::parse::state::Export,
    /// Stock's export and elaboration data, per module, which the equivalence check compares ours with.
    stock_export: std::path::PathBuf,
    stock_meta: std::path::PathBuf,
    out: std::path::PathBuf,
}

/// Build module `m` of the project: its header, then each command parsed with the parser state the commands
/// before it left, elaborated, and its constants checked; then its output written and compared with stock's.
fn module(cx: &mut Cx, project: &Path, m: &str, stock: usize, exported: Vec<String>, stages: &mut Stages) -> Status {
    use crate::elab::command::ParserEffect;
    use crate::parse::module::Frontend;
    use crate::parse::parsers::Src;
    let i0 = crate::instr::count();
    let text = std::fs::read_to_string(super::layout::source(project, m));
    let name = cx.e.m.st.names.of(m);
    cx.e.m.enter_module(name);
    stages.load += crate::instr::count() - i0;
    let text = match text {
        Ok(t) => t,
        Err(e) => return Status::Failed { stage: "load", command: None, kind: None, reason: e.to_string() },
    };
    let e = &mut cx.e;
    let i0 = crate::instr::count();
    let (mut fe, header) = {
        let ns = crate::elab::command::NsView { scope: &e.scope, namespaces: &e.m.info.namespaces, file: &e.file_namespaces };
        let mut src = Src { names: &mut e.m.st.names, ex: &e.m.st.ex, env: &e.m.env };
        let (mut fe, header) = Frontend::new(&cx.ps, &mut src, &text, &ns);
        fe.start(&mut cx.ps, &mut src, &cx.export);
        (fe, header)
    };
    stages.parse += crate::instr::count() - i0;
    e.new_file(name, header.to_syntax().has_atom("module"));
    let (mut consts, mut entries, mut parser_entries) = (Vec::new(), Vec::new(), Vec::new());
    let aliases = std::rc::Rc::new(cx.ps.alias_info.clone());
    for k in 0.. {
        let i0 = crate::instr::count();
        let stx = {
            let ns = crate::elab::command::NsView { scope: &e.scope, namespaces: &e.m.info.namespaces, file: &e.file_namespaces };
            let mut src = Src { names: &mut e.m.st.names, ex: &e.m.st.ex, env: &e.m.env };
            fe.next_command(&mut cx.ps, &mut src, &ns)
        };
        stages.parse += crate::instr::count() - i0;
        if let Some((d, _)) = fe.file.unsupported.iter().next() {
            let reason = format!("parser {} is not supported", e.m.st.names.display(*d));
            return Status::Failed { stage: "parse", command: Some(k), kind: None, reason };
        }
        if fe.file.recovering {
            return Status::Failed { stage: "parse", command: Some(k), kind: None, reason: "parse error".into() };
        }
        if Frontend::is_eoi(&cx.ps, &stx) {
            break;
        }
        let kind = stx.node_kind().map(|n| e.m.st.names.display(n).to_string());
        let i0 = crate::instr::count();
        e.set_parser_view(crate::elab::syntax_cmds::elab_host::ParserView { scope: fe.scope().clone(), aliases: aliases.clone(), src: fe.file.src.clone() });
        let r = e.elab_command(&stx);
        stages.elaborate += crate::instr::count() - i0;
        if let Err(x) = r {
            return Status::Failed { stage: "elaborate", command: Some(k), kind, reason: message(e, x) };
        }
        let effects = e.take_effects();
        for p in effects.parser {
            match p {
                ParserEffect::Register(entry, scope) => {
                    let mut src = Src { names: &mut e.m.st.names, ex: &e.m.st.ex, env: &e.m.env };
                    if let Err(x) = fe.register(&mut cx.ps, &mut src, &entry, scope) {
                        return Status::Failed { stage: "parse", command: Some(k), kind, reason: x };
                    }
                    // What importers see: the global and scoped entries.
                    match scope {
                        crate::parse::module::Kind::Global => parser_entries.push((None, entry)),
                        crate::parse::module::Kind::Scoped(ns) => parser_entries.push((Some(ns), entry)),
                        crate::parse::module::Kind::Local => {}
                    }
                }
                ParserEffect::PushScope => fe.push_scope(),
                ParserEffect::PopScope => fe.pop_scope(),
                ParserEffect::Activate(ns) => fe.activate(ns),
            }
        }
        if !effects.consts.is_empty() {
            // Every constant is checked with leap-kernel before the module counts as built.
            return Status::Failed { stage: "check", command: Some(k), kind, reason: "the kernel check is not wired yet".into() };
        }
        consts.extend(effects.consts);
        entries.extend(effects.entries);
    }
    if let Err(x) = e.end_file() {
        return Status::Failed { stage: "elaborate", command: None, kind: None, reason: message(e, x) };
    }
    let refs: Vec<&crate::env::Const> = consts.iter().collect();
    let s = finish(cx, m, stock, &refs, &entries, stages);
    let imports = fe.imports.clone();
    cx.export.add(m.to_string(), crate::parse::state::Module { imports, exported, entries: parser_entries });
    s
}

/// An elaboration error as the board shows it.
fn message(e: &crate::elab::Elab<crate::meta::Meta>, x: crate::meta::Ex) -> String {
    use crate::meta::Ex;
    match x {
        _ if crate::stack::take_exceeded() => "declined: recursion depth".to_string(),
        Ex::Error(s) => s,
        Ex::Postpone => "postponed".to_string(),
        Ex::Stuck => "stuck".to_string(),
        Ex::AutoBound(n) => format!("unknown identifier '{}'", e.m.st.names.display(n)),
    }
}

/// Write module `m`'s output (its constants `consts`, its elaboration-data records `entries`) and compare it with
/// stock's export of it (the `stock`-th module there).
fn finish(cx: &mut Cx, m: &str, stock: usize, consts: &[&crate::env::Const], entries: &[serde_json::Value], stages: &mut Stages) -> Status {
    let i0 = crate::instr::count();
    let bin = super::write::Writer::module(&cx.e.m.st, consts);
    let jsonl: String = entries.iter().map(|e| format!("{e}\n")).collect();
    stages.write += crate::instr::count() - i0;
    std::fs::write(cx.out.join(format!("{m}.bin")), &bin).expect("write the module's output");
    std::fs::write(cx.out.join(format!("{m}.jsonl")), &jsonl).expect("write the module's output");
    let read = |p: std::path::PathBuf| std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let (st, mut r) = super::equiv::constants(crate::env::Store::empty(), &read(cx.stock_export.join(format!("{stock}.bin"))), &bin);
    let stock_jsonl = String::from_utf8(read(cx.stock_meta.join(format!("{stock}.jsonl")))).expect("UTF-8");
    super::equiv::records(&stock_jsonl, &jsonl, &mut r);
    let first_difference = if let Some(n) = r.missing.first() {
        Some(format!("missing {}", st.names.display(*n)))
    } else if let Some(n) = r.extra.first() {
        Some(format!("extra {}", st.names.display(*n)))
    } else if let Some((n, f)) = r.differ.first() {
        Some(format!("{} differs: {f}", st.names.display(*n)))
    } else if let Some(x) = r.missing_records.first() {
        Some(format!("missing record {x}"))
    } else {
        r.extra_records.first().map(|x| format!("extra record {x}"))
    };
    Status::Built { equivalent: r.equivalent(), first_difference }
}
