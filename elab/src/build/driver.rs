//! `leap-elab build PROJECT EXPORT META PARSE KERNEL OUT [MODULE…]` (bench/file-build.md): builds every module of the
//! project checked out at PROJECT, in import order, or the named modules and the project modules they import. The
//! environment starts as the project's dependencies alone, from their stock export (EXPORT, per module, their
//! elaboration data in META, and their parser-extension entries in PARSE, `ParseExport.lean`'s output, of which the
//! project's own modules are dropped; and KERNEL, their lean4export, whose trusted base (the kernel's snapshot of it,
//! made when there is none) the kernel check starts from); a project module sees its imports only as our own
//! outputs, and stock's version of a project module is never loaded. Each module is parsed, every command
//! elaborated, every constant it adds checked with leap-kernel, and its output written to OUT (`M.bin` in the
//! per-module export's binary form, `M.jsonl` its elaboration data), then compared with stock's. A module that fails
//! is stood in by stock's export of it, for its importers, as a measurement of them: a module built on such a stand-in
//! (one in its import closure) is not ours. A module whose import has no stand-in either (stock's export of it failed
//! the kernel check) is blocked by it. `OUT/status.jsonl` has a line per project module: its status, the stage and
//! command it stopped at and why, whether stock's export stood in for it, whether its import closure holds a
//! stand-in, the import that blocked it, and the user instructions of each stage.
//! `OUT/deps/roots.txt` lists the dependency modules the project's modules import, one per line.
use super::layout::Layout;
use serde_json::json;
use std::io::Write;
use std::path::Path;

/// How far a module got.
enum Status {
    Built { equivalent: bool, renamed: usize, first_difference: Option<String> },
    Failed { stage: &'static str, command: Option<usize>, kind: Option<String>, reason: String },
    Blocked { by: String },
}

/// The stages of a module's build, with their user instructions.
#[derive(Default)]
struct Stages {
    load: u64,
    parse: u64,
    elaborate: u64,
    write: u64,
    /// The kernel check's, its worker threads' included.
    check: u64,
}

pub fn build(project: &Path, export: &Path, meta: &Path, parse: &Path, kernel: &Path, out: &Path, only: &[String]) {
    std::fs::create_dir_all(out).expect("create OUT");
    let layout = Layout::new(export, project);
    let selected = layout.closure(only);
    let deps = out.join("deps");
    let (dexport, dmeta) = layout.deps_dirs(export, meta, &deps);
    let roots: Vec<String> = layout.roots().iter().map(|n| n.to_string()).collect();
    std::fs::write(deps.join("roots.txt"), roots.iter().map(|n| format!("{n}\n")).collect::<String>()).expect("write roots.txt");
    // The meta layer imports the dependencies alone; the project's modules are the build's own.
    crate::elab::lean_meta::set_imports(&roots);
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
    // Stock's parser entries of the project's modules are their stand-ins'.
    let mut stock_parse = rustc_hash::FxHashMap::default();
    for k in layout.deps..layout.names.len() {
        if let Some(x) = pexport.modules.remove(&layout.names[k]) {
            stock_parse.insert(layout.names[k].clone(), x);
        }
    }
    let visibility: Vec<String> = (std::fs::read_to_string(export.join("visibility.jsonl")).expect("visibility.jsonl").lines())
        .map(String::from)
        .collect();
    let st = &mut m.st;
    let mut src = crate::parse::parsers::Src { names: &mut st.names, ex: &st.ex, env: &m.env };
    let ps = crate::parse::parsers::Parsers::new(&mut src, &pexport);
    let load = crate::instr::count() - i0;
    eprintln!("dependencies loaded: {} constants, {:.2} G instructions", m.env.len(), load as f64 / 1e9);
    let unloaded = start_kernel(&mut m, kernel);
    let e = crate::elab::Elab::new(m);
    let mut cx = Cx { e, ps, export: pexport, unloaded, stock_export: export.to_path_buf(), stock_meta: meta.to_path_buf(), out: out.to_path_buf() };
    // Parsers written in Lean run on the meta layer, for the elaborator, which stays in `cx` from here on.
    cx.ps.g.lean = Some(std::rc::Rc::new(crate::elab::syntax_cmds::lean_parsers::ElabLeanParsers::new(&mut cx.e)));
    let mut status = std::io::BufWriter::new(std::fs::File::create(out.join("status.jsonl")).expect("status.jsonl"));
    // Whether each module is in the environment (ours or its stand-in), and whether its import closure holds a stand-in.
    let mut present = vec![false; layout.names.len()];
    let mut on_stand_ins = vec![false; layout.names.len()];
    for k in layout.deps..layout.names.len() {
        if !selected[k] {
            continue;
        }
        let m = &layout.names[k];
        let project_imports = || layout.imports[k].iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps);
        let blocker = project_imports().find(|&j| !present[j]);
        let upstream = project_imports().any(|j| on_stand_ins[j]);
        let mut stages = Stages::default();
        let start = cx.e.m.env.len();
        let s = match blocker {
            Some(j) => Status::Blocked { by: layout.names[j].clone() },
            None => {
                let exported: Vec<String> = (layout.imports[k].iter()).filter(|(_, f)| f.contains('p')).map(|(j, _)| layout.names[*j].clone()).collect();
                module(&mut cx, project, m, layout.stock[k], exported, &mut stages)
            }
        };
        present[k] = matches!(s, Status::Built { .. });
        let mut stood_in = None;
        if let Status::Failed { .. } = s {
            let parse = stock_parse.remove(m).unwrap_or_default();
            let r = stand_in(&mut cx, m, layout.stock[k], &visibility[layout.stock[k]], start, parse);
            present[k] = r.is_ok();
            stood_in = Some(r.err());
        }
        let line = match s {
            Status::Built { equivalent, renamed, first_difference } => {
                json!({"module": m, "status": "built", "equivalent": equivalent, "renamed": renamed, "firstDifference": first_difference})
            }
            Status::Failed { stage, command, kind, reason } => {
                json!({"module": m, "status": "failed", "stage": stage, "command": command, "kind": kind, "reason": reason})
            }
            Status::Blocked { by } => json!({"module": m, "status": "blocked", "by": by}),
        };
        let mut line = line;
        on_stand_ins[k] = upstream || matches!(stood_in, Some(None));
        if let Some(r) = stood_in {
            line["standIn"] = match r {
                None => json!(true),
                Some(reason) => json!(reason),
            };
        }
        line["onStandIns"] = json!(upstream);
        line["instructions"] = json!({"load": stages.load, "parse": stages.parse, "elaborate": stages.elaborate, "check": stages.check, "write": stages.write});
        // Lean's own tactics that ran interpreted in the module: `{kind: [runs, instructions]}`.
        line["coreTactics"] = crate::elab::lean_meta::core_tactics_json(&crate::elab::lean_meta::take_core_tactics::<crate::meta::Meta>());
        writeln!(status, "{line}").expect("write status");
    }
    status.flush().expect("write status");
}

/// The snapshot of the dependencies in `snap`, built from their export, or kept as it is when it was built by this
/// program from the same inputs (`inputs.key`): it is the dependencies' prebuilt state, as their `.olean` files are
/// stock's.
pub(crate) fn deps_snapshot(export: &Path, meta: &Path, snap: &Path) {
    let key = inputs_key(&[export, meta]);
    let keyfile = snap.join("inputs.key");
    if std::fs::read_to_string(&keyfile).is_ok_and(|k| k == key) {
        return;
    }
    let _ = std::fs::remove_file(&keyfile);
    let (mut st, env, modules, table) = crate::ingest::build(export, snap);
    let env_names = st.names.len() as u32;
    let info = crate::info::Info::load(&mut st.names, meta);
    let stamp = crate::env::save(snap, &st, &env, env_names, export, &modules, &table).expect("save the dependencies' snapshot");
    info.save(snap, stamp).expect("save the dependencies' elaboration data");
    crate::env::replace(&keyfile, key.as_bytes()).expect("write inputs.key");
}

/// A key of this program and the files in `dirs`: a link by its target's size and modification time, another file by
/// its contents.
fn inputs_key(dirs: &[&Path]) -> String {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    let stamp = |m: std::fs::Metadata| (m.len(), m.modified().ok());
    stamp(std::fs::metadata(std::env::current_exe().expect("this program")).expect("this program")).hash(&mut h);
    for d in dirs {
        let mut names: Vec<_> = std::fs::read_dir(d).expect("an input directory").map(|e| e.expect("an entry").path()).collect();
        names.sort();
        for p in names {
            p.file_name().hash(&mut h);
            if std::fs::symlink_metadata(&p).expect("an entry").file_type().is_symlink() {
                stamp(std::fs::metadata(&p).expect("a link's target")).hash(&mut h);
            } else {
                std::fs::read(&p).expect("an input file").hash(&mut h);
            }
        }
    }
    format!("{:016x}", h.finish())
}

/// What the build keeps across modules: the environment, the parsers and the parser-extension entries of the modules
/// built so far.
struct Cx {
    e: crate::elab::Elab<crate::meta::Meta>,
    ps: crate::parse::parsers::Parsers,
    export: crate::parse::state::Export,
    /// Why the kernel did not load, if it did not.
    unloaded: Option<String>,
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
    // Lean code run for the module sees what a build of it imports, as the engine does.
    let view = cx.e.m.module_view();
    crate::elab::lean_meta::enter_module(&cx.e, &view);
    // Theorems made of constants under one module's entries.
    cx.e.simp_const_thms.clear();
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
            let line = text[..fe.file.pos as usize].matches('\n').count() + 1;
            return Status::Failed { stage: "parse", command: Some(k), kind: None, reason: format!("parse error before line {line}") };
        }
        if Frontend::is_eoi(&cx.ps, &stx) {
            break;
        }
        let kind = stx.node_kind().map(|n| e.m.st.names.display(n).to_string());
        // The command, then those it elaborates next (a deriving handler's), each in the scope the ones before leave.
        let mut todo = std::collections::VecDeque::from([(stx, fe.file.src.clone())]);
        while let Some((stx, text)) = todo.pop_front() {
            let i0 = crate::instr::count();
            e.set_parser_view(crate::elab::syntax_cmds::elab_host::ParserView { scope: fe.scope().clone(), aliases: aliases.clone(), src: text.clone() });
            let stx = match expand_command(e, fe.scope(), &stx) {
                Ok(s) => s,
                Err(reason) => return Status::Failed { stage: "elaborate", command: Some(k), kind, reason },
            };
            let r = e.elab_command(&stx);
            stages.elaborate += crate::instr::count() - i0;
            if let Err(x) = r {
                let mut reason = message(e, x);
                if !std::rc::Rc::ptr_eq(&text, &fe.file.src) {
                    reason = format!("{reason} (in a deriving handler's command: {})", text.lines().find(|l| !l.starts_with("set_option")).unwrap_or(""));
                }
                return Status::Failed { stage: "elaborate", command: Some(k), kind, reason };
            }
            let effects = e.take_effects();
            for p in effects.parser {
                match p {
                    ParserEffect::Register(entry, scope) => {
                        let mut src = Src { names: &mut e.m.st.names, ex: &e.m.st.ex, env: &e.m.env };
                        let added = match fe.register(&mut cx.ps, &mut src, &entry, scope) {
                            Ok(added) => added,
                            Err(x) => return Status::Failed { stage: "parse", command: Some(k), kind, reason: x },
                        };
                        // What importers see: the global and scoped entries.
                        for entry in added {
                            match scope {
                                crate::parse::module::Kind::Global => parser_entries.push((None, entry)),
                                crate::parse::module::Kind::Scoped(ns) => parser_entries.push((Some(ns), entry)),
                                crate::parse::module::Kind::Local => {}
                            }
                        }
                    }
                    ParserEffect::PushScope => fe.push_scope(),
                    ParserEffect::PopScope => fe.pop_scope(),
                    ParserEffect::Activate(ns) => fe.activate(ns),
                }
            }
            consts.extend(effects.consts);
            entries.extend(effects.entries);
            let mut at = 0;
            for text in effects.commands {
                let i0 = crate::instr::count();
                let parsed = {
                    let ns = crate::elab::command::NsView { scope: &e.scope, namespaces: &e.m.info.namespaces, file: &e.file_namespaces };
                    let mut src = Src { names: &mut e.m.st.names, ex: &e.m.st.ex, env: &e.m.env };
                    fe.commands_of(&cx.ps, &mut src, &ns, &text)
                };
                stages.parse += crate::instr::count() - i0;
                match parsed {
                    Ok(cmds) => {
                        let text: std::rc::Rc<str> = text.into();
                        for c in cmds {
                            todo.insert(at, (c, text.clone()));
                            at += 1;
                        }
                    }
                    Err(pos) => {
                        let reason = format!("a deriving handler's command does not parse at {pos}: {text}");
                        return Status::Failed { stage: "parse", command: Some(k), kind, reason };
                    }
                }
            }
        }
    }
    if let Err(x) = e.end_file() {
        return Status::Failed { stage: "elaborate", command: None, kind: None, reason: message(e, x) };
    }
    let refs: Vec<&crate::env::Const> = consts.iter().collect();
    if !refs.is_empty() {
        // Every constant the module added, checked by leap-kernel in the environment of the modules built before.
        let i0 = crate::instr::count_with_threads();
        let m = &mut cx.e.m;
        let r = match (&mut m.kernel, &cx.unloaded) {
            (Some(k), _) => k.check(&m.st, &refs),
            (None, e) => Err(e.clone().unwrap_or_else(|| "no kernel".into())),
        };
        stages.check += crate::instr::count_with_threads() - i0;
        if let Err(reason) = r {
            return Status::Failed { stage: "check", command: None, kind: None, reason };
        }
    }
    let s = finish(cx, m, stock, &refs, &entries, stages);
    let imports = fe.imports.clone();
    cx.export.add(m.to_string(), crate::parse::state::Module { imports, exported, entries: parser_entries });
    s
}

/// Stand stock's export of module `m` (the `stock`-th module there, `visibility` its exported part) in for ours, which
/// failed: the constants our build of it added from the environment's `start`-th on are dropped from the index, and a
/// stand-in module (`Modules::stand_in`) gets ours of them the kernel has already declared (an inductive block, at
/// its command), stock's other constants, the safe ones checked by the kernel (which declines unsafe ones, and no
/// safe constant mentions an unsafe one), its elaboration-data records and its parser entries (`parse`).
fn stand_in(cx: &mut Cx, m: &str, stock: usize, visibility: &str, start: usize, parse: crate::parse::state::Module) -> Result<(), String> {
    use crate::modules::Exported;
    let meta = &mut cx.e.m;
    let partial: Vec<crate::env::Const> = meta.env.since(start).to_vec();
    let mut kept = Vec::new();
    for c in partial {
        meta.env.forget(c.name);
        if meta.kernel.as_mut().is_some_and(|k| k.declared(&meta.st, c.name)) {
            kept.push(c);
        }
    }
    let kept_names: rustc_hash::FxHashSet<crate::name::Name> = kept.iter().map(|c| c.name).collect();
    let name = meta.st.names.of(m);
    let modules = meta.modules.as_mut().expect("the build's modules");
    let ours = modules.index(name).expect("a project module");
    modules.current = Some(modules.stand_in(ours));
    let read = |p: std::path::PathBuf| std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let st = std::mem::replace(&mut meta.st, crate::env::Store::empty());
    let (st, consts) = crate::ingest::read_module(st, &read(cx.stock_export.join(format!("{stock}.bin"))));
    meta.st = st;
    let v: serde_json::Value = serde_json::from_str(visibility).expect("visibility.jsonl");
    let mut form = rustc_hash::FxHashMap::default();
    for (key, f) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
        for n in v[key].as_array().into_iter().flatten() {
            form.insert(crate::info::name(&mut meta.st.names, n), f);
        }
    }
    for c in kept {
        let f = form.get(&c.name).copied().unwrap_or(Exported::AsIs);
        meta.add_const(c, f);
    }
    let first = meta.env.len();
    for c in consts.into_iter().filter(|c| !kept_names.contains(&c.name)) {
        let f = form.get(&c.name).copied().unwrap_or(Exported::AsIs);
        meta.add_const(c, f);
    }
    let added: Vec<crate::env::Const> = meta.env.since(first).to_vec();
    let refs: Vec<&crate::env::Const> = added.iter().filter(|c| !c.unsafe_).collect();
    match (&mut meta.kernel, &cx.unloaded) {
        (Some(k), _) => k.check(&meta.st, &refs)?,
        (None, e) => return Err(e.clone().unwrap_or_else(|| "no kernel".into())),
    }
    let records = String::from_utf8(read(cx.stock_meta.join(format!("{stock}.jsonl")))).expect("UTF-8");
    for l in records.lines().filter(|l| !l.is_empty()) {
        meta.add_entry(&serde_json::from_str(l).expect("a JSON record"));
    }
    cx.export.add(m.to_string(), parse);
    Ok(())
}

/// The kernel check: leap-kernel in this process, its environment the dependencies' trusted base and then the
/// constants of every module it accepted.
/// The kernel's worker threads, as the gate's.
const KERNEL_THREADS: usize = 4;

/// The kernel the build checks with, in the elaborator's `Meta` (inductive blocks go to it at their command, as
/// Lean's `addDecl` does), on the trusted base of the dependencies' export `kernel`; or why it did not load: every
/// module with constants then fails the check.
fn start_kernel(m: &mut crate::meta::Meta, kernel: &Path) -> Option<String> {
    let threads = std::num::NonZeroUsize::new(KERNEL_THREADS).expect("positive");
    let i0 = crate::instr::count_with_threads();
    match crate::kernel::Kernel::load(kernel, threads) {
        Ok(k) => {
            eprintln!("kernel base loaded: {:.2} G instructions", (crate::instr::count_with_threads() - i0) as f64 / 1e9);
            m.kernel = Some(k);
            None
        }
        Err(e) => {
            eprintln!("kernel check: {e}");
            Some(e)
        }
    }
}

/// A command with its terms' macros expanded, as Lean's elaborator expands them on its way and as the corpora's
/// commands come (`TermElab.lean`'s `expand`): every node with a macro outside `by` blocks, inside them those of the
/// term category's kinds, the tactic syntax as written. Expanded are a declaration's body (the declaration node and
/// its modifiers are `elab_command`'s), each of a `mutual` block's, both commands of `cmd in cmd`, and the scope
/// commands a declaration's preamble consists of; a command macro that expands to one of these (Mathlib's `lemma`)
/// is expanded to it first, and other commands are as they are.
fn expand_command(e: &mut crate::elab::Elab<crate::meta::Meta>, scope: &crate::parse::engine::Scope, stx: &crate::parse::stx::Stx) -> Result<crate::parse::stx::Stx, String> {
    use crate::name::Name;
    use crate::syntax::{Node, Syntax};
    struct Kinds {
        decl: Name,
        mutual: Name,
        in_cmd: Name,
        scope: [Name; 7],
        by: [Name; 2],
        terms: rustc_hash::FxHashSet<Name>,
    }
    let names = &mut e.m.st.names;
    let mut k = |s: &str| names.of(&format!("Lean.Parser.{s}"));
    let ks = Kinds {
        decl: k("Command.declaration"),
        mutual: k("Command.mutual"),
        in_cmd: k("Command.in"),
        scope: ["open", "variable", "universe", "set_option", "include", "omit", "attribute"].map(|c| k(&format!("Command.{c}"))),
        by: [k("Term.byTactic"), k("Term.byTactic'")],
        terms: rustc_hash::FxHashSet::default(),
    };
    let term = names.of("term");
    let ks = Kinds { terms: scope.cats.get(&term).map(|c| c.decls.keys().copied().collect()).unwrap_or_default(), ..ks };
    fn go(e: &mut crate::elab::Elab<crate::meta::Meta>, ks: &Kinds, tactic: bool, s: &Syntax) -> Result<Syntax, String> {
        let Node::Node(k, args) = &*s.0 else { return Ok(s.clone()) };
        let is_by = ks.by.contains(k);
        if !is_by && (!tactic || ks.terms.contains(k)) {
            match e.lean_meta_expand_macro(s) {
                Some(Ok(x)) => return go(e, ks, tactic, &x),
                Some(Err(m)) => return Err(m),
                None => {}
            }
        }
        let args = args.iter().map(|a| go(e, ks, tactic || is_by, a)).collect::<Result<Vec<_>, _>>()?;
        Ok(Syntax::node(*k, args))
    }
    fn with_arg(s: &Syntax, i: usize, a: Syntax) -> Syntax {
        let mut args = s.args().to_vec();
        args[i] = a;
        Syntax::node(s.kind(), args)
    }
    // The command expanded, or `None` when it is none of the expanded kinds.
    fn command(e: &mut crate::elab::Elab<crate::meta::Meta>, ks: &Kinds, s: &Syntax) -> Result<Option<Syntax>, String> {
        let k = s.kind();
        if k == ks.decl {
            return Ok(Some(with_arg(s, 1, go(e, ks, false, &s.arg(1))?)));
        }
        if k == ks.mutual {
            let ds = s.arg(1).args().iter().map(|d| Ok(with_arg(d, 1, go(e, ks, false, &d.arg(1))?))).collect::<Result<Vec<_>, String>>()?;
            return Ok(Some(with_arg(s, 1, Syntax::node(s.arg(1).kind(), ds))));
        }
        if k == ks.in_cmd {
            let a = command(e, ks, &s.arg(0))?.unwrap_or_else(|| s.arg(0));
            let b = command(e, ks, &s.arg(2))?.unwrap_or_else(|| s.arg(2));
            return Ok(Some(with_arg(&with_arg(s, 0, a), 2, b)));
        }
        if ks.scope.contains(&k) {
            return go(e, ks, false, s).map(Some);
        }
        match e.lean_meta_expand_macro(s) {
            Some(Ok(x)) if matches!(&*x.0, Node::Node(..)) => command(e, ks, &x),
            _ => Ok(None),
        }
    }
    Ok(match command(e, &ks, &stx.to_syntax())? {
        Some(s) => crate::parse::stx::Stx::of_syntax(&s),
        None => stx.clone(),
    })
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
    super::equiv::records(&st.names, &stock_jsonl, &jsonl, &mut r);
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
    Status::Built { equivalent: r.equivalent(), renamed: r.renamed.len(), first_difference }
}
