mod elab;
mod env;
mod export;
mod expr;
mod instr;
mod info;
mod ingest;
mod known;
mod level;
mod meta;
mod name;
mod core;
mod pp;
mod qlog;
mod probe;
mod run;
mod stack;
mod syntax;
mod term;

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    stack::run(command)
}

fn command() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("build-env") => {
            // build-env EXPORT META DIR: the snapshot of an exported environment with its elaboration data.
            let f = std::fs::File::open(&args[2]).expect("open export");
            let (mut st, env) = ingest::build(std::io::BufReader::with_capacity(1 << 22, f));
            let env_names = st.names.len() as u32;
            let m = std::fs::File::open(&args[3]).expect("open meta");
            let info = info::Info::load(&mut st.names, std::io::BufReader::new(m));
            eprintln!("{} constants, {} nodes, {} names, {} levels", env.len(), st.ex.len(), st.names.len(), st.lv.len());
            let dir = std::path::Path::new(&args[4]);
            let stamp = env::save(dir, &st, &env, env_names).expect("save");
            info.save(&dir.join("elab.bin"), stamp).expect("save elaboration data");
        }
        Some("build-meta") => {
            // build-meta META DIR: replace the elaboration data of the snapshot in DIR by META's.
            let dir = std::path::Path::new(&args[3]);
            let mut names = env::env_names(dir);
            let m = std::fs::File::open(&args[2]).expect("open meta");
            let info = info::Info::load(&mut names, std::io::BufReader::new(m));
            let stamp = env::save_names(dir, &names).expect("save names");
            info.save(&dir.join("elab.bin"), stamp).expect("save elaboration data");
        }
        Some("rehash") => env::rehash(std::path::Path::new(&args[2])).expect("rehash"),
        Some("lparams") => {
            let (mut st, env, _) = env::load(std::path::Path::new(&args[2]));
            for a in &args[3..] {
                let n = st.names.of(a);
                match env.get(n) {
                    Some(c) => println!("{a}: {:?}", c.lparams.iter().map(|p| st.names.display(*p)).collect::<Vec<_>>()),
                    None => println!("{a}: not found"),
                }
            }
        }
        Some("run") => {
            // run ENV CORPUS OUT [--only RANGES] [--qlog DIR] [--core term|nbe|hybrid] [-Dname=value] [-v]
            let m = load(&args[2]);
            match core_arg(&args) {
                "nbe" => run(elab::Elab::new(meta::nbe::Nbe::new(m)), &args),
                "hybrid" => run(elab::Elab::new(meta::nbe::hybrid::Hybrid::new(m)), &args),
                _ => run(elab::Elab::new(m), &args),
            }
        }
        Some("replay") => {
            // replay ENV LOGDIR [--only RANGES] [--core term|nbe|hybrid] [--repeat N] [-v]: run a core over a query log.
            let m = load(&args[2]);
            match core_arg(&args) {
                "nbe" => replay(elab::Elab::new(meta::nbe::Nbe::new(m)), &args),
                "hybrid" => replay(elab::Elab::new(meta::nbe::hybrid::Hybrid::new(m)), &args),
                _ => replay(elab::Elab::new(m), &args),
            }
        }
        Some("type") => {
            let m = load(&args[2]);
            for a in &args[3..] {
                let mut m2 = m;
                let n = m2.st.names.of(a);
                let t = m2.env.get(n).map(|c| (c.ty, c.value()));
                match t {
                    Some((t, v)) => {
                        println!("{a} : {}", pp::pp(&m2, t, 20));
                        if let Some(v) = v {
                            println!("  := {}", pp::pp(&m2, v, 12));
                        }
                    }
                    None => println!("{a}: not found"),
                }
                return;
            }
        }
        Some("probe") => {
            let mut m = load(&args[2]);
            probe::run(&mut m);
        }
        _ => {
            eprintln!("usage: leap-elab build-env EXPORT META DIR");
            std::process::exit(2);
        }
    }
}

/// The core `--core` selects: `term` (the reference, the default), `nbe` or `hybrid`.
fn core_arg(args: &[String]) -> &str {
    match args.iter().position(|a| a == "--core").map(|i| args[i + 1].as_str()) {
        None => "term",
        Some(c @ ("term" | "nbe" | "hybrid")) => c,
        Some(c) => panic!("unknown core {c}"),
    }
}

fn run<C: core::Core + AsMut<meta::Meta>>(mut e: elab::Elab<C>, args: &[String]) {
    let mut only = None;
    let mut verbose = false;
    let mut i = 5;
    while i < args.len() {
        match args[i].as_str() {
            "--only" => {
                only = Some(parse_ranges(&args[i + 1]));
                i += 1;
            }
            "--qlog" => {
                let m = e.m.as_mut();
                m.qlog = Some(Box::new(qlog::QLog::new(&args[i + 1], m)));
                i += 1;
            }
            "-v" => verbose = true,
            a if a.starts_with("-D") => {
                let (k, v) = a[2..].split_once('=').expect("-Dname=value");
                e.m.as_mut().project_opts.set(k, v);
            }
            _ => {}
        }
        i += 1;
    }
    run::run(&mut e, &args[3], &args[4], &run::Options { only, verbose });
    let x = &e.m.as_mut().xcache;
    eprintln!("instance answers from earlier declarations: {} reused, {} not read for the hidden target, {} stored", x.hits, x.refused, x.stores);
    let x = &e.m.as_mut().xcands;
    eprintln!("instance candidates from earlier declarations: {} reused, {} not read for the hidden target, {} stored", x.hits, x.refused, x.stores);
    let x = &e.m.as_mut().lasting;
    eprintln!("instantiated constants from earlier declarations: {} reused, {} stored", x.hits.get(), x.stores);
    let st = &e.m.as_mut().st;
    let (pl, pls) = st.lv.persisted_len();
    eprintln!("persistent segment: {} terms, {} levels, {} level lists", st.ex.persisted_len(), pl, pls);
    if let Some(q) = &e.m.as_mut().qlog {
        eprintln!("query log: {} queries, {:.1} MB", q.queries, q.bytes as f64 / 1e6);
    }
    // The process ends here; tearing the environment down would only cost time.
    std::mem::forget(e);
}

fn replay<C: core::Core + AsMut<meta::Meta>>(mut e: elab::Elab<C>, args: &[String]) {
    let names = e.m.as_mut().data_names;
    let only = args.iter().position(|a| a == "--only").map(|i| parse_ranges(&args[i + 1]));
    let verbose = args.iter().any(|a| a == "-v");
    let repeat: usize = args.iter().position(|a| a == "--repeat").map_or(1, |i| args[i + 1].parse().unwrap());
    let mut files: Vec<_> = std::fs::read_dir(&args[3]).expect("log dir").map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "qlog")).collect();
    files.sort();
    let files: Vec<_> = (0..repeat).flat_map(|_| files.iter().cloned()).collect();
    let mut stats = qlog::Stats::default();
    if std::env::var_os("LEAP_REUSE").is_some() {
        let mut r = qlog::Reuse::default();
        // LEAP_REUSE=CORPUS counts only reuse within a module of the corpus.
        if let Some(path) = std::env::var_os("LEAP_REUSE").filter(|p| !p.is_empty()) {
            use std::hash::{Hash, Hasher};
            let text = std::fs::read_to_string(path).expect("corpus");
            r.modules = Some(
                text.lines()
                    .map(|l| {
                        let v: serde_json::Value = serde_json::from_str(l).unwrap_or_default();
                        let mut h = std::collections::hash_map::DefaultHasher::new();
                        v["module"].as_str().unwrap_or("").hash(&mut h);
                        h.finish()
                    })
                    .collect(),
            );
        }
        stats.reuse = Some(r);
    }
    for f in files {
        let idx: usize = f.file_stem().unwrap().to_str().unwrap().parse().unwrap();
        if only.as_ref().is_some_and(|o| !o.contains(&idx)) {
            continue;
        }
        let bytes = std::fs::read(&f).unwrap();
        let before: Vec<u64> = stats.kinds.iter().map(|k| k.instructions).collect();
        qlog::replay_file(&mut e.m, names, &bytes, &mut stats);
        if verbose {
            let d: Vec<String> = stats.kinds.iter().zip(&before).map(|(k, b)| format!("{:.1}", (k.instructions - b) as f64 / 1e6)).collect();
            eprintln!("decl {idx}: {} M", d.join(" "));
        }
    }
    qlog::print_stats(&stats);
    if let Some(r) = &stats.reuse {
        r.print();
    }
}

/// Load the environment snapshot and its elaboration data.
pub fn load(env_dir: &str) -> meta::Meta {
    let dir = std::path::Path::new(env_dir);
    let (st, env, stamp) = env::load(dir);
    let info = info::Info::read(&dir.join("elab.bin"), stamp);
    // Decoded before the declarations, as stock Lean builds its environment at import: a declaration's count
    // leaves it out.
    info.simp_sets.values().for_each(drop);
    let data_names = st.names.len() as u32;
    let mut m = meta::Meta::new(st, env, info);
    m.data_names = data_names;
    m.inst_trie = std::mem::take(&mut m.info.inst_trie);
    m.prepare_instance_indexes();
    m.st.lv.checkpoint();
    m.st.ex.set_checkpoint();
    m
}

/// `1,3,5-9` as a list of indices.
fn parse_ranges(s: &str) -> Vec<usize> {
    let mut v = Vec::new();
    for part in s.split(',') {
        if let Some((a, b)) = part.split_once('-') {
            v.extend(a.parse::<usize>().unwrap()..=b.parse::<usize>().unwrap());
        } else {
            v.push(part.parse().unwrap());
        }
    }
    v
}
