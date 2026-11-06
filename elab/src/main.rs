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
mod syntax;
mod term;

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("build-env") => {
            let f = std::fs::File::open(&args[2]).expect("open export");
            let (st, env) = ingest::build(std::io::BufReader::with_capacity(1 << 22, f));
            eprintln!("{} constants, {} nodes, {} names, {} levels", env.consts.len(), st.ex.len(), st.names.len(), st.lv.len());
            env::save(std::path::Path::new(&args[3]), &st, &env).expect("save");
        }
        Some("rehash") => env::rehash(std::path::Path::new(&args[2])).expect("rehash"),
        Some("lparams") => {
            let (mut st, env) = env::load(std::path::Path::new(&args[2]));
            for a in &args[3..] {
                let n = st.names.of(a);
                match env.get(n) {
                    Some(c) => println!("{a}: {:?}", c.lparams.iter().map(|p| st.names.display(*p)).collect::<Vec<_>>()),
                    None => println!("{a}: not found"),
                }
            }
        }
        Some("run") => {
            let m = load(&args[2], &args[3]);
            let mut e = elab::Elab::new(m);
            let mut only = None;
            let mut verbose = false;
            let mut i = 6;
            while i < args.len() {
                match args[i].as_str() {
                    "--only" => {
                        only = Some(parse_ranges(&args[i + 1]));
                        i += 1;
                    }
                    "--qlog" => {
                        e.m.qlog = Some(Box::new(qlog::QLog::new(&args[i + 1], &e.m)));
                        i += 1;
                    }
                    "-v" => verbose = true,
                    a if a.starts_with("-D") => {
                        let (k, v) = a[2..].split_once('=').expect("-Dname=value");
                        e.m.project_opts.set(k, v);
                    }
                    _ => {}
                }
                i += 1;
            }
            run::run(&mut e, &args[4], &args[5], &run::Options { only, verbose });
            eprintln!("instance answers from earlier declarations: {} reused, {} not read for the hidden target, {} stored", e.m.xcache.hits, e.m.xcache.refused, e.m.xcache.stores);
            if let Some(q) = &e.m.qlog {
                eprintln!("query log: {} queries, {:.1} MB", q.queries, q.bytes as f64 / 1e6);
            }
        }
        Some("replay") => {
            // replay ENV META LOGDIR [--only RANGES]: run the reference core over a query log.
            let m = load(&args[2], &args[3]);
            let mut e = elab::Elab::new(m);
            let names = e.m.data_names;
            let only = args.iter().position(|a| a == "--only").map(|i| parse_ranges(&args[i + 1]));
            let mut files: Vec<_> = std::fs::read_dir(&args[4]).expect("log dir").map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "qlog")).collect();
            files.sort();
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
                qlog::replay_file(&mut e.m, names, &bytes, &mut stats);
            }
            qlog::print_stats(&stats);
            if let Some(r) = &stats.reuse {
                r.print();
            }
        }
        Some("type") => {
            let m = load(&args[2], &args[3]);
            for a in &args[4..] {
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
            let mut m = load(&args[2], &args[3]);
            probe::run(&mut m);
        }
        _ => {
            eprintln!("usage: leap-elab build-env EXPORT DIR");
            std::process::exit(2);
        }
    }
}

/// Record what the base part of the store can mention.
fn m_limits(st: &mut env::Store) {
    st.ex.base_limits = [
        st.names.len() as u32,
        st.lv.len() as u32,
        st.lv.list_len() as u32,
        st.ex.bignats.len() as u32,
        st.ex.strs.len() as u32,
    ];
}

/// Load the environment snapshot and the elaboration data.
pub fn load(env_dir: &str, meta: &str) -> meta::Meta {
    let (mut st, env) = env::load(std::path::Path::new(env_dir));
    m_limits(&mut st);
    let f = std::fs::File::open(meta).expect("open meta");
    let info = info::Info::load(&mut st.names, std::io::BufReader::new(f));
    let data_names = st.names.len() as u32;
    let mut m = meta::Meta::new(st, env, info);
    m.data_names = data_names;
    let keys = std::mem::take(&mut m.info.inst_keys);
    m.build_instance_index(&keys);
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
