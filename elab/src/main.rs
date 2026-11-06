mod env;
mod expr;
mod instr;
mod info;
mod ingest;
mod known;
mod level;
mod meta;
mod name;
mod pp;
mod probe;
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

/// Load the environment snapshot and the elaboration data.
pub fn load(env_dir: &str, meta: &str) -> meta::Meta {
    let (mut st, env) = env::load(std::path::Path::new(env_dir));
    let f = std::fs::File::open(meta).expect("open meta");
    let info = info::Info::load(&mut st.names, std::io::BufReader::new(f));
    let mut m = meta::Meta::new(st, env, info);
    let keys = std::mem::take(&mut m.info.inst_keys);
    m.build_instance_index(&keys);
    m.st.lv.checkpoint();
    m.st.ex.set_checkpoint();
    m
}
