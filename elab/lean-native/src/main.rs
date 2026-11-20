//! `lean-native build LEAN_PATH OUT HOT MODULE...`: compile the IR of the modules' import closure to native code, as
//! the library `OUT/native.so` that `LEAP_NATIVE` names to leap, the functions the file HOT names placed together.
//! `lean-native profile LEAN_PATH OUT MODULE...`: the same library, each function marking that it ran, for leap's
//! report of the functions that ran (`LEAP_NATIVE_HOT_OUT`), which a build's HOT file is.
//!
//! Each module's object file is cached in `OUT/cache` by the hash of its IR image and of this compiler, so a module is
//! compiled again only when its IR or the compiler changes.
use lean_native::{compile, compiler_id, emit, hex, link, tools};
use lean_rt::images::{Images, mk_name};
use lean_rt::name::name_string;
use lean_rt::obj::*;
use std::path::PathBuf;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let profile = args.get(1).map(String::as_str) == Some("profile");
    let first = if profile { 4 } else { 5 };
    if args.len() <= first || !(profile || args[1] == "build") {
        eprintln!("usage: lean-native build LEAN_PATH OUT HOT MODULE... | lean-native profile LEAN_PATH OUT MODULE...");
        std::process::exit(2);
    }
    let search: Vec<PathBuf> = args[2].split(':').map(Into::into).collect();
    let out = PathBuf::from(&args[3]);
    let cache = out.join("cache");
    let work = out.join("work");
    std::fs::create_dir_all(&cache).unwrap();
    std::fs::create_dir_all(&work).unwrap();
    let roots: Vec<O> = args[first..].iter().map(|m| mk_name(m)).collect();
    let mut im = Images::new(search);
    im.load(&roots).unwrap_or_else(|e| panic!("{e}"));
    let id = compiler_id();
    let bin = tools();
    let layout = emit::Layout {
        profile,
        hot: if profile { Default::default() } else {
            std::fs::read_to_string(&args[4]).unwrap_or_else(|e| panic!("{}: {e}", args[4])).lines().map(String::from).collect()
        },
    };

    // Emit the modules not cached yet; compile them in parallel.
    let t = std::time::Instant::now();
    let mut objects = Vec::new();
    let mut symbols = Vec::new();
    let mut jobs = Vec::new();
    let mut functions = 0usize;
    for m in &im.modules {
        let name = name_string(m.name);
        let Some(decls) = Images::entries(m.ir.root, "Lean.IR.declMapExt") else { continue };
        let decls: Vec<O> = (0..unsafe { array_size(decls) }).map(|i| unsafe { array_get(decls, i) }).collect();
        if decls.is_empty() {
            continue;
        }
        functions += decls.len();
        let image = lean_rt::native::image_hash(&m.path).unwrap_or_else(|e| panic!("{name}: {e}"));
        let mut h = blake3::Hasher::new();
        h.update(&id);
        h.update(&image);
        h.update(name.as_bytes());
        h.update(&[layout.profile as u8]);
        let mut hot: Vec<String> = decls.iter().map(|&d| name_string(unsafe { ctor_get(d, 0) })).filter(|n| layout.hot.contains(n)).collect();
        hot.sort();
        for n in &hot {
            h.update(n.as_bytes());
            h.update(b"\n");
        }
        let key = hex(&h.finalize().as_bytes()[..16]);
        let symbol = format!("leap_desc_{key}");
        let obj = cache.join(format!("{key}.o"));
        if !obj.exists() {
            let ll = work.join(format!("{key}.ll"));
            std::fs::write(&ll, emit::emit_module(m.name, &image, (m.ir.begin, m.ir.size), &decls, &symbol, &layout)).unwrap();
            jobs.push((name.clone(), ll, obj.clone()));
        }
        objects.push(obj);
        symbols.push(symbol);
    }
    eprintln!("{} modules ({} declarations), {} to compile; emitted in {:?}", objects.len(), functions, jobs.len(), t.elapsed());
    let jobs = std::sync::Mutex::new(jobs);
    let failed = std::sync::Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let Some((name, ll, obj)) = jobs.lock().unwrap().pop() else { break };
                if let Err(e) = compile(&bin, &ll, &obj) {
                    failed.lock().unwrap().push(format!("{name}: {e}"));
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    if !failed.is_empty() {
        for f in &failed {
            eprintln!("{f}");
        }
        std::process::exit(1);
    }
    eprintln!("compiled in {:?}", t.elapsed());

    link(&bin, &work, &symbols, &objects, &out.join("native.so")).unwrap_or_else(|e| panic!("{e}"));
    eprintln!("linked {} in {:?}", out.join("native.so").display(), t.elapsed());
}
