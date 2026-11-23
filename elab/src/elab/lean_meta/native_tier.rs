//! Native code for the interpreted functions of the modules the build makes and of the dependencies, whose code the
//! environment's library leaves to the interpreter as stock does (stock's own toolchain code is compiled ahead, a
//! project's dependencies are interpreted). A function that runs often is compiled during the run ([`promote`]); at
//! the end of a run, every function of a dependency that ran from its IR goes, with those compiled before, into one
//! library of the module ([`consolidate`]), which later runs load before they execute.
use super::{MetaHost, NativeMode, cache_dir, env, native_mode};
use crate::core::Core;
use lean_rt::images::mk_name;
use lean_rt::interp::Rt;
use lean_rt::name::name_string;
use lean_rt::obj::{O, ctor_get, dec};
use lean_rt::region::Region;
use rustc_hash::FxHashSet;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// An image whose interpreted functions get native code.
pub(super) struct TierImage {
    pub(super) module: String,
    pub(super) begin: usize,
    pub(super) size: usize,
    source: Source,
    /// The declarations (offsets in the image) of the libraries loaded for it: native code before they run.
    native: BTreeSet<u64>,
    /// How many libraries its code is in: the run's end makes them one.
    libraries: usize,
}

enum Source {
    /// A dependency's IR image, of this content (`lean_rt::native::image_hash`).
    Dependency([u8; 32]),
    /// A module the build made: its region's file, hashed when needed.
    Output { region: Region, path: PathBuf, hash: Option<[u8; 32]> },
}

impl TierImage {
    fn content(&mut self) -> Option<[u8; 32]> {
        match &mut self.source {
            Source::Dependency(hash) => Some(*hash),
            Source::Output { region, path, hash } => {
                if hash.is_none() { *hash = crate::instr::uncharged(|| region.content_hash(path, &[]).ok().flatten()); }
                *hash
            }
        }
    }
}

/// A library of an image's declarations being compiled on another thread.
struct InFlight {
    begin: usize,
    content: [u8; 32],
    decls: Vec<O>,
    hash: [u8; 32],
    job: std::thread::JoinHandle<Result<PathBuf, String>>,
}

#[derive(Default)]
pub(super) struct Tier {
    pub(super) images: BTreeMap<usize, TierImage>,
    in_flight: Vec<InFlight>,
    pub(super) libraries: FxHashSet<String>,
    pub(super) compiled: usize,
    pub(super) compile_instructions: u64,
    pub(super) loaded: (usize, usize, u64),
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Library {
    /// File name inside the native build cache.
    file: String,
    /// Descriptor identity for the selected declarations of this image.
    hash: [u8; 32],
    /// The declarations it compiles, as offsets in the image.
    decls: Vec<u64>,
}

/// The libraries of a module's image of content `content`: those compiled during a run, until the run's end replaces
/// them with one of all its functions that ran.
#[derive(serde::Serialize, serde::Deserialize)]
struct Profile {
    content: [u8; 32],
    libraries: Vec<Library>,
}

fn profile_path(dir: &Path, module: &str) -> PathBuf {
    static COMPILER: OnceLock<[u8; 32]> = OnceLock::new();
    let mut key = blake3::Hasher::new();
    key.update(b"tier profile");
    key.update(COMPILER.get_or_init(lean_native::compiler_id));
    key.update(&[(native_mode() == NativeMode::Profile) as u8]);
    key.update(module.as_bytes());
    dir.join(format!("{}.tier", lean_rt::native::hex(&key.finalize().as_bytes()[..16])))
}

fn read_profile(path: &Path) -> Option<Profile> {
    let bytes = std::fs::read(path).ok()?;
    let (checksum, payload) = bytes.split_at_checked(32)?;
    if checksum != blake3::hash(payload).as_bytes() { return None; }
    bincode::deserialize(payload).ok()
}

/// Change the profile at `path` for content `content` with `change`, under the profile's lock.
fn update_profile(path: &Path, content: [u8; 32], change: impl FnOnce(&mut Profile)) -> std::io::Result<()> {
    let locks = path.with_file_name(".tier-locks");
    std::fs::create_dir_all(&locks)?;
    let lock = std::fs::OpenOptions::new().write(true).create(true).truncate(false)
        .open(locks.join(path.file_name().expect("a profile file name")))?;
    lock.lock()?;
    let mut profile = read_profile(path).filter(|profile| profile.content == content)
        .unwrap_or_else(|| Profile { content, libraries: Vec::new() });
    change(&mut profile);
    let payload = bincode::serialize(&profile).expect("encode a tier profile");
    crate::env::replace_parts(path, &[blake3::hash(&payload).as_bytes(), &payload])
}

/// Register an immutable output before its importers run. Its code compiled before is loaded from the cache.
pub(super) fn remember<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, path: &Path, region: Region) {
    let (begin, size) = (region.begin, region.size);
    register(rt, TierImage { module: module.into(), begin, size, source: Source::Output { region, path: path.into(), hash: None }, native: BTreeSet::new(), libraries: 0 });
}

/// Register a dependency's IR image, of content `hash`, which the environment's library does not compile.
pub(super) fn remember_dependency<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, begin: usize, size: usize, hash: [u8; 32]) {
    register(rt, TierImage { module: module.into(), begin, size, source: Source::Dependency(hash), native: BTreeSet::new(), libraries: 0 });
}

fn register<C: Core>(rt: &mut Rt<MetaHost<C>>, mut im: TierImage) {
    if rt.host.native_lib.is_none() || rt.trace { return; }
    if rt.host.built_native.images.is_empty() { rt.track_ir(); }
    let dir = cache_dir().join("native").join("built");
    if let Some(profile) = read_profile(&profile_path(&dir, &im.module))
        && im.content() == Some(profile.content)
    {
        for library in profile.libraries {
            let Some(key) = library.file.strip_suffix(".so") else { continue };
            if key.len() != 32 || !key.bytes().all(|b| b.is_ascii_hexdigit()) { continue; }
            let lib = dir.join(&library.file);
            if lean_native::used(&lib) {
                load(rt, &lib, &im.module, im.begin, library.hash);
                im.native.extend(&library.decls);
                im.libraries += 1;
                if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
                    eprintln!("[native] {}: loaded a cached library before execution", im.module);
                }
            }
        }
    }
    rt.host.built_native.images.insert(im.begin, im);
}

fn load<C: Core>(rt: &mut Rt<MetaHost<C>>, lib: &Path, module: &str, begin: usize, hash: [u8; 32]) -> usize {
    let start = crate::instr::raw();
    let mut image = |n: O| (name_string(n) == module).then_some(lean_rt::native::Image { hash, begin });
    let loaded = rt.load_native(lib, &mut image).unwrap_or_else(|e| panic!("native code for {module}: {e}"));
    rt.host.built_native.libraries.insert(module.into());
    let totals = &mut rt.host.built_native.loaded;
    totals.0 += loaded.modules;
    totals.1 += loaded.functions;
    totals.2 += crate::instr::raw() - start;
    loaded.functions
}

/// The registered images of declarations `decls` that get native code (a dependency's, and a build output's that are
/// still the module's IR), by image.
fn by_image<C: Core>(rt: &Rt<MetaHost<C>>, decls: impl IntoIterator<Item = O>) -> BTreeMap<usize, Vec<O>> {
    let mut groups = BTreeMap::<usize, Vec<O>>::new();
    for decl in decls {
        let address = decl as usize;
        if let Some((&begin, im)) = rt.host.built_native.images.range(..=address).next_back()
            && address - begin < im.size
            && (matches!(im.source, Source::Dependency(_)) || env::build_ir_decl(rt, unsafe { ctor_get(decl, 0) }) == Some(decl))
        {
            groups.entry(begin).or_default().push(decl);
        }
    }
    groups
}

/// The library of declarations `decls` (sorted) of the image at `begin`: from the cache, or its LLVM IR written for
/// [`lean_native::ModuleLibrary::finish`] to compile on any thread; with its descriptor identity.
fn start_library<C: Core>(rt: &mut Rt<MetaHost<C>>, begin: usize, content: [u8; 32], decls: &[O]) -> (lean_native::ModuleLibrary, [u8; 32]) {
    let im = &rt.host.built_native.images[&begin];
    let (size, module) = (im.size, im.module.clone());
    let dir = cache_dir().join("native").join("built");
    crate::instr::uncharged(|| {
        // The selected declaration offsets distinguish libraries over the same image.
        let mut key = blake3::Hasher::new();
        key.update(b"tier library");
        key.update(&content);
        for &decl in decls { key.update(&((decl as usize - begin) as u64).to_le_bytes()); }
        let hash = *key.finalize().as_bytes();
        let name = mk_name(&module);
        // Calls use the current runtime entry even when two compiled functions have the same producer.
        let indirect = decls.iter().map(|&decl| name_string(unsafe { ctor_get(decl, 0) })).collect();
        let result = lean_native::module_library(&dir, name, &hash, (begin, size), decls, indirect,
            native_mode() == NativeMode::Profile);
        dec(name);
        (result.unwrap_or_else(|e| panic!("native code for {module}: {e}")), hash)
    })
}

/// Use the library `lib` of declarations `decls` of the image at `begin` from now on, and keep it for later runs.
fn install<C: Core>(rt: &mut Rt<MetaHost<C>>, begin: usize, content: [u8; 32], decls: &[O], lib: &Path, hash: [u8; 32]) {
    let im = rt.host.built_native.images.get_mut(&begin).expect("a registered image");
    let module = im.module.clone();
    im.native.extend(decls.iter().map(|&d| (d as usize - begin) as u64));
    im.libraries += 1;
    let installed = load(rt, lib, &module, begin, hash);
    let dir = cache_dir().join("native").join("built");
    let entry = library_entry(lib, hash, begin, decls);
    crate::instr::uncharged(|| {
        let _ = update_profile(&profile_path(&dir, &module), content, |p| {
            if !p.libraries.iter().any(|l| l.file == entry.file) { p.libraries.push(entry); }
        });
    });
    if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
        eprintln!("[native] {module}: {} hot functions, {} installed", decls.len(), installed);
    }
}

fn library_entry(lib: &Path, hash: [u8; 32], begin: usize, decls: &[O]) -> Library {
    let file = lib.file_name().and_then(|f| f.to_str()).expect("a native cache file name").to_string();
    Library { file, hash, decls: decls.iter().map(|&d| (d as usize - begin) as u64).collect() }
}

/// Compile the declarations that ran often since the last call, on other threads, and use the native code of those
/// compiled since the last call from now on. An interpreted invocation finishes in its original tier.
pub(super) fn promote<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    let (done, running): (Vec<_>, Vec<_>) = std::mem::take(&mut rt.host.built_native.in_flight).into_iter().partition(|f| f.job.is_finished());
    rt.host.built_native.in_flight = running;
    for f in done {
        let lib = f.job.join().expect("a native compile thread").unwrap_or_else(|e| panic!("native code: {e}"));
        rt.host.built_native.compiled += 1;
        install(rt, f.begin, f.content, &f.decls, &lib, f.hash);
    }
    let hot = rt.take_hot_ir();
    for (begin, mut decls) in by_image(rt, hot) {
        let Some(content) = rt.host.built_native.images.get_mut(&begin).expect("a registered image").content() else { continue };
        decls.sort_unstable_by_key(|&decl| decl as usize);
        decls.dedup();
        match start_library(rt, begin, content, &decls) {
            (lean_native::ModuleLibrary::Cached(lib), hash) => install(rt, begin, content, &decls, &lib, hash),
            (pending, hash) => {
                let job = std::thread::spawn(move || pending.finish());
                rt.host.built_native.in_flight.push(InFlight { begin, content, decls, hash, job });
            }
        }
    }
}

/// At the end of a run: give each dependency whose functions ran from their IR one library of those and of the ones
/// compiled before, for later runs, in place of the module's libraries so far. The libraries compile in parallel.
pub(super) fn consolidate<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    // Libraries still compiling for this run: what they hold ran from IR, so the module's one library has it.
    for f in std::mem::take(&mut rt.host.built_native.in_flight) {
        let _ = f.job.join();
    }
    let ran: Vec<O> = rt.ran_from_ir().into_iter().map(|(_, decl, _)| decl as O).filter(|&d| !d.is_null()).collect();
    let mut ran = by_image(rt, ran);
    let begins: Vec<usize> = rt.host.built_native.images.keys().copied().collect();
    let mut jobs = Vec::new();
    for begin in begins {
        let decls = ran.remove(&begin).unwrap_or_default();
        let im = rt.host.built_native.images.get_mut(&begin).expect("a registered image");
        // A module the build makes is made anew by the next build: only its code that runs often is compiled.
        if matches!(im.source, Source::Output { .. }) || decls.is_empty() && im.libraries <= 1 { continue; }
        let Some(content) = im.content() else { continue };
        let module = im.module.clone();
        let mut all: BTreeSet<u64> = im.native.clone();
        all.extend(decls.iter().map(|&d| (d as usize - begin) as u64));
        if all.len() == im.native.len() && im.libraries <= 1 { continue; }
        let all: Vec<O> = all.into_iter().map(|off| (begin + off as usize) as O).collect();
        let (library, hash) = start_library(rt, begin, content, &all);
        let decls: Vec<u64> = all.iter().map(|&d| (d as usize - begin) as u64).collect();
        jobs.push((module, content, hash, decls, library));
    }
    let counter = crate::instr::ProcessTree::start();
    let compiled = jobs.iter().filter(|j| matches!(j.4, lean_native::ModuleLibrary::Pending { .. })).count();
    let queue = std::sync::Mutex::new(jobs);
    let finished = std::sync::Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    crate::instr::uncharged(|| std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                let Some((module, content, hash, decls, library)) = queue.lock().unwrap().pop() else { break };
                let lib = library.finish().unwrap_or_else(|e| panic!("native code for {module}: {e}"));
                let file = lib.file_name().and_then(|f| f.to_str()).expect("a native cache file name").to_string();
                finished.lock().unwrap().push((module, content, Library { file, hash, decls }));
            });
        }
    }));
    rt.host.built_native.compiled += compiled;
    rt.host.built_native.compile_instructions += counter.count().unwrap_or(0);
    let dir = cache_dir().join("native").join("built");
    for (module, content, entry) in finished.into_inner().unwrap() {
        if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
            eprintln!("[native] {module}: one library of {} functions for later runs", entry.decls.len());
        }
        crate::instr::uncharged(|| {
            let _ = update_profile(&profile_path(&dir, &module), content, |p| p.libraries = vec![entry]);
        });
    }
}
