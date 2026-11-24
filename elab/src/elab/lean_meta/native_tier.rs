//! Native code for the interpreted functions of the modules the build makes and of the dependencies, whose code the
//! toolchain's library leaves to the interpreter as stock does (stock's own toolchain code is compiled ahead, a
//! project's dependencies are interpreted). A function that runs often is compiled during the run ([`promote`]), or
//! loaded from the library another process of the build compiled of it. A run's end records the functions of each
//! dependency that ran from its IR ([`record`]); once all its processes are done, the build compiles, for each module
//! they recorded, a library of those beside its largest one ([`compile_recorded`]), which later runs load before they
//! execute.
use super::{MetaHost, NativeMode, cache_dir, env, native_mode};
use crate::core::Core;
use lean_rt::images::{Images, mk_name};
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
    content: [u8; 32],
    source: Source,
    /// The declarations (offsets in the image) of the libraries loaded for it: native code before they run.
    native: BTreeSet<u64>,
    /// How many libraries its code is in: the build's end makes them one.
    libraries: usize,
    /// The files of the libraries loaded for it.
    loaded: BTreeSet<String>,
}

enum Source {
    Dependency,
    Output,
}

/// A library of an image's declarations being compiled on another thread.
struct InFlight {
    begin: usize,
    content: [u8; 32],
    decls: Vec<O>,
    hash: [u8; 32],
    /// The library, and the instructions compiling it took (its thread's and child processes').
    job: std::thread::JoinHandle<Result<(PathBuf, u64, u64), String>>,
}

#[derive(Default)]
pub(super) struct Tier {
    pub(super) images: BTreeMap<usize, TierImage>,
    in_flight: Vec<InFlight>,
    pub(super) libraries: FxHashSet<String>,
    pub(super) compiled: usize,
    pub(super) compile_instructions: u64,
    pub(super) compile_cycles: u64,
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

/// The libraries of module `module`'s image of content `content`: those compiled during runs, until the build's end
/// replaces them with one of all its functions that ran; and the functions that ran from its IR in runs since.
#[derive(serde::Serialize, serde::Deserialize)]
struct Profile {
    module: String,
    content: [u8; 32],
    libraries: Vec<Library>,
    ran: BTreeSet<u64>,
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

/// Change the profile at `path` of module `module`'s image of content `content` with `change`, under the profile's lock.
fn update_profile(path: &Path, module: &str, content: [u8; 32], change: impl FnOnce(&mut Profile)) -> std::io::Result<()> {
    let locks = path.with_file_name(".tier-locks");
    std::fs::create_dir_all(&locks)?;
    let lock = std::fs::OpenOptions::new().write(true).create(true).truncate(false)
        .open(locks.join(path.file_name().expect("a profile file name")))?;
    lock.lock()?;
    let mut profile = read_profile(path).filter(|profile| profile.content == content)
        .unwrap_or_else(|| Profile { module: module.into(), content, libraries: Vec::new(), ran: BTreeSet::new() });
    change(&mut profile);
    let payload = bincode::serialize(&profile).expect("encode a tier profile");
    crate::env::replace_parts(path, &[blake3::hash(&payload).as_bytes(), &payload])
}

/// Register an immutable output before its importers run. Its code compiled before is loaded from the cache.
pub(super) fn remember<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, region: Region, content: [u8; 32]) {
    let (begin, size) = (region.begin, region.size);
    register(rt, TierImage { module: module.into(), begin, size, content, source: Source::Output, native: BTreeSet::new(), libraries: 0, loaded: BTreeSet::new() });
}

/// Register a dependency's IR image, of content `hash`, which the environment's library does not compile.
pub(super) fn remember_dependency<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, begin: usize, size: usize, hash: [u8; 32]) {
    register(rt, TierImage { module: module.into(), begin, size, content: hash, source: Source::Dependency, native: BTreeSet::new(), libraries: 0, loaded: BTreeSet::new() });
}

fn register<C: Core>(rt: &mut Rt<MetaHost<C>>, mut im: TierImage) {
    if rt.host.native_lib.is_none() || rt.trace { return; }
    if rt.host.built_native.images.is_empty() { rt.track_ir(); }
    let dir = cache_dir().join("native").join("built");
    if let Some(profile) = read_profile(&profile_path(&dir, &im.module))
        && im.content == profile.content
    {
        for library in profile.libraries {
            let Some(key) = library.file.strip_suffix(".so") else { continue };
            if key.len() != 32 || !key.bytes().all(|b| b.is_ascii_hexdigit()) { continue; }
            let lib = dir.join(&library.file);
            if lean_native::used(&lib) {
                load(rt, &lib, &im.module, im.begin, library.hash);
                im.native.extend(&library.decls);
                im.libraries += 1;
                im.loaded.insert(library.file);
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
            && (matches!(im.source, Source::Dependency) || env::build_ir_decl(rt, unsafe { ctor_get(decl, 0) }) == Some(decl))
        {
            groups.entry(begin).or_default().push(decl);
        }
    }
    groups
}

/// The library of declarations `decls` (sorted) of module `module`'s image of content `content` at `begin`, of `size`
/// bytes: from the cache, or its LLVM IR written for [`lean_native::ModuleLibrary::finish`] to compile on any thread;
/// with its descriptor identity.
fn tier_library(module: &str, begin: usize, size: usize, content: [u8; 32], decls: &[O]) -> (lean_native::ModuleLibrary, [u8; 32]) {
    crate::instr::uncharged(|| {
        // The selected declaration offsets distinguish libraries over the same image.
        let mut key = blake3::Hasher::new();
        key.update(b"tier library");
        key.update(&content);
        for &decl in decls { key.update(&((decl as usize - begin) as u64).to_le_bytes()); }
        let hash = *key.finalize().as_bytes();
        let name = mk_name(module);
        // Calls use the current runtime entry even when two compiled functions have the same producer.
        let indirect = decls.iter().map(|&decl| name_string(unsafe { ctor_get(decl, 0) })).collect();
        let result = lean_native::module_library(&built_dir(), name, &hash, (begin, size), decls, indirect,
            native_mode() == NativeMode::Profile);
        dec(name);
        (result.unwrap_or_else(|e| panic!("native code for {module}: {e}")), hash)
    })
}

fn built_dir() -> PathBuf {
    cache_dir().join("native").join("built")
}

/// Compile `library` on this thread, counting its instructions and cycles, its child processes' included.
fn finish(library: lean_native::ModuleLibrary) -> Result<(PathBuf, u64, u64), String> {
    let counter = crate::instr::ProcessTree::start();
    let lib = library.finish()?;
    Ok((lib, counter.count().unwrap_or(0), counter.cycles().unwrap_or(0)))
}

/// Use the library `lib` of declarations `decls` of the image at `begin` from now on, and keep it for later runs.
fn install<C: Core>(rt: &mut Rt<MetaHost<C>>, begin: usize, content: [u8; 32], decls: &[O], lib: &Path, hash: [u8; 32]) {
    let entry = library_entry(lib, hash, begin, decls);
    let im = rt.host.built_native.images.get_mut(&begin).expect("a registered image");
    let module = im.module.clone();
    im.native.extend(&entry.decls);
    im.libraries += 1;
    im.loaded.insert(entry.file.clone());
    let installed = load(rt, lib, &module, begin, hash);
    keep(&module, content, entry);
    if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
        eprintln!("[native] {module}: {} hot functions, {} installed", decls.len(), installed);
    }
}

/// Keep library `entry` in module `module`'s profile, for the build's other processes and later runs.
fn keep(module: &str, content: [u8; 32], entry: Library) {
    crate::instr::uncharged(|| {
        let _ = update_profile(&profile_path(&built_dir(), module), module, content, |p| {
            if !p.libraries.iter().any(|l| l.file == entry.file) { p.libraries.push(entry); }
        });
    });
}

fn library_entry(lib: &Path, hash: [u8; 32], begin: usize, decls: &[O]) -> Library {
    let file = lib.file_name().and_then(|f| f.to_str()).expect("a native cache file name").to_string();
    Library { file, hash, decls: decls.iter().map(|&d| (d as usize - begin) as u64).collect() }
}

/// Compile the declarations that ran often since the last call, on other threads, or load the library another process
/// of the build compiled of them; and use the native code of those compiled since the last call from now on. An
/// interpreted invocation finishes in its original tier.
pub(super) fn promote<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    let (done, running): (Vec<_>, Vec<_>) = std::mem::take(&mut rt.host.built_native.in_flight).into_iter().partition(|f| f.job.is_finished());
    rt.host.built_native.in_flight = running;
    for f in done {
        let (lib, instructions, cycles) = f.job.join().expect("a native compile thread").unwrap_or_else(|e| panic!("native code: {e}"));
        rt.host.built_native.compiled += 1;
        rt.host.built_native.compile_instructions += instructions;
        rt.host.built_native.compile_cycles += cycles;
        install(rt, f.begin, f.content, &f.decls, &lib, f.hash);
    }
    let hot = rt.take_hot_ir();
    for (begin, mut decls) in by_image(rt, hot) {
        decls.sort_unstable_by_key(|&decl| decl as usize);
        decls.dedup();
        let im = &rt.host.built_native.images[&begin];
        let (content, size, module) = (im.content, im.size, im.module.clone());
        if let Some(library) = compiled_elsewhere(im, &decls) {
            let lib = built_dir().join(&library.file);
            load(rt, &lib, &module, begin, library.hash);
            let im = rt.host.built_native.images.get_mut(&begin).expect("a registered image");
            im.native.extend(&library.decls);
            im.libraries += 1;
            im.loaded.insert(library.file);
            continue;
        }
        match tier_library(&module, begin, size, content, &decls) {
            (lean_native::ModuleLibrary::Cached(lib), hash) => install(rt, begin, content, &decls, &lib, hash),
            (pending, hash) => {
                let job = std::thread::spawn(move || finish(pending));
                rt.host.built_native.in_flight.push(InFlight { begin, content, decls, hash, job });
            }
        }
    }
}

/// A library of image `im` with all of declarations `decls` that this process has not loaded, in its profile.
fn compiled_elsewhere(im: &TierImage, decls: &[O]) -> Option<Library> {
    let profile = crate::instr::uncharged(|| read_profile(&profile_path(&built_dir(), &im.module)))?;
    if profile.content != im.content { return None; }
    let offsets: Vec<u64> = decls.iter().map(|&d| (d as usize - im.begin) as u64).collect();
    profile.libraries.into_iter().find(|l| {
        !im.loaded.contains(&l.file) && offsets.iter().all(|o| l.decls.binary_search(o).is_ok()) && lean_native::used(&built_dir().join(&l.file))
    })
}

/// At the end of a run: record, in each dependency's profile, its functions that ran from their IR without native code,
/// and name the module in the build's record (`LEAP_NATIVE_TIER_RECORD`) for [`compile_recorded`], also when its code
/// is in several libraries. Libraries still compiling for the run are kept.
pub(super) fn record<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    for f in std::mem::take(&mut rt.host.built_native.in_flight) {
        let (lib, instructions, cycles) = f.job.join().expect("a native compile thread").unwrap_or_else(|e| panic!("native code: {e}"));
        rt.host.built_native.compiled += 1;
        rt.host.built_native.compile_instructions += instructions;
        rt.host.built_native.compile_cycles += cycles;
        let module = rt.host.built_native.images[&f.begin].module.clone();
        keep(&module, f.content, library_entry(&lib, f.hash, f.begin, &f.decls));
    }
    let ran: Vec<O> = rt.ran_from_ir().into_iter().filter(|r| !r.2).map(|(_, decl, _)| decl as O).filter(|&d| !d.is_null()).collect();
    let mut ran = by_image(rt, ran);
    let mut recorded = String::new();
    for im in rt.host.built_native.images.values() {
        // A module the build makes is made anew by the next build: only its code that runs often is compiled.
        if matches!(im.source, Source::Output) { continue; }
        let decls: BTreeSet<u64> = ran.remove(&im.begin).unwrap_or_default().into_iter().map(|d| (d as usize - im.begin) as u64)
            .filter(|o| !im.native.contains(o)).collect();
        if decls.is_empty() && im.libraries <= 2 { continue; }
        crate::instr::uncharged(|| {
            let _ = update_profile(&profile_path(&built_dir(), &im.module), &im.module, im.content, |p| p.ran.extend(decls));
        });
        recorded += &im.module;
        recorded.push('\n');
    }
    if recorded.is_empty() { return; }
    let file = std::env::var_os("LEAP_NATIVE_TIER_RECORD").expect("LEAP_NATIVE_TIER_RECORD: the build's record of the modules to compile");
    let mut f = std::fs::OpenOptions::new().append(true).create(true).open(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    std::io::Write::write_all(&mut f, recorded.as_bytes()).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
}

/// After a build whose runs recorded the modules in the file `record` ([`record`]), for later runs: keep each module's
/// code in at most two libraries, its largest and one of the rest, so that functions that ran new compile with that
/// smaller one, which replaces the module's others. The libraries compile in parallel. Returns each compiled library's
/// module and the instructions and cycles it took.
pub(crate) fn compile_recorded(record: &Path) -> Vec<(String, u64, u64)> {
    let Ok(text) = std::fs::read_to_string(record) else { return Vec::new() };
    let modules: BTreeSet<&str> = text.lines().filter(|l| !l.is_empty()).collect();
    let path = std::env::var("LEAP_LEAN_PATH").expect("LEAP_LEAN_PATH");
    let roots: Vec<O> = modules.iter().map(|m| mk_name(m)).collect();
    let images = Images::imported(path.split(':').map(Into::into).collect(), &roots).unwrap_or_else(|e| panic!("the recorded modules' images: {e}"));
    let mut hashes = lean_rt::native::HashCache::open(cache_dir().join("image-hashes"));
    let mut jobs = Vec::new();
    for m in &images.modules {
        let module = name_string(m.name);
        if !modules.contains(module.as_str()) { continue; }
        let Some(profile) = read_profile(&profile_path(&built_dir(), &module)) else { continue };
        let content = hashes.hash(&m.path).unwrap_or_else(|e| panic!("{}: {e}", m.path.display()));
        if profile.content != content { continue; }
        // The largest library stays; the module's other functions with native code and those that ran go into one
        // more, unless that one has them all already.
        let begin = m.ir.begin;
        let base: BTreeSet<u64> = profile.libraries.iter().max_by_key(|l| l.decls.len()).map(|l| l.decls.iter().copied().collect()).unwrap_or_default();
        let others: Vec<&Library> = profile.libraries.iter().filter(|l| l.decls.len() != base.len() || !l.decls.iter().all(|o| base.contains(o))).collect();
        let mut all: BTreeSet<u64> = others.iter().flat_map(|l| l.decls.iter().copied()).collect();
        all.extend(profile.ran.iter().filter(|o| !base.contains(o)));
        if all.is_empty() || others.len() == 1 && all.len() == others[0].decls.len() { continue; }
        let decls: Vec<O> = all.iter().map(|&o| (begin + o as usize) as O).collect();
        let (library, hash) = tier_library(&module, begin, m.ir.size, content, &decls);
        jobs.push((module, content, hash, all, library));
    }
    hashes.save();
    let queue = std::sync::Mutex::new(jobs);
    let finished = std::sync::Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                let Some((module, content, hash, all, library)) = queue.lock().unwrap().pop() else { break };
                let (lib, instructions, cycles) = finish(library).unwrap_or_else(|e| panic!("native code for {module}: {e}"));
                finished.lock().unwrap().push((module, content, hash, all, lib, instructions, cycles));
            });
        }
    });
    let mut units = Vec::new();
    for (module, content, hash, all, lib, instructions, cycles) in finished.into_inner().unwrap() {
        let file = lib.file_name().and_then(|f| f.to_str()).expect("a native cache file name").to_string();
        if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
            eprintln!("[native] {module}: a library of {} functions for later runs", all.len());
        }
        let _ = update_profile(&profile_path(&built_dir(), &module), &module, content, |p| {
            // Libraries other processes added since are kept unless this one has their functions.
            p.libraries.retain(|l| !l.decls.iter().all(|o| all.contains(o)));
            p.libraries.push(Library { file, hash, decls: all.iter().copied().collect() });
            let covered: BTreeSet<u64> = p.libraries.iter().flat_map(|l| l.decls.iter().copied()).collect();
            p.ran.retain(|o| !covered.contains(o));
        });
        units.push((module, instructions, cycles));
    }
    if !units.is_empty() { lean_native::prune(&cache_dir().join("native")); }
    units
}
