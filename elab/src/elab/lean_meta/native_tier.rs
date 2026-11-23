//! Native promotion of the interpreted functions that run often: those of the modules the build makes and of the
//! dependencies, whose code the environment's library leaves to the interpreter as stock does (stock's own toolchain
//! code is compiled ahead, a project's dependencies are interpreted).
use super::{MetaHost, NativeMode, cache_dir, env, native_mode};
use crate::core::Core;
use lean_rt::images::mk_name;
use lean_rt::interp::Rt;
use lean_rt::name::name_string;
use lean_rt::obj::{O, ctor_get, dec};
use lean_rt::region::Region;
use rustc_hash::FxHashSet;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// An image whose interpreted functions are promoted when they run often.
pub(super) struct TierImage {
    pub(super) module: String,
    pub(super) begin: usize,
    pub(super) size: usize,
    source: Source,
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

#[derive(Default)]
pub(super) struct Tier {
    pub(super) images: BTreeMap<usize, TierImage>,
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
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Profile {
    content: [u8; 32],
    libraries: Vec<Library>,
}

fn profile_path(dir: &Path, module: &str) -> PathBuf {
    static COMPILER: OnceLock<[u8; 32]> = OnceLock::new();
    let mut key = blake3::Hasher::new();
    key.update(b"project IR profile");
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

fn record_profile(path: &Path, content: [u8; 32], lib: &Path, hash: [u8; 32]) -> std::io::Result<()> {
    let file = lib.file_name().and_then(|f| f.to_str()).expect("a native cache file name");
    let locks = path.with_file_name(".tier-locks");
    std::fs::create_dir_all(&locks)?;
    let lock = std::fs::OpenOptions::new().write(true).create(true).truncate(false)
        .open(locks.join(path.file_name().expect("a profile file name")))?;
    lock.lock()?;
    let mut profile = read_profile(path).filter(|profile| profile.content == content)
        .unwrap_or_else(|| Profile { content, libraries: Vec::new() });
    if profile.libraries.iter().any(|entry| entry.file == file) { return Ok(()); }
    profile.libraries.push(Library { file: file.into(), hash });
    let payload = bincode::serialize(&profile).expect("encode hot IR profile");
    crate::env::replace_parts(path, &[blake3::hash(&payload).as_bytes(), &payload])
}

/// Register an immutable output before its importers run. Previously observed hot code can be loaded from the cache.
pub(super) fn remember<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, path: &Path, region: Region) {
    let (begin, size) = (region.begin, region.size);
    register(rt, TierImage { module: module.into(), begin, size, source: Source::Output { region, path: path.into(), hash: None } });
}

/// Register a dependency's IR image, of content `hash`, which the environment's library does not compile.
pub(super) fn remember_dependency<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, begin: usize, size: usize, hash: [u8; 32]) {
    register(rt, TierImage { module: module.into(), begin, size, source: Source::Dependency(hash) });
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
            let lib = dir.join(library.file);
            if lean_native::used(&lib) {
                load(rt, &lib, &im.module, im.begin, library.hash);
                if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
                    eprintln!("[native] {}: loaded cached hot library before execution", im.module);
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

/// Promote hot declarations of the registered images: a dependency's, and a build output's that are still the
/// module's IR. An interpreted invocation finishes in its original tier. Native entries are used by subsequent calls.
pub(super) fn promote<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    let mut groups = BTreeMap::<usize, Vec<O>>::new();
    for decl in rt.take_hot_ir() {
        let address = decl as usize;
        if let Some((&begin, im)) = rt.host.built_native.images.range(..=address).next_back()
            && address - begin < im.size
            && (matches!(im.source, Source::Dependency(_)) || env::build_ir_decl(rt, unsafe { ctor_get(decl, 0) }) == Some(decl))
        {
            groups.entry(begin).or_default().push(decl);
        }
    }
    for (begin, mut decls) in groups {
        let im = rt.host.built_native.images.get_mut(&begin).expect("the compiled image");
        let Some(content) = im.content() else { continue };
        let size = im.size;
        let module = im.module.clone();
        decls.sort_unstable_by_key(|&decl| decl as usize);
        decls.dedup();
        let dir = cache_dir().join("native").join("built");
        let counter = crate::instr::ProcessTree::start();
        let (lib, hash, cold) = crate::instr::uncharged(|| {
            // The selected declaration offsets distinguish libraries over the same image.
            let mut key = blake3::Hasher::new();
            key.update(b"hot project IR");
            key.update(&content);
            for &decl in &decls { key.update(&((decl as usize - begin) as u64).to_le_bytes()); }
            let hash = *key.finalize().as_bytes();
            let name = mk_name(&module);
            // Calls use the current runtime entry even when two promoted functions have the same producer.
            let indirect = decls.iter().map(|&decl| name_string(unsafe { ctor_get(decl, 0) })).collect();
            let result = lean_native::module_library(&dir, name, &hash, (begin, size), &decls, indirect,
                native_mode() == NativeMode::Profile);
            dec(name);
            let lib = result.unwrap_or_else(|e| panic!("native code for {module}: {e}"));
            let cold = matches!(lib, lean_native::ModuleLibrary::Pending { .. });
            (lib.finish().unwrap_or_else(|e| panic!("native code for {module}: {e}")), hash, cold)
        });
        if cold {
            rt.host.built_native.compiled += 1;
            rt.host.built_native.compile_instructions += counter.count().unwrap_or(0);
        }
        let installed = load(rt, &lib, &module, begin, hash);
        crate::instr::uncharged(|| {
            let _ = record_profile(&profile_path(&dir, &module), content, &lib, hash);
        });
        if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
            eprintln!("[native] {module}: {} hot functions, {} installed, {}", decls.len(), installed,
                if cold { "compiled" } else { "cached" });
        }
    }
}
