//! Native promotion of the interpreted functions reached in project build outputs.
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

pub(super) struct BuildImage {
    pub(super) module: String,
    pub(super) region: Region,
    path: PathBuf,
    hash: Option<[u8; 32]>,
}

#[derive(Default)]
pub(super) struct Tier {
    pub(super) images: BTreeMap<usize, BuildImage>,
    pub(super) libraries: FxHashSet<String>,
    pub(super) compiled: usize,
    pub(super) compile_instructions: u64,
    pub(super) loaded: (usize, usize, u64),
}

/// Register an immutable output before its importers run. Until there is an output, nothing can tier up.
pub(super) fn remember<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, path: &Path, region: Region) {
    if rt.host.native_lib.is_none() || rt.trace { return; }
    if rt.host.built_native.images.is_empty() { rt.track_added_ir(); }
    rt.host.built_native.images.insert(region.begin, BuildImage {
        module: module.into(), region, path: path.into(), hash: None,
    });
}

/// Promote hot declarations backed by immutable build outputs. An interpreted invocation finishes in its
/// original tier. Native entries are used by subsequent calls.
pub(super) fn promote<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    let mut groups = BTreeMap::<usize, Vec<O>>::new();
    for decl in rt.take_hot_ir() {
        let address = decl as usize;
        if let Some((&begin, im)) = rt.host.built_native.images.range(..=address).next_back()
            && address - begin < im.region.size
            && env::build_ir_decl(rt, unsafe { ctor_get(decl, 0) }) == Some(decl)
        {
            groups.entry(begin).or_default().push(decl);
        }
    }
    for (begin, mut decls) in groups {
        let im = rt.host.built_native.images.get_mut(&begin).expect("the compiled image");
        if im.hash.is_none() {
            im.hash = crate::instr::uncharged(|| im.region.content_hash(&im.path, &[]).ok().flatten());
        }
        let Some(content) = im.hash else { continue };
        let size = im.region.size;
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
        let start = crate::instr::raw();
        let mut image = |n: O| (name_string(n) == module).then_some(lean_rt::native::Image { hash, begin });
        let loaded = rt.load_native(&lib, &mut image).unwrap_or_else(|e| panic!("native code for {module}: {e}"));
        rt.host.built_native.libraries.insert(module.clone());
        let totals = &mut rt.host.built_native.loaded;
        totals.0 += loaded.modules;
        totals.1 += loaded.functions;
        totals.2 += crate::instr::raw() - start;
        if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
            eprintln!("[native] {module}: {} hot project functions, {} installed, {}", decls.len(), loaded.functions,
                if cold { "compiled" } else { "cached" });
        }
    }
}
