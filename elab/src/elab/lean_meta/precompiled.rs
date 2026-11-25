//! Native code for the build's modules that Lake precompiles (`precompileModules` on their library or package), as
//! stock compiles them to shared libraries and loads them into their importers. A module's library is compiled from its
//! IR declarations and kept by the code they compile to (`lean_native::module_code`): the first process that imports
//! the module builds it, its compile charged to that process's work as stock's build pays it, and every importer loads
//! it. A dependency's module that Lake precompiled (stock's shared library for it beside its olean) gets its native code
//! the same way in the processes that import it. No other module gets native code beyond the toolchain's library.
use super::{MetaHost, NativeMode, cache_dir, native_mode};
use crate::core::Core;
use lean_rt::interp::Rt;
use lean_rt::native::ModuleSource;
use lean_rt::obj::{O, array_get, array_size};
use rustc_hash::FxHashSet;
use std::cell::RefCell;

thread_local! {
    /// The build's modules that Lake precompiles, by name.
    static PRECOMPILED: RefCell<FxHashSet<String>> = RefCell::new(FxHashSet::default());
    /// The precompiled modules whose library this process has loaded.
    static LOADED: RefCell<FxHashSet<String>> = RefCell::new(FxHashSet::default());
}

/// The build's modules that Lake precompiles.
pub fn set_precompiled(modules: impl IntoIterator<Item = String>) {
    PRECOMPILED.with(|p| *p.borrow_mut() = modules.into_iter().collect());
}

/// Give the runtime the native code of build module `module`, of IR declarations `decls` (an array, borrowed), when
/// Lake precompiles it.
pub(super) fn load<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, name: O, decls: O) {
    if PRECOMPILED.with(|p| p.borrow().contains(module)) { install(rt, module, name, decls); }
}

/// Whether Lake precompiled the module `module` whose olean is at `olean` (with or without its extension): stock's
/// shared library for it, `PACKAGE_MODULE.so` with the name's components joined by `_`, lies in the library directory.
pub(super) fn stock_precompiled(olean: &std::path::Path, module: &str) -> bool {
    let Some(dir) = (0..module.split('.').count()).try_fold(olean, |p, _| p.parent()) else { return false };
    let suffix = format!("_{}.so", module.replace('.', "_"));
    std::fs::read_dir(dir).is_ok_and(|entries| entries.flatten().any(|e| e.file_name().to_str().is_some_and(|n| n.ends_with(&suffix))))
}

/// Give the runtime the native code of module `module`, of IR declarations `decls` (an array, borrowed): once per
/// process, building its library first when no process has.
pub(super) fn install<C: Core>(rt: &mut Rt<MetaHost<C>>, module: &str, name: O, decls: O) {
    if native_mode() == NativeMode::Off || rt.host.native_lib.is_none() || LOADED.with(|l| l.borrow().contains(module)) { return; }
    LOADED.with(|l| l.borrow_mut().insert(module.to_string()));
    let decls: Vec<O> = (0..unsafe { array_size(decls) }).map(|i| unsafe { array_get(decls, i) }).collect();
    let indirect = rt.not_from_ir().into_iter().collect();
    let code = lean_native::module_code(name, &decls, indirect);
    let dir = cache_dir().join("native");
    let lib = dir.join("precompiled").join(format!("{}.so", code.key));
    if !lean_native::used(&lib) {
        std::fs::create_dir_all(lib.parent().expect("the precompiled libraries' directory"))
            .unwrap_or_else(|e| panic!("{}: {e}", lib.display()));
        // The compile's own instructions are this thread's; its tools' (opt, llc, the linker) are charged with them.
        let (tree, own) = (crate::instr::ProcessTree::start(), crate::instr::raw());
        lean_native::build_module(&code, &dir, &lib).unwrap_or_else(|e| panic!("native code for {module}: {e}"));
        let tools = tree.count().unwrap_or(0).saturating_sub(crate::instr::raw() - own);
        crate::instr::set_background(crate::instr::background() + tools);
        if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
            eprintln!("[native] {module} (precompiled): compiled in {:.3} G instructions here and {:.3} G in its tools",
                (crate::instr::raw() - own) as f64 / 1e9, tools as f64 / 1e9);
        }
    }
    let loaded = rt.load_native(&lib, &mut |n| (lean_rt::name::name_string(n) == module).then_some(ModuleSource::Declarations))
        .unwrap_or_else(|e| panic!("native code for {module}: {e}"));
    if std::env::var_os("LEAP_NATIVE_REPORT").is_some() {
        eprintln!("[native] {module} (precompiled): {} functions installed at load", loaded.functions);
    }
}
