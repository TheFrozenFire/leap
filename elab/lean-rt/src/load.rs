//! An interpreter for an import closure: every IR declaration, externs resolved to primitives or to their
//! `@[export]` implementations, and `[init]` declarations bound to their initializers.
use crate::images::Images;
use crate::interp::{Host, Rt, SharedImports};
use crate::name::name_string;
mod directory;
pub(crate) use directory::FunctionIndex;
use crate::obj::*;
use crate::region;
use rustc_hash::FxHashMap;

/// The `ParametricAttribute` entries `(declName, value)` of extension `ext` in each module's image built with the IR
/// the runtime loads (`Images::ir_extension_entries`): its private part, which holds those of the other parts too.
fn parametric(im: &Images, ext: &str) -> Result<Vec<(usize, O, O)>, region::Error> {
    let mut v = Vec::new();
    for (i, es) in im.ir_extension_entries(ext)? {
        for k in 0..unsafe { array_size(es) } {
            let p = unsafe { array_get(es, k) };
            v.push(unsafe { (i, ctor_get(p, 0), ctor_get(p, 1)) });
        }
    }
    Ok(v)
}

/// Build the interpreter for these imported images. `setup` registers the host's overrides. The initializers
/// (`[builtin_init]`, then `[init]`, each in import order) are listed in `init_order`, for [`Rt::run_inits`], with their
/// images in `init_origins`. The IR of the images `first` marks registers before the others': the runtime's functions are
/// named, a name's first declaration its function, so that of a running program's own import closure is the program's,
/// whatever other image of its set declares the same name. A module the program imports at run time that calls such a
/// name of its own gets the program's: stock interprets each environment's declarations apart.
pub fn load<H: Host>(host: H, im: Images, first: &[bool], setup: impl FnOnce(&mut Rt<H>)) -> Result<(Rt<H>, Images), region::Error> {
    let mut rt = Rt::new(host);
    crate::prims::register(&mut rt);
    setup(&mut rt);
    let cache = directory::Cache::new(&rt, &im, first);
    rt.directory_key = cache.as_ref().map(|c| c.key);
    if let Some(cache) = &cache && cache.restore(&mut rt, &im)? {
        rt.fns.finish_image_imports();
        return Ok((rt, im));
    }
    let marked = |i: usize| first.get(i).copied().unwrap_or(false);
    for pass in [true, false] {
        for (i, m) in im.modules().iter().enumerate() {
            if marked(i) != pass { continue; }
            if let Some(ds) = Images::entries(m.ir.root, "Lean.IR.declMapExt") {
                for k in 0..unsafe { array_size(ds) } {
                    rt.add_decl(unsafe { array_get(ds, k) });
                }
            }
        }
    }
    rt.refuse_signature_errors();
    rt.link_reduced();
    let mut exports: FxHashMap<String, O> = FxHashMap::default();
    for (_, decl, sym) in parametric(&im, "Lean.exportAttr")? {
        exports.insert(name_string(sym), decl);
    }
    for f in 0..rt.fns.len() {
        let syms = match &rt.fns[f].head {
            Some(h) => h.extern_symbols().unwrap_or_default().to_vec(),
            None => continue,
        };
        for s in syms {
            if let Some(&imp) = exports.get(&s)
                && let Some(i) = rt.find(imp)
            {
                rt.export(f as u32, i);
            }
        }
    }
    // An initializer's declaration, and its initializing function, have IR in the image that declares them: one
    // without is a broken image, on which stock's import fails too.
    let missing = |what: &str, ext: &str, d: O| region::Error::Format(format!("{ext}: {what} {} has no IR declaration", name_string(d)));
    for ext in ["Lean.builtinInitAttr", "Lean.regularInitAttr"] {
        for (image, decl, init) in parametric(&im, ext)? {
            let d = rt.find(decl).ok_or_else(|| missing("the declaration", ext, decl))?;
            if !is_scalar(init) {
                let i = rt.find(init).ok_or_else(|| missing("the initializer", ext, init))?;
                rt.inits.insert(d, i);
            }
            rt.init_order.push(d);
            rt.init_origins.push((image, ext == "Lean.regularInitAttr"));
        }
    }
    if let Some(cache) = cache { cache.save(&rt, &im)?; }
    rt.fns.finish_imports();
    Ok((rt, im))
}

/// Build a runtime over an already linked import directory from another runtime in this process.
pub fn load_shared<H: Host>(host: H, im: Images, shared: SharedImports<H>, setup: impl FnOnce(&mut Rt<H>)) -> (Rt<H>, Images) {
    let mut rt = Rt::new(host);
    crate::prims::register(&mut rt);
    setup(&mut rt);
    rt.install_shared_imports(shared);
    (rt, im)
}
