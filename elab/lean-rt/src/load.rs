//! An interpreter for an import closure: every IR declaration, externs resolved to primitives or to their
//! `@[export]` implementations, and `[init]` declarations bound to their initializers.
use crate::images::Images;
use crate::interp::{Host, Rt};
use crate::name::name_string;
mod directory;
pub(crate) use directory::FunctionIndex;
use crate::obj::*;
use crate::region;
use rustc_hash::FxHashMap;

/// The `ParametricAttribute` entries `(declName, value)` of extension `ext` in the private part of each
/// module's `.olean` (which holds those of the other parts too).
fn parametric(im: &mut Images, ext: &str) -> Result<Vec<(usize, O, O)>, region::Error> {
    let mut v = Vec::new();
    for &(i, [_, es]) in im.extension_entries(ext)? {
        if !es.is_null() {
            for k in 0..unsafe { array_size(es) } {
                let p = unsafe { array_get(es, k) };
                v.push(unsafe { (i, ctor_get(p, 0), ctor_get(p, 1)) });
            }
        }
    }
    Ok(v)
}

/// Build the interpreter for these imported images. `setup` registers the host's overrides. The initializers
/// (`[builtin_init]`, then `[init]`, each in import order) are listed in `init_order`, for [`Rt::run_inits`], but for
/// the `[init]` ones of the images named in `imported_later`, which the host runs when it imports those modules, as
/// Lean's import does.
pub fn load<H: Host>(host: H, mut im: Images, imported_later: &rustc_hash::FxHashSet<String>, setup: impl FnOnce(&mut Rt<H>)) -> Result<(Rt<H>, Images), region::Error> {
    let mut rt = Rt::new(host);
    crate::prims::register(&mut rt);
    setup(&mut rt);
    let cache = directory::Cache::new(&rt, &im, imported_later);
    rt.directory_key = cache.as_ref().map(|c| c.key);
    if let Some(cache) = &cache && cache.restore(&mut rt, &im)? {
        rt.fns.finish_imports();
        return Ok((rt, im));
    }
    for m in &im.modules {
        if let Some(ds) = Images::entries(m.ir.root, "Lean.IR.declMapExt") {
            for i in 0..unsafe { array_size(ds) } {
                rt.add_decl(unsafe { array_get(ds, i) });
            }
        }
    }
    rt.refuse_signature_errors();
    rt.link_reduced();
    let mut exports: FxHashMap<String, O> = FxHashMap::default();
    for (_, decl, sym) in parametric(&mut im, "Lean.exportAttr")? {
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
    let later: Vec<bool> = im.modules.iter().map(|m| imported_later.contains(&name_string(m.name))).collect();
    for ext in ["Lean.builtinInitAttr", "Lean.regularInitAttr"] {
        for (module, decl, init) in parametric(&mut im, ext)? {
            // `[init]` runs at import, `[builtin_init]` at startup only.
            if ext == "Lean.regularInitAttr" && later[module] { continue; }
            let Some(d) = rt.find(decl) else { continue };
            if is_scalar(init) {
                rt.init_order.push(d);
            } else if let Some(i) = rt.find(init) {
                rt.inits.insert(d, i);
                rt.init_order.push(d);
            }
        }
    }
    if let Some(cache) = cache { cache.save(&rt, &im)?; }
    rt.fns.finish_imports();
    Ok((rt, im))
}
