//! The images of an import closure: each module's `.ir` (with `.ir.sig`) and, on demand, its `.olean`
//! parts, found on a search path laid out as Lean's `LEAN_PATH` (`A/B/C.ir` for module `A.B.C`).
use crate::name::{Comp, NameKey, components, name_string};
use crate::obj::*;
use crate::region::{self, Region, module_data};
use std::path::PathBuf;
use std::rc::Rc;
use rustc_hash::FxHashMap;

pub struct Module {
    pub name: O,
    pub ir: Region,
    pub ir_sig: Option<Region>,
    /// `.olean`, `.olean.server`, `.olean.private`, once loaded.
    pub olean: Option<[Region; 3]>,
    pub path: PathBuf,
    /// For a module whose `.olean` parts are provided and whose IR is the search path's, the image built with that IR:
    /// its private `.olean` part (or, outside the module system, the IR's own `.olean`), once loaded.
    ir_olean: Option<Region>,
    ir_provided: bool,
}

/// A module's image made from elsewhere than its `.olean` and `.ir` on the search path (an artifact of our own build):
/// its `.olean` parts, and its IR unless the module's `.ir` on the search path is to be loaded as its IR. A root is a
/// `ModuleData`; the IR's imports are the module's.
pub struct Provided {
    pub ir: Option<Region>,
    pub olean: [Region; 3],
    pub path: PathBuf,
}

/// Nonempty directory rows are kept in module order. A null slot denotes a missing entry.
pub type ImageEntries = FxHashMap<Rc<str>, Vec<(usize, [O; 2])>>;

pub struct Images {
    pub search: Vec<PathBuf>,
    pub modules: Vec<Module>,
    /// Changes when another immutable object region is mapped.
    pub generation: usize,
    entries: Option<ImageEntries>,
    pub registration_cache: Option<(PathBuf, blake3::Hash)>,
}

fn rel_path(n: O) -> PathBuf {
    let mut p = PathBuf::new();
    for c in unsafe { components(n) } {
        match c {
            Comp::Str(s) => p.push(s),
            Comp::Num(k) => p.push(k.to_string()),
        }
    }
    p
}

impl Images {
    pub fn new(search: Vec<PathBuf>) -> Self {
        Images { search, modules: Vec::new(), generation: 1, entries: None, registration_cache: None }
    }

    /// The images of `roots` and their imports, a module `provided` gives taken from it.
    pub fn imported(search: Vec<PathBuf>, roots: &[O], provided: &mut dyn FnMut(&str) -> Option<Provided>) -> Result<Self, region::Error> {
        let mut images = Self::new(search);
        images.load(roots, provided)?;
        Ok(images)
    }

    /// The first array of each extension in each public and private image, in import order.
    pub fn entry_directory(&mut self) -> Result<&ImageEntries, region::Error> {
        if self.entries.is_none() {
            let mut directory = ImageEntries::default();
            let mut names = FxHashMap::default();
            for i in 0..self.modules.len() {
                let parts = self.olean(i)?;
                for (side, part) in [0, 2].into_iter().enumerate() {
                    let entries = unsafe { ctor_get(parts[part].root, module_data::ENTRIES) };
                    for k in 0..unsafe { array_size(entries) } {
                        let pair = unsafe { array_get(entries, k) };
                        let name = unsafe { ctor_get(pair, 0) };
                        let text = names.entry(NameKey(name)).or_insert_with(|| Rc::from(name_string(name)));
                        let rows = directory.entry(Rc::clone(text)).or_default();
                        if rows.last().is_none_or(|r| r.0 != i) {
                            rows.push((i, [std::ptr::null_mut(); 2]));
                        }
                        let slot = &mut rows.last_mut().unwrap().1[side];
                        if slot.is_null() { *slot = unsafe { ctor_get(pair, 1) }; }
                    }
                }
            }
            self.entries = Some(directory);
        }
        Ok(self.entries.as_ref().unwrap())
    }

    pub fn extension_entries(&mut self, ext: &str) -> Result<&[(usize, [O; 2])], region::Error> {
        Ok(self.entry_directory()?.get(ext).map_or(&[], Vec::as_slice))
    }

    /// The entries of extension `ext` in each module's image built with the IR the runtime loads, in module order:
    /// its private `.olean` part, but for a module whose `.olean` parts are provided and whose IR is the search path's,
    /// that IR's own image. The loader reads its initializers and exports from them, so that their names are the
    /// loaded IR's, while elaboration reads the provided parts.
    pub fn ir_extension_entries(&mut self, ext: &str) -> Result<Vec<(usize, O)>, region::Error> {
        let mut out = Vec::new();
        for i in 0..self.modules.len() {
            let root = if self.modules[i].ir_provided {
                self.olean(i)?[2].root
            } else {
                if self.modules[i].ir_olean.is_none() {
                    let m = &self.modules[i];
                    let image = if m.ir_sig.is_some() { module_parts(&m.path)?[2] } else { m.ir };
                    self.modules[i].ir_olean = Some(image);
                }
                self.modules[i].ir_olean.expect("loaded above").root
            };
            if let Some(es) = Self::entries(root, ext) {
                out.push((i, es));
            }
        }
        Ok(out)
    }

    pub fn index_entries(entries: O) -> FxHashMap<String, O> {
        let mut index = FxHashMap::default();
        for i in 0..unsafe { array_size(entries) } {
            let pair = unsafe { array_get(entries, i) };
            let name = name_string(unsafe { ctor_get(pair, 0) });
            index.entry(name).or_insert_with(|| unsafe { ctor_get(pair, 1) });
        }
        index
    }

    /// Install borrowed arrays from this module's mapped images. The mappings own them for the process lifetime.
    pub fn set_entry_directory(&mut self, entries: ImageEntries) {
        self.entries = Some(entries);
    }

    /// The path of module `n` without extension: where its `.olean` is.
    fn locate(&self, n: O) -> Option<PathBuf> {
        let rel = rel_path(n);
        let mut candidate = PathBuf::new();
        for dir in &self.search {
            candidate.clear();
            candidate.push(dir);
            candidate.push(&rel);
            candidate.set_extension("olean");
            if candidate.exists() {
                return Some(dir.join(&rel));
            }
        }
        None
    }

    fn locate_text(&self, n: &str) -> Option<PathBuf> {
        let name = mk_name(n);
        let path = self.locate(name);
        dec(name);
        path
    }

    /// Load the IR of `roots` and everything they import, in import order (dependencies first), a module `provided`
    /// gives taken from it.
    pub fn load(&mut self, roots: &[O], provided: &mut dyn FnMut(&str) -> Option<Provided>) -> Result<(), region::Error> {
        self.entries = None;
        self.registration_cache = None;
        let mut seen = rustc_hash::FxHashSet::default();
        // Depth-first, post-order, with an explicit stack: (module, its image, next import index).
        type Image = (Region, Option<Region>, PathBuf, Option<([Region; 3], bool)>);
        let mut stack: Vec<(O, Option<Image>, usize)> = roots.iter().rev().map(|&r| (r, None, 0)).collect();
        while let Some((n, img, next)) = stack.pop() {
            let (ir, ir_sig, path, olean) = match img {
                Some(x) => x,
                None => {
                    if !seen.insert(NameKey(n)) {
                        continue;
                    }
                    let given = provided(&name_string(n));
                    let (ir, ir_sig, path) = match given.as_ref().and_then(|p| p.ir.map(|ir| (ir, p.path.clone()))) {
                        Some((ir, path)) => (ir, None, path),
                        None => {
                            let Some(path) = self.locate(n) else {
                                return Err(region::Error::Format(format!("module {} not found", name_string(n))));
                            };
                            // A module of the module system has its IR in `.ir`; others in their only `.olean`.
                            let ir_path = path.with_extension("ir");
                            if ir_path.exists() {
                                let sig = region::read(&path.with_extension("ir.sig"), &[])?;
                                (region::read(&ir_path, &[sig])?, Some(sig), path)
                            } else {
                                (region::read(&path.with_extension("olean"), &[])?, None, path)
                            }
                        }
                    };
                    (ir, ir_sig, path, given.map(|p| (p.olean, p.ir.is_some())))
                }
            };
            let imports = unsafe { ctor_get(ir.root, module_data::IMPORTS) };
            let next_import = (next..unsafe { array_size(imports) }).find_map(|i| {
                let m = unsafe { ctor_get(array_get(imports, i), 0) };
                (!seen.contains(&NameKey(m))).then_some((i + 1, m))
            });
            if let Some((next, m)) = next_import {
                stack.push((n, Some((ir, ir_sig, path, olean)), next));
                stack.push((m, None, 0));
            } else {
                let ir_provided = olean.is_none_or(|(_, provided)| provided);
                self.modules.push(Module { name: n, ir, ir_sig, olean: olean.map(|(parts, _)| parts), path, ir_olean: None, ir_provided });
                self.generation += 1;
            }
        }
        Ok(())
    }

    /// The entries of extension `ext` in module `m`'s image root (`ModuleData.entries`).
    pub fn entries(root: O, ext: &str) -> Option<O> {
        unsafe {
            let es = ctor_get(root, module_data::ENTRIES);
            for i in 0..array_size(es) {
                let p = array_get(es, i);
                if name_string(ctor_get(p, 0)) == ext {
                    return Some(ctor_get(p, 1));
                }
            }
        }
        None
    }

    /// Map module `i`'s `.olean` parts (a module outside the module system has one, its IR image).
    pub fn olean(&mut self, i: usize) -> Result<[Region; 3], region::Error> {
        if let Some(r) = self.modules[i].olean {
            return Ok(r);
        }
        let parts = if self.modules[i].ir_sig.is_some() {
            module_parts(&self.modules[i].path)?
        } else {
            let r = self.modules[i].ir;
            [r, r, r]
        };
        self.modules[i].olean = Some(parts);
        self.generation += 1;
        Ok(parts)
    }

    /// Map the `.ir` (with its `.ir.sig`) of module `n` on the search path, which need not be among the loaded modules;
    /// `None` when it has none there.
    pub fn find_ir(&self, n: &str) -> Result<Option<Region>, region::Error> {
        let Some(path) = self.locate_text(n) else { return Ok(None) };
        let ir_path = path.with_extension("ir");
        if !ir_path.exists() {
            return Ok(None);
        }
        let sig = region::read(&path.with_extension("ir.sig"), &[])?;
        region::read(&ir_path, &[sig]).map(Some)
    }

    /// Map the `.olean` parts of module `n` on the search path, which need not be among the loaded modules; `None`
    /// when it is not on the path.
    pub fn find_olean(&self, n: &str) -> Result<Option<[Region; 3]>, region::Error> {
        let Some(path) = self.locate_text(n) else { return Ok(None) };
        if path.with_extension("ir").exists() {
            return module_parts(&path).map(Some);
        }
        let r = region::read(&path.with_extension("olean"), &[])?;
        Ok(Some([r, r, r]))
    }
}

/// The parts of the module-system module at `path` (without extension): `.olean`, `.olean.server`, `.olean.private`.
fn module_parts(path: &std::path::Path) -> Result<[Region; 3], region::Error> {
    let a = region::read(&path.with_extension("olean"), &[])?;
    let b = region::read(&path.with_extension("olean.server"), &[a])?;
    let c = region::read(&path.with_extension("olean.private"), &[a, b])?;
    Ok([a, b, c])
}

/// A name object built from a dotted string (components without dots).
pub fn mk_name(s: &str) -> O {
    let mut n = bx(0);
    for c in s.split('.') {
        n = crate::name::mk_name_str(n, c);
    }
    n
}
