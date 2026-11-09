//! The images of an import closure: each module's `.ir` (with `.ir.sig`) and, on demand, its `.olean`
//! parts, found on a search path laid out as Lean's `LEAN_PATH` (`A/B/C.ir` for module `A.B.C`).
use crate::name::{Comp, components, name_string};
use crate::obj::*;
use crate::region::{self, Region, module_data};
use std::path::PathBuf;

pub struct Module {
    pub name: O,
    pub ir: Region,
    /// `.olean`, `.olean.server`, `.olean.private`, once loaded.
    pub olean: Option<[Region; 3]>,
    pub path: PathBuf,
}

pub struct Images {
    pub search: Vec<PathBuf>,
    pub modules: Vec<Module>,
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
        Images { search, modules: Vec::new() }
    }

    /// The path of module `n` without extension: where its `.olean` is.
    fn locate(&self, n: O) -> Option<PathBuf> {
        let rel = rel_path(n);
        self.search.iter().map(|d| d.join(&rel)).find(|p| p.with_extension("olean").exists())
    }

    /// Load the IR of `roots` and everything they import, in import order (dependencies first).
    pub fn load(&mut self, roots: &[O]) -> Result<(), region::Error> {
        let mut seen = rustc_hash::FxHashSet::default();
        // Depth-first, post-order, with an explicit stack: (module, its image, next import index).
        let mut stack: Vec<(O, Option<(Region, PathBuf)>, usize)> = roots.iter().rev().map(|&r| (r, None, 0)).collect();
        while let Some((n, img, next)) = stack.pop() {
            let key = name_string(n);
            if img.is_none() && !seen.insert(key.clone()) {
                continue;
            }
            let (ir, path) = match img {
                Some(x) => x,
                None => {
                    let Some(path) = self.locate(n) else {
                        return Err(region::Error::Format(format!("module {key} not found")));
                    };
                    // A module of the module system has its IR in `.ir`; others in their only `.olean`.
                    let ir = if path.with_extension("ir").exists() {
                        let sig = region::read(&path.with_extension("ir.sig"), &[])?;
                        region::read(&path.with_extension("ir"), &[sig])?
                    } else {
                        region::read(&path.with_extension("olean"), &[])?
                    };
                    (ir, path)
                }
            };
            let imports = unsafe { ctor_get(ir.root, module_data::IMPORTS) };
            let mut i = next;
            let mut pushed = false;
            while i < unsafe { array_size(imports) } {
                let m = unsafe { ctor_get(array_get(imports, i), 0) };
                i += 1;
                if !seen.contains(&name_string(m)) {
                    stack.push((n, Some((ir, path.clone())), i));
                    stack.push((m, None, 0));
                    pushed = true;
                    break;
                }
            }
            if !pushed {
                self.modules.push(Module { name: n, ir, olean: None, path });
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
        let p = self.modules[i].path.with_extension("olean");
        if !self.modules[i].path.with_extension("ir").exists() {
            let r = self.modules[i].ir;
            self.modules[i].olean = Some([r, r, r]);
            return Ok([r, r, r]);
        }
        let a = region::read(&p, &[])?;
        let b = region::read(&PathBuf::from(format!("{}.server", p.display())), &[a])?;
        let c = region::read(&PathBuf::from(format!("{}.private", p.display())), &[a, b])?;
        self.modules[i].olean = Some([a, b, c]);
        Ok([a, b, c])
    }
}

/// A name object built from a dotted string (components without dots).
pub fn mk_name(s: &str) -> O {
    let mut n = bx(0);
    for c in s.split('.') {
        n = crate::name::mk_name_str(n, c);
    }
    n
}
