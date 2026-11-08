//! The modules of a snapshot's environment: the module each constant comes from and the modules each module imports,
//! so that a declaration of module M can see what a build of M sees, M's import closure and M itself.
use crate::name::{Name, Names};
use rustc_hash::FxHashMap;
use std::path::Path;

/// A set of modules, by index.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ModuleSet(Vec<u64>);

impl ModuleSet {
    fn new(n: usize) -> ModuleSet {
        ModuleSet(vec![0; n.div_ceil(64)])
    }
    #[inline]
    pub fn contains(&self, m: u32) -> bool {
        self.0[m as usize / 64] >> (m % 64) & 1 != 0
    }
    fn insert(&mut self, m: u32) -> bool {
        let w = &mut self.0[m as usize / 64];
        let new = *w >> (m % 64) & 1 == 0;
        *w |= 1 << (m % 64);
        new
    }
}

pub struct Modules {
    by_name: FxHashMap<Name, u32>,
    /// The direct imports of each module.
    imports: Vec<Vec<u32>>,
    /// The module of each constant, in the environment's order.
    of_const: Vec<u32>,
}

impl Modules {
    /// The modules of the snapshot in `dir` (`modules.txt` and `imports.txt` from the export, `modules.bin` from
    /// build-env).
    pub fn load(dir: &Path, names: &mut Names) -> Modules {
        let read = |f: &str| std::fs::read_to_string(dir.join(f)).unwrap_or_else(|e| panic!("{f}: {e}"));
        let by_name = read("modules.txt").lines().enumerate().map(|(i, m)| (names.of(m), i as u32)).collect();
        let imports: Vec<Vec<u32>> = read("imports.txt").lines().map(|l| l.split_whitespace().map(|i| i.parse().expect("imports.txt")).collect()).collect();
        let recs = crate::env::read_modules(dir);
        assert_eq!(recs.len(), imports.len(), "modules.bin and imports.txt of different exports");
        let mut of_const = Vec::new();
        for (m, r) in recs.iter().enumerate() {
            of_const.resize(r.bounds[7] as usize, m as u32);
        }
        Modules { by_name, imports, of_const }
    }
    pub fn index(&self, module: Name) -> Option<u32> {
        self.by_name.get(&module).copied()
    }
    /// The module of the `i`-th constant.
    #[inline]
    pub fn of_const(&self, i: usize) -> u32 {
        self.of_const[i]
    }
    /// The modules a declaration of module `m` sees: `m` and its import closure.
    pub fn visible(&self, m: u32) -> ModuleSet {
        let mut s = ModuleSet::new(self.imports.len());
        let mut todo = vec![m];
        while let Some(x) = todo.pop() {
            if s.insert(x) {
                todo.extend(&self.imports[x as usize]);
            }
        }
        s
    }
}
