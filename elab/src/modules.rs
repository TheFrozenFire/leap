//! The modules of a snapshot's environment: the module each constant comes from, the modules each module imports and
//! how, and what each module's exported part shows, so that a declaration of module M can see what a build of M sees.
//!
//! A build of M imports `import all M` at Lean's exported level (`importModulesCore`): a module's data is loaded when
//! it is reached along imports that are each public or under `import all`, and its private part (the bodies of the
//! definitions it does not expose, its private declarations) when every import on the way is `import all`.
use crate::env::{Const, Env, Kind};
use crate::name::{Name, Names};
use rustc_hash::FxHashMap;
use serde_json::Value;
use std::path::Path;

/// The modules a declaration sees: those whose data it sees, and among them those whose private part it sees.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ModuleSet {
    data: Vec<u64>,
    private: Vec<u64>,
}

fn has(s: &[u64], m: u32) -> bool {
    s[m as usize / 64] >> (m % 64) & 1 != 0
}

fn set(s: &mut [u64], m: u32) {
    s[m as usize / 64] |= 1 << (m % 64);
}

impl ModuleSet {
    /// Whether the declaration sees module `m`'s data.
    #[inline]
    pub fn contains(&self, m: u32) -> bool {
        has(&self.data, m)
    }
    /// Whether the declaration sees module `m`'s private part.
    #[inline]
    pub fn private(&self, m: u32) -> bool {
        has(&self.private, m)
    }
}

/// An import: the imported module, whether it is public (re-exported) and whether it is `import all`.
#[derive(Clone, Copy)]
struct Import {
    module: u32,
    public: bool,
    all: bool,
}

/// How a constant of a `module` file appears in its module's exported part.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Form {
    AsIs,
    /// As an axiom: a definition whose body it does not expose, or a theorem.
    Axiom,
    /// Not at all: a private declaration.
    Absent,
}

pub struct Modules {
    names: Vec<Name>,
    by_name: FxHashMap<Name, u32>,
    imports: Vec<Vec<Import>>,
    /// Whether each module is a `module` file (others export everything).
    is_module: Vec<bool>,
    /// The module of each constant, in the environment's order.
    of_const: Vec<u32>,
    form: Vec<Form>,
    /// The axiom form of the constants exported as axioms.
    axioms: FxHashMap<u32, Const>,
}

impl Modules {
    /// The modules of the snapshot in `dir` (`modules.txt`, `imports.txt` and `visibility.jsonl` from the export,
    /// `modules.bin` from build-env), whose environment is `env`.
    pub fn load(dir: &Path, names: &mut Names, env: &Env) -> Modules {
        let read = |f: &str| std::fs::read_to_string(dir.join(f)).unwrap_or_else(|e| panic!("{f}: {e}"));
        let module_names: Vec<Name> = read("modules.txt").lines().map(|m| names.of(m)).collect();
        let by_name = module_names.iter().enumerate().map(|(i, &m)| (m, i as u32)).collect();
        let imports: Vec<Vec<Import>> = read("imports.txt")
            .lines()
            .map(|l| {
                l.split_whitespace()
                    .map(|t| {
                        let k = t.trim_end_matches(['p', 'a']);
                        let flags = &t[k.len()..];
                        Import { module: k.parse().expect("imports.txt"), public: flags.contains('p'), all: flags.contains('a') }
                    })
                    .collect()
            })
            .collect();
        let recs = crate::env::read_modules(dir);
        assert_eq!(recs.len(), imports.len(), "modules.bin and imports.txt of different exports");
        let mut of_const = Vec::new();
        for (m, r) in recs.iter().enumerate() {
            of_const.resize(r.bounds[7] as usize, m as u32);
        }
        let mut is_module = Vec::new();
        let mut form = vec![Form::AsIs; of_const.len()];
        let mut axioms = FxHashMap::default();
        for line in read("visibility.jsonl").lines() {
            let v: Value = serde_json::from_str(line).expect("visibility.jsonl");
            is_module.push(v["module"].as_bool().expect("visibility.jsonl"));
            for (key, f) in [("absent", Form::Absent), ("axioms", Form::Axiom)] {
                for n in v[key].as_array().into_iter().flatten() {
                    let n = crate::info::name(names, n);
                    let Some((i, c)) = env.get_indexed(n) else { continue };
                    form[i] = f;
                    if f == Form::Axiom {
                        axioms.insert(i as u32, Const { kind: Kind::Axiom, ..c.clone() });
                    }
                }
            }
        }
        assert_eq!(is_module.len(), imports.len(), "visibility.jsonl and imports.txt of different exports");
        Modules { names: module_names, by_name, imports, is_module, of_const, form, axioms }
    }
    pub fn index(&self, module: Name) -> Option<u32> {
        self.by_name.get(&module).copied()
    }
    /// The modules whose data `v` sees, each with whether `v` sees its private part (always for a module that is not
    /// a `module` file, whose exported part is all of it).
    pub fn view(&self, v: &ModuleSet) -> Vec<(Name, bool)> {
        (0..self.names.len() as u32)
            .filter(|&m| v.contains(m))
            .map(|m| (self.names[m as usize], v.private(m) || !self.is_module[m as usize]))
            .collect()
    }
    /// The module of the `i`-th constant.
    #[inline]
    pub fn of_const(&self, i: usize) -> u32 {
        self.of_const[i]
    }
    /// The `i`-th constant `c` as a declaration seeing `v` sees it: itself, its axiom form, or nothing.
    #[inline]
    pub fn as_seen<'a>(&'a self, v: &ModuleSet, i: usize, c: &'a Const) -> Option<&'a Const> {
        let m = self.of_const[i];
        if !v.contains(m) {
            return None;
        }
        if !self.is_module[m as usize] || v.private(m) {
            return Some(c);
        }
        match self.form[i] {
            Form::AsIs => Some(c),
            Form::Axiom => Some(&self.axioms[&(i as u32)]),
            Form::Absent => None,
        }
    }
    /// What a build of module `m` sees: `importModulesCore` at the exported level from `import all m`, with a module
    /// reached again visited again when it is reached with more.
    pub fn visible(&self, m: u32) -> ModuleSet {
        let n = self.imports.len().div_ceil(64);
        let mut s = ModuleSet { data: vec![0; n], private: vec![0; n] };
        let mut todo = vec![(m, true)];
        while let Some((x, all)) = todo.pop() {
            let new_data = !has(&s.data, x);
            let new_private = all && !has(&s.private, x);
            if !new_data && !new_private {
                continue;
            }
            set(&mut s.data, x);
            if all {
                set(&mut s.private, x);
            }
            for i in &self.imports[x as usize] {
                if i.public || all {
                    todo.push((i.module, all && i.all));
                }
            }
        }
        s
    }
}
