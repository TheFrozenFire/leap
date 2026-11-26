//! A project's modules for a file build: its dependencies, the modules of its dependency set, and its own modules,
//! those of the stock export whose source file is in the project's checkout, and the build order (the dependency set's
//! order, then the project's modules in the export's order, which is an import order).
use std::path::{Path, PathBuf};

pub struct Layout {
    /// The modules in build order.
    pub names: Vec<String>,
    /// Each module's imports, as build-order indices with `imports.txt`'s flags (`p` public, `a` import all, `m` meta).
    pub imports: Vec<Vec<(usize, String)>>,
    /// Each project module's index in the stock export (the dependencies have none).
    pub stock: Vec<usize>,
    /// The number of dependencies, which come first; the project's own modules follow.
    pub deps: usize,
    /// The project's modules that cannot be built, each with why: it imports a module that is neither a project module
    /// before it nor in the dependency set, or one of these. They are not in the layout; a build that selects one fails.
    pub unbuildable: rustc_hash::FxHashMap<String, String>,
    /// Whether each module, by build-order index, is one of a probe's modules without source ([`Layout::probe`]).
    pub sourceless: Vec<bool>,
}

impl Layout {
    /// The layout of a build of the project checked out at `project` over the dependency set `deps`: the set's modules
    /// in its order, then the project's own modules (those of the stock export `export` whose source is in the
    /// checkout and that the set does not have) in the export's order, which is an import order. A project module imports
    /// project modules and the set's modules; one that imports anything else is unbuildable.
    pub fn new(deps: &super::deps::DependencySet, export: &Path, project: &Path) -> Layout {
        Layout::place(deps, export, project, false)
    }

    /// The layout of a probe of one module (a tactic dump), whose checkout holds that module's source alone, over the
    /// dependency set `deps` without that module: the export's other modules outside the set (the stock command prefix
    /// the probe imports, the project's modules it imports) are project modules without source, which stock's stand in
    /// for.
    pub fn probe(deps: &super::deps::DependencySet, export: &Path, project: &Path) -> Layout {
        Layout::place(deps, export, project, true)
    }

    fn place(deps: &super::deps::DependencySet, export: &Path, project: &Path, probe: bool) -> Layout {
        let read = |f: &str| std::fs::read_to_string(export.join(f)).unwrap_or_else(|e| panic!("{f}: {e}"));
        let stock_names: Vec<String> = read("modules.txt").lines().map(String::from).collect();
        let stock_imports: Vec<Vec<(usize, String)>> = (read("imports.txt").lines())
            .map(|l| {
                (l.split_whitespace())
                    .map(|t| {
                        let k = t.trim_end_matches(['p', 'a', 'm']);
                        (k.parse().expect("imports.txt"), t[k.len()..].to_string())
                    })
                    .collect()
            })
            .collect();
        let mut names: Vec<String> = deps.names().map(String::from).collect();
        let mut imports = deps.imports();
        let mut stock = vec![usize::MAX; names.len()];
        let mut index: rustc_hash::FxHashMap<String, usize> = names.iter().enumerate().map(|(k, n)| (n.clone(), k)).collect();
        let mut unbuildable = rustc_hash::FxHashMap::default();
        let mut sourceless = vec![false; names.len()];
        for (i, name) in stock_names.iter().enumerate() {
            let has_source = source(project, name).is_file();
            if !(has_source || probe) || index.contains_key(name) { continue; }
            let k = names.len();
            let own: Result<Vec<_>, String> = stock_imports[i].iter().map(|(j, f)| {
                let imported = &stock_names[*j];
                match (index.get(imported), unbuildable.get(imported)) {
                    (Some(&j), _) => Ok((j, f.clone())),
                    (None, Some(why)) => Err(format!("{name} imports {imported}, which cannot be built: {why}")),
                    (None, None) => Err(format!("{name} imports {imported}, which is neither a project module before it nor in its dependency set")),
                }
            }).collect();
            let own = match own {
                Ok(own) => own,
                Err(why) => { unbuildable.insert(name.clone(), why); continue; }
            };
            index.insert(name.clone(), k);
            names.push(name.clone());
            imports.push(own);
            stock.push(i);
            sourceless.push(!has_source);
        }
        Layout { deps: deps.modules.len(), names, imports, stock, unbuildable, sourceless }
    }

    /// Stock's visibility rows of the project's modules (the stock export's `visibility.jsonl`), by stock index, to
    /// compare built modules and install stand-ins.
    pub fn project_visibility(&self, export: &Path) -> rustc_hash::FxHashMap<usize, String> {
        let visibility = std::fs::read_to_string(export.join("visibility.jsonl")).expect("visibility.jsonl");
        let rows: Vec<_> = visibility.lines().collect();
        self.stock[self.deps..].iter().map(|&stock| (stock, rows[stock].to_owned())).collect()
    }

    /// Which modules, by build-order index, a build of the project modules `only` takes: those and the project
    /// modules they import, directly or not; all project modules when `only` is empty. Selecting an unbuildable module
    /// fails the build.
    pub fn closure(&self, only: &[String]) -> Vec<bool> {
        if only.is_empty() && let Some(why) = self.unbuildable.values().min() {
            panic!("{why}");
        }
        let mut take: Vec<bool> = (0..self.names.len()).map(|k| k >= self.deps && only.is_empty()).collect();
        let mut todo: Vec<usize> = (only.iter())
            .map(|m| (self.deps..self.names.len()).find(|&k| self.names[k] == *m).unwrap_or_else(|| match self.unbuildable.get(m) {
                Some(why) => panic!("{why}"),
                None => panic!("{m} is not a module of the project"),
            }))
            .collect();
        while let Some(k) = todo.pop() {
            if !take[k] {
                take[k] = true;
                todo.extend(self.imports[k].iter().map(|&(j, _)| j).filter(|&j| j >= self.deps));
            }
        }
        take
    }

    /// The dependency modules the selected build imports directly, in build order.
    pub fn roots(&self, order: &[usize]) -> Vec<&str> {
        let mut is_root = vec![false; self.deps];
        for &k in order {
            for &(j, _) in &self.imports[k] {
                if j < self.deps {
                    is_root[j] = true;
                }
            }
        }
        (0..self.deps).filter(|&j| is_root[j]).map(|j| self.names[j].as_str()).collect()
    }
}

/// The source file of module `m` in the checkout at `project`.
pub fn source(project: &Path, m: &str) -> PathBuf {
    project.join(m.replace('.', "/") + ".lean")
}
