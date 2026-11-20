//! A project's modules for a file build: which modules of its environment are the project's own (those whose
//! source file is in the project's checkout) and which are dependencies, the build order (the dependencies in the
//! export's order, then the project's modules in theirs: the export's order is an import order, and no dependency
//! imports a project module), and the environment of the dependencies alone, built from their stock export.
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};

pub struct Layout {
    /// The modules in build order.
    pub names: Vec<String>,
    /// Each module's imports, as build-order indices with `imports.txt`'s flags (`p` public, `a` import all, `m` meta).
    pub imports: Vec<Vec<(usize, String)>>,
    /// Each module's index in the stock export.
    pub stock: Vec<usize>,
    /// The number of dependencies, which come first; the project's own modules follow.
    pub deps: usize,
}

impl Layout {
    /// The layout of the environment exported per module to `export` (`modules.txt`, `imports.txt`) for the project
    /// checked out at `project`.
    pub fn new(export: &Path, project: &Path) -> Layout {
        let read = |f: &str| std::fs::read_to_string(export.join(f)).unwrap_or_else(|e| panic!("{f}: {e}"));
        let names: Vec<String> = read("modules.txt").lines().map(String::from).collect();
        let imports: Vec<Vec<(usize, String)>> = (read("imports.txt").lines())
            .map(|l| {
                (l.split_whitespace())
                    .map(|t| {
                        let k = t.trim_end_matches(['p', 'a', 'm']);
                        (k.parse().expect("imports.txt"), t[k.len()..].to_string())
                    })
                    .collect()
            })
            .collect();
        let own: Vec<bool> = names.iter().map(|m| source(project, m).is_file()).collect();
        let order: Vec<usize> = (0..names.len()).filter(|&i| !own[i]).chain((0..names.len()).filter(|&i| own[i])).collect();
        let mut new_index = vec![0; names.len()];
        for (k, &i) in order.iter().enumerate() {
            new_index[i] = k;
        }
        for (k, &i) in order.iter().enumerate() {
            for &(j, _) in &imports[i] {
                assert!(new_index[j] < k, "{} imports {}, which comes later", names[i], names[j]);
            }
        }
        Layout {
            names: order.iter().map(|&i| names[i].clone()).collect(),
            imports: (order.iter())
                .map(|&i| imports[i].iter().map(|(j, f)| (new_index[*j], f.clone())).collect())
                .collect(),
            stock: order.clone(),
            deps: order.iter().filter(|&&i| !own[i]).count(),
        }
    }

    /// A diagnostic elaboration of one module on the same stock import closure as Lean's frontend.
    pub fn stock_imports(&mut self, module: &str) {
        let target = self.names.iter().position(|n| n == module).expect("probe module");
        let mut keep = vec![false; self.names.len()];
        let mut todo = vec![target];
        while let Some(k) = todo.pop() {
            if keep[k] { continue; }
            keep[k] = true;
            todo.extend(self.imports[k].iter().map(|(j, _)| *j));
        }
        // The frontend's builtin parser initializers need their core declarations even when the file
        // imports only a subset. Module visibility still follows the target's actual imports.
        for (k, name) in self.names.iter().enumerate() {
            if matches!(name.split('.').next(), Some("Init" | "Std" | "Lean" | "Lake")) { keep[k] = true; }
        }
        let order: Vec<_> = (0..self.names.len()).filter(|&k| keep[k] && k != target).chain([target]).collect();
        let mut index = vec![0; self.names.len()];
        for (i, &k) in order.iter().enumerate() { index[k] = i; }
        self.names = order.iter().map(|&k| self.names[k].clone()).collect();
        self.imports = order.iter().map(|&k| self.imports[k].iter().map(|(j, f)| (index[*j], f.clone())).collect()).collect();
        self.stock = order.iter().map(|&k| self.stock[k]).collect();
        self.deps = order.len() - 1;
    }

    /// `imports.txt` for the first `n` modules in build order.
    fn imports_txt(&self, n: usize) -> String {
        (self.imports[..n].iter())
            .map(|is| is.iter().map(|(j, f)| format!("{j}{f}")).collect::<Vec<_>>().join(" ") + "\n")
            .collect()
    }

    /// The dependencies' stock export and elaboration data under `dir` (`export/`, `meta/`), renumbered in build
    /// order: links to the stock files, with `modules.txt`, `imports.txt` and `visibility.jsonl` for them alone.
    /// Return the project visibility rows used to compare built modules and install stand-ins.
    pub fn deps_dirs(&self, export: &Path, meta: &Path, dir: &Path) -> (PathBuf, PathBuf, rustc_hash::FxHashMap<usize, String>) {
        let (e, m) = (dir.join("export"), dir.join("meta"));
        for d in [&e, &m] {
            let _ = std::fs::remove_dir_all(d);
            std::fs::create_dir_all(d).expect("create");
        }
        let modules: String = self.names[..self.deps].iter().map(|n| format!("{n}\n")).collect();
        for k in 0..self.deps {
            let s = self.stock[k];
            std::os::unix::fs::symlink(export.join(format!("{s}.bin")), e.join(format!("{k}.bin"))).expect("link");
            std::os::unix::fs::symlink(meta.join(format!("{s}.jsonl")), m.join(format!("{k}.jsonl"))).expect("link");
        }
        std::os::unix::fs::symlink(meta.join("head.jsonl"), m.join("head.jsonl")).expect("link");
        for d in [&e, &m] {
            std::fs::write(d.join("modules.txt"), &modules).expect("write");
        }
        if let Some(format) = crate::env::export_format(export).expect("export format") {
            std::fs::write(e.join("export-format"), format).expect("write export format");
        }
        std::fs::write(e.join("imports.txt"), self.imports_txt(self.deps)).expect("write");
        let visibility = std::fs::read_to_string(export.join("visibility.jsonl")).expect("visibility.jsonl");
        let rows: Vec<_> = visibility.lines().collect();
        let file = std::fs::File::create(e.join("visibility.jsonl")).expect("create dependency visibility");
        let mut output = BufWriter::new(file);
        for &stock in &self.stock[..self.deps] {
            output.write_all(rows[stock].as_bytes()).expect("write dependency visibility");
            output.write_all(b"\n").expect("write dependency visibility");
        }
        output.flush().expect("write dependency visibility");
        let project = self.stock[self.deps..].iter().map(|&stock| (stock, rows[stock].to_owned())).collect();
        (e, m, project)
    }

    /// Which modules, by build-order index, a build of the project modules `only` takes: those and the project
    /// modules they import, directly or not; all project modules when `only` is empty.
    pub fn closure(&self, only: &[String]) -> Vec<bool> {
        let mut take: Vec<bool> = (0..self.names.len()).map(|k| k >= self.deps && only.is_empty()).collect();
        let mut todo: Vec<usize> = (only.iter())
            .map(|m| (self.deps..self.names.len()).find(|&k| self.names[k] == *m).unwrap_or_else(|| panic!("{m} is not a module of the project")))
            .collect();
        while let Some(k) = todo.pop() {
            if !take[k] {
                take[k] = true;
                todo.extend(self.imports[k].iter().map(|&(j, _)| j).filter(|&j| j >= self.deps));
            }
        }
        take
    }

    /// The dependency modules the project's modules import directly, in build order.
    pub fn roots(&self) -> Vec<&str> {
        let mut is_root = vec![false; self.deps];
        for k in self.deps..self.names.len() {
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
