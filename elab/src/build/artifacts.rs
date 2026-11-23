//! The build's module artifacts (`crate::artifact`): where they are stored, and the artifact hash of every module the
//! build has in its environment, which the artifacts of its importers name in their manifests.
use super::layout::Layout;
use crate::artifact::{DirectImport, Hash, Header, Import, Origin};
use std::path::PathBuf;

/// What a module in the environment is, for the manifests of its importers.
#[derive(Clone, Copy)]
pub(super) enum Present {
    /// Built by the stack: the hash of its artifact.
    Built(Hash),
    /// Stood in for by stock's version: the BLAKE3 of stock's export of the module.
    StandIn(Hash),
}

pub(super) struct Artifacts {
    /// The store the build's artifacts are named by hash in.
    pub(super) dir: PathBuf,
    /// The identity of the dependencies' environment.
    base: Hash,
    names: Vec<String>,
    /// Each module's imports among the build's modules.
    imports: Vec<Vec<usize>>,
    direct: Vec<Vec<DirectImport>>,
    rank: Vec<usize>,
    present: Vec<Option<Present>>,
}

impl Artifacts {
    pub(super) fn new(dir: PathBuf, base: Hash, layout: &Layout) -> Self {
        let imports: Vec<Vec<usize>> = layout.imports.iter().map(|is| is.iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps).collect()).collect();
        let direct = layout.imports.iter().map(|is| is.iter().map(|(j, flags)| DirectImport {
            module: layout.names[*j].clone(),
            public: flags.contains('p'), all: flags.contains('a'), meta: flags.contains('m'),
        }).collect()).collect();
        let built: Vec<_> = (layout.deps..layout.names.len()).collect();
        let order = crate::artifact::canonical_order(&built, &|j| imports[j].clone(), &|j| layout.names[j].clone());
        let mut rank = vec![0; layout.names.len()];
        for (i, k) in order.into_iter().enumerate() { rank[k] = i; }
        Artifacts { dir, base, names: layout.names.clone(), imports, direct, rank, present: vec![None; layout.names.len()] }
    }

    pub(super) fn set(&mut self, k: usize, present: Present) {
        self.present[k] = Some(present);
    }

    /// The artifact hash of module `k`, which the build made.
    pub(super) fn built(&self, k: usize) -> crate::artifact::Hash {
        match self.present[k] {
            Some(Present::Built(hash)) => hash,
            _ => panic!("{} has no artifact", self.names[k]),
        }
    }

    /// The header of the artifact of module `k`, built from source: its import closure among the build's modules, in
    /// canonical order. Every module of the closure is in the environment.
    pub(super) fn header(&self, k: usize) -> Header {
        let mut closure = Vec::new();
        let mut seen = vec![false; self.names.len()];
        let mut todo = self.imports[k].clone();
        while let Some(j) = todo.pop() {
            if std::mem::replace(&mut seen[j], true) { continue; }
            closure.push(j);
            todo.extend(self.imports[j].iter().copied());
        }
        // Restricting a topological order with lexical tie-breaking to a dependency closure preserves its order.
        closure.sort_unstable_by_key(|&j| self.rank[j]);
        let manifest = closure.into_iter().map(|j| {
            let (hash, stand_in) = match self.present[j].unwrap_or_else(|| panic!("{} imports {}, which is not in the environment", self.names[k], self.names[j])) {
                Present::Built(h) => (h, false),
                Present::StandIn(h) => (h, true),
            };
            Import { module: self.names[j].clone(), hash, stand_in }
        }).collect();
        Header { module: self.names[k].clone(), origin: Origin::Built, base: self.base, direct: self.direct[k].clone(), manifest }
    }
}
