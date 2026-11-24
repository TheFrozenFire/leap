//! Bind the native artifact codec to the content hash of the file format.

use super::{Digest, Input, Module, ModuleCheckpoint, Provenance, Section, SectionHasher};
use crate::check::Result;
use crate::parse::{Index, IndexMap};
use std::io::Read;

mod bootstrap;
pub(crate) use self::bootstrap::{decode_bootstrap_registry, encode_bootstrap_registry};

struct Blake3;

impl SectionHasher for Blake3 {
    fn hash(&self, bytes: &[u8]) -> Digest {
        section_hash(bytes)
    }
}

pub(super) fn section_hash(bytes: &[u8]) -> Digest {
    *blake3::hash(bytes).as_bytes()
}

impl Input {
    /// Commit a trusted stock export fragment with its own NDJSON indices.
    /// The anonymous name and zero universe are predefined in each fragment.
    pub fn bootstrap_module_artifact(
        &mut self,
        module: &Module<'_>,
        fragment: impl Read + Send,
    ) -> Result<Section> {
        let names = std::mem::replace(&mut self.names, IndexMap::from_iter([(Index::Small(0), 0)]));
        let levels = std::mem::replace(&mut self.levels, IndexMap::from_iter([(Index::Small(0), 0)]));
        let exprs = std::mem::take(&mut self.exprs);
        let result = self.bootstrap_fragment(module, fragment);
        self.names = names;
        self.levels = levels;
        self.exprs = exprs;
        result
    }

    fn bootstrap_fragment(&mut self, module: &Module<'_>, fragment: impl Read + Send) -> Result<Section> {
        let checkpoint = self.begin_module_artifact(module)?;
        if let Err(error) = self.read_trusted(fragment, None) {
            self.rollback_module_artifact(checkpoint)?;
            return Err(error);
        }
        self.commit_module_artifact(checkpoint, module, Provenance::StockBootstrap)
    }

    /// Commit an entered native module and write its kernel-owned section.
    pub fn commit_module_artifact(
        &mut self,
        checkpoint: ModuleCheckpoint,
        module: &Module<'_>,
        provenance: Provenance,
    ) -> Result<Section> {
        self.commit_hashed_artifact(checkpoint, module, provenance, &Blake3)
    }

    /// Validate and replay one section from the build's kernel artifact store.
    pub fn import_module_artifact(
        &mut self,
        module: &Module<'_>,
        bytes: &[u8],
        expected_hash: Digest,
    ) -> Result<Provenance> {
        self.import_hashed_artifact(module, bytes, expected_hash, &Blake3)
    }
}
