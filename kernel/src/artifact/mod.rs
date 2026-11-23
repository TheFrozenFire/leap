//! Kernel-owned committed module sections. A section is replayed over its
//! exact accepted import closure using the normal kernel stores.

mod arena;
mod decls;
mod manifest;
mod wire;

use self::arena::{Encoder, Rows};
pub use self::manifest::{Digest, Import, Provenance};
use self::wire::{Reader, Row, Writer, index32};
use super::{Checkpoint, Input, ModuleIdentity};
use crate::check::Result;
use crate::term::Name;
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// The native build's stable identity and resolved import plan for a module.
pub struct Module<'a> {
    pub index: u32,
    pub name: &'a str,
    pub toolchain: Digest,
    pub imports: &'a [Import<'a>],
}

/// The bytes and content hash of a committed kernel section.
pub struct Section {
    pub bytes: Vec<u8>,
    pub hash: Digest,
}

/// An entered native module and the enclosing checkpoint for its publication.
pub struct ModuleCheckpoint {
    module: Checkpoint,
    publication: Checkpoint,
}

pub(super) struct Installed {
    name: Arc<str>,
    hash: Digest,
    toolchain: Digest,
    direct: Vec<u32>,
    rows: Rows,
    addresses: Vec<(Digest, u32)>,
}

struct ResolvedImports {
    modules: Vec<Arc<Installed>>,
    direct: Vec<u32>,
    by_name: FxHashMap<Arc<str>, u32>,
}

impl ResolvedImports {
    fn new(input: &Input, module: &Module<'_>) -> Result<Self> {
        let mut modules = Vec::new();
        let mut slots = FxHashMap::default();
        let mut by_name = FxHashMap::default();
        let mut direct_count = 0;
        for entry in module.imports {
            direct_count += usize::from(entry.direct.is_some());
        }
        let mut direct_positions = vec![None; direct_count];
        let mut required = vec![false; module.imports.len()];
        for (slot, entry) in module.imports.iter().enumerate() {
            if slots.insert(entry.module, slot).is_some() || entry.module == module.index {
                return Err("kernel artifact manifest repeats a module".into());
            }
            let artifact = input
                .artifacts
                .get(&entry.module)
                .ok_or("kernel artifact import is not installed")?;
            if artifact.name.as_ref() != entry.name
                || artifact.hash != entry.hash
                || artifact.toolchain != module.toolchain
            {
                return Err("kernel artifact import identity mismatch".into());
            }
            by_name.insert(artifact.name.clone(), index32(slot)?);
            modules.push(artifact.clone());
            if let Some(position) = entry.direct {
                let cell = direct_positions
                    .get_mut(position as usize)
                    .ok_or("kernel artifact direct import position out of range")?;
                if cell.replace(entry.module).is_some() {
                    return Err("kernel artifact repeats a direct import position".into());
                }
                required[slot] = true;
            }
        }
        for slot in (0..modules.len()).rev() {
            if !required[slot] {
                return Err("kernel artifact manifest contains an unrelated import".into());
            }
            for dependency in &modules[slot].direct {
                let imported = *slots
                    .get(dependency)
                    .ok_or("kernel artifact manifest omits a transitive import")?;
                if imported >= slot {
                    return Err("kernel artifact manifest is not topological".into());
                }
                required[imported] = true;
            }
        }
        let mut direct = Vec::with_capacity(direct_count);
        for position in direct_positions {
            direct.push(position.ok_or("kernel artifact direct import position is missing")?);
        }
        Ok(Self {
            modules,
            direct,
            by_name,
        })
    }

    fn declaration(&self, input: &Input, name: Name) -> Option<(Row, Address)> {
        let identity = input.declaration_identity(name)?;
        let ModuleIdentity::Native(module) = identity.module else {
            return None;
        };
        let &slot = self.by_name.get(module)?;
        let artifact = &self.modules[slot as usize];
        let index = identity.row;
        if artifact.rows.declarations.get(index as usize) != Some(&name) {
            return None;
        }
        Some((
            Row { slot, index },
            *artifact.addresses.get(index as usize)?,
        ))
    }
}

impl Input {
    /// Enter a native module over the committed artifacts in its resolved import closure.
    pub fn begin_module_artifact(&mut self, module: &Module<'_>) -> Result<ModuleCheckpoint> {
        let imports = ResolvedImports::new(self, module)?;
        self.open_module_artifact(module, &imports)
    }

    fn open_module_artifact(
        &mut self,
        module: &Module<'_>,
        imports: &ResolvedImports,
    ) -> Result<ModuleCheckpoint> {
        self.ensure_quiescent()
            .map_err(|_| "kernel artifact entry requires a quiescent input")?;
        if self.native_module_name(module.index) != Some(module.name) {
            return Err("kernel artifact entry requires its registered module name".into());
        }
        if self.has_unowned_declarations() {
            return Err("kernel artifact input contains unowned declarations; import a bootstrap section first".into());
        }
        let publication = self.checkpoint()?;
        let module_checkpoint = match self.checkpoint() {
            Ok(checkpoint) => checkpoint,
            Err(error) => {
                self.rollback(publication)?;
                return Err(error);
            }
        };
        let checkpoint = ModuleCheckpoint {
            module: module_checkpoint,
            publication,
        };
        if let Err(error) = self.enter_module(module.index, module.name, &imports.direct) {
            self.rollback_module_artifact(checkpoint)?;
            return Err(error);
        }
        Ok(checkpoint)
    }

    /// Discard an open native module and its enclosing transaction.
    pub fn rollback_module_artifact(&mut self, checkpoint: ModuleCheckpoint) -> Result<()> {
        self.rollback(checkpoint.module)?;
        self.rollback(checkpoint.publication)
    }

    fn commit_artifact_checkpoint(&mut self, checkpoint: Checkpoint) -> Result<()> {
        if let Err(error) = self.commit_checkpoint(&checkpoint) {
            self.rollback(checkpoint)?;
            return Err(error);
        }
        Ok(())
    }

    /// Commit an entered native module and write its kernel-owned section.
    pub fn commit_module_artifact(
        &mut self,
        checkpoint: ModuleCheckpoint,
        module: &Module<'_>,
        provenance: Provenance,
    ) -> Result<Section> {
        self.owns_checkpoint(&checkpoint.module)?;
        let manifest = ResolvedImports::new(self, module).and_then(|imports| {
            if !self.current_module_is(module.index)
                || self.native_module_name(module.index) != Some(module.name)
            {
                return Err("kernel artifact module differs from the entered module".into());
            }
            if imports.direct != self.views.direct_imports {
                return Err(
                    "kernel artifact direct imports differ from the accepted module".into(),
                );
            }
            Ok(imports)
        });
        let imports = match manifest {
            Ok(imports) => imports,
            Err(error) => {
                self.rollback_module_artifact(checkpoint)?;
                return Err(error);
            }
        };
        let blocks = std::mem::take(&mut self.views.installed_blocks);
        if let Err(error) = self.commit_artifact_checkpoint(checkpoint.module) {
            self.rollback(checkpoint.publication)?;
            return Err(error);
        }
        let (section, rows, addresses) = match encode(self, module, provenance, &imports, &blocks) {
            Ok(encoded) => encoded,
            Err(error) => {
                self.rollback(checkpoint.publication)?;
                return Err(error);
            }
        };
        self.commit_artifact_checkpoint(checkpoint.publication)?;
        self.artifacts.insert(
            module.index,
            Arc::new(Installed {
                name: Arc::from(module.name),
                hash: section.hash,
                toolchain: module.toolchain,
                direct: imports.direct,
                rows,
                addresses,
            }),
        );
        Ok(section)
    }

    /// Validate and replay one section from the build's kernel artifact store.
    pub fn import_module_artifact(
        &mut self,
        module: &Module<'_>,
        bytes: &[u8],
        expected_hash: Digest,
    ) -> Result<Provenance> {
        if section_hash(bytes) != expected_hash {
            return Err("kernel artifact section hash mismatch".into());
        }
        let imports = ResolvedImports::new(self, module)?;
        let mut reader = Reader::new(bytes);
        let provenance =
            manifest::read(&mut reader, module.name, &module.toolchain, module.imports)?;
        let checkpoint = self.open_module_artifact(module, &imports)?;
        let result = replay(self, reader, &imports);
        let (rows, addresses) = match result {
            Ok(result) => result,
            Err(error) => {
                self.rollback_module_artifact(checkpoint)?;
                return Err(error);
            }
        };
        if let Err(error) = self.commit_artifact_checkpoint(checkpoint.module) {
            self.rollback(checkpoint.publication)?;
            return Err(error);
        }
        self.commit_artifact_checkpoint(checkpoint.publication)?;
        self.artifacts.insert(
            module.index,
            Arc::new(Installed {
                name: Arc::from(module.name),
                hash: expected_hash,
                toolchain: module.toolchain,
                direct: imports.direct,
                rows,
                addresses,
            }),
        );
        Ok(provenance)
    }
}

fn section_hash(bytes: &[u8]) -> Digest {
    *blake3::hash(bytes).as_bytes()
}

type Address = (Digest, u32);

fn encode(
    input: &Input,
    module: &Module<'_>,
    provenance: Provenance,
    imports: &ResolvedImports,
    blocks: &[Vec<Name>],
) -> Result<(Section, Rows, Vec<Address>)> {
    let mut references = FxHashMap::default();
    let mut known_addresses = FxHashMap::default();
    let mut names = Vec::new();
    for block in blocks {
        for &name in block {
            references.insert(name, Row::local(names.len())?);
            names.push(name);
        }
    }
    let mut encoder = Encoder::new(input, references, imports);
    let mut directory = Writer::default();
    let mut payload = Writer::default();
    let mut addresses = Vec::new();
    directory.count(blocks.len())?;
    for block in blocks {
        let address = block_address(input, &module.toolchain, block, imports, &known_addresses)?;
        decls::write_block(
            input,
            block,
            &address,
            &mut encoder,
            &mut directory,
            &mut payload,
        )?;
        for (row, &name) in block.iter().enumerate() {
            let member = (address, index32(row)?);
            known_addresses.insert(name, member);
            addresses.push(member);
        }
    }
    let mut writer = Writer::default();
    manifest::write(
        &mut writer,
        module.name,
        &module.toolchain,
        provenance,
        module.imports,
    )?;
    encoder.write_tables(&mut writer)?;
    writer.bytes.extend_from_slice(&directory.bytes);
    encoder.write_terms(&mut writer)?;
    writer.bytes.extend_from_slice(&payload.bytes);
    encoder.rows.declarations = names;
    let hash = section_hash(&writer.bytes);
    Ok((
        Section {
            bytes: writer.bytes,
            hash,
        },
        encoder.rows,
        addresses,
    ))
}

fn block_address(
    input: &Input,
    toolchain: &Digest,
    block: &[Name],
    imports: &ResolvedImports,
    known: &FxHashMap<Name, Address>,
) -> Result<Digest> {
    let mut members = FxHashMap::default();
    for (row, &member) in block.iter().enumerate() {
        members.insert(member, Row::local(row)?);
    }
    let mut encoder = Encoder::for_address(input, members, imports, known);
    let mut declarations = Writer::default();
    declarations.count(block.len())?;
    for &name in block {
        declarations.row(encoder.name(input.committed_display_name(name))?);
        decls::write_decl(&mut encoder, &mut declarations, input.env.get(name)?)?;
    }
    let mut content = Writer::default();
    content
        .bytes
        .extend_from_slice(b"leap kernel declaration block v1");
    content.bytes.extend_from_slice(toolchain);
    content.count(encoder.referenced_addresses.len())?;
    for (digest, member) in &encoder.referenced_addresses {
        content.bytes.extend_from_slice(digest);
        content.u32(*member);
    }
    encoder.write_tables(&mut content)?;
    encoder.write_terms(&mut content)?;
    content.bytes.extend_from_slice(&declarations.bytes);
    Ok(section_hash(&content.bytes))
}

fn replay(
    input: &mut Input,
    mut reader: Reader<'_>,
    imports: &ResolvedImports,
) -> Result<(Rows, Vec<Address>)> {
    let mut imported = Vec::with_capacity(imports.modules.len());
    for module in &imports.modules {
        imported.push(&module.rows);
    }
    let mut rows = Rows::default();
    arena::read_tables(input, &mut reader, &imported, &mut rows)?;
    let directory = decls::read_directory(input, &mut reader, &imported, &mut rows)?;
    let needs = arena::read_terms(
        input,
        &mut reader,
        &imported,
        &mut rows,
        &directory.blocks,
        &directory.arities,
    )?;
    decls::read_blocks(input, &mut reader, &imported, &rows, &directory, &needs)?;
    reader.end()?;
    Ok((rows, directory.addresses))
}

#[cfg(test)]
mod tests;
