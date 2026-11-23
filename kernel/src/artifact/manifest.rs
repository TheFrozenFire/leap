use super::Installed;
use super::wire::{MAGIC, Reader, VERSION, Writer};
use crate::check::Result;
use std::sync::Arc;

pub type Digest = [u8; 32];

/// An exact import in the section's topologically ordered closure.
#[derive(Clone, Copy)]
pub struct Import {
    pub module: u32,
    pub hash: Digest,
}

/// How the accepted submissions were obtained.
#[derive(Clone, Copy, Eq, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub enum Provenance {
    Source,
    StandIn,
    StockBootstrap,
}

pub(super) fn write(
    writer: &mut Writer,
    name: &str,
    toolchain: &Digest,
    provenance: Provenance,
    imports: &[Arc<Installed>],
    direct_slots: &[u32],
) -> Result<()> {
    writer.bytes.extend_from_slice(MAGIC);
    writer.u32(VERSION);
    writer.bytes.extend_from_slice(toolchain);
    writer.byte(match provenance {
        Provenance::Source => 0,
        Provenance::StandIn => 1,
        Provenance::StockBootstrap => 2,
    });
    writer.blob(name.as_bytes())?;
    writer.count(imports.len())?;
    let mut i = 0;
    while i < imports.len() {
        write_import(writer, imports[i].as_ref())?;
        i += 1;
    }
    writer.count(direct_slots.len())?;
    i = 0;
    while i < direct_slots.len() {
        writer.u32(direct_slots[i]);
        i += 1;
    }
    Ok(())
}

fn write_import(writer: &mut Writer, import: &Installed) -> Result<()> {
    writer.blob(import.name.as_bytes())?;
    writer.bytes.extend_from_slice(&import.hash);
    Ok(())
}

pub(super) fn read(
    reader: &mut Reader<'_>,
    name: &str,
    toolchain: &Digest,
    imports: &[Arc<Installed>],
    direct_slots: &[u32],
) -> Result<Provenance> {
    if reader.bytes(MAGIC.len())? != MAGIC || reader.u32()? != VERSION {
        return Err("unrecognized kernel artifact version".into());
    }
    if reader.bytes(32)? != toolchain.as_slice() {
        return Err("kernel artifact toolchain mismatch".into());
    }
    let provenance = match reader.byte()? {
        0 => Provenance::Source,
        1 => Provenance::StandIn,
        2 => Provenance::StockBootstrap,
        _ => return Err("invalid kernel artifact provenance".into()),
    };
    if reader.text()? != name {
        return Err("kernel artifact module name mismatch".into());
    }
    if reader.count(36)? != imports.len() {
        return Err("kernel artifact manifest length mismatch".into());
    }
    let mut i = 0;
    while i < imports.len() {
        read_import(reader, imports[i].as_ref())?;
        i += 1;
    }
    if reader.count(4)? != direct_slots.len() {
        return Err("kernel artifact direct import count mismatch".into());
    }
    i = 0;
    while i < direct_slots.len() {
        if reader.u32()? != direct_slots[i] {
            return Err("kernel artifact direct import order mismatch".into());
        }
        i += 1;
    }
    Ok(provenance)
}

fn read_import(reader: &mut Reader<'_>, import: &Installed) -> Result<()> {
    let name = reader.text()?;
    let hash = reader.bytes(32)?;
    if name != import.name.as_ref() || hash != import.hash.as_slice() {
        return Err("kernel artifact import manifest mismatch".into());
    }
    Ok(())
}
