use super::wire::{MAGIC, Reader, VERSION, Writer};
use crate::check::Result;

pub type Digest = [u8; 32];

/// An exact import in the section's topologically ordered closure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Import<'a> {
    pub module: u32,
    pub name: &'a str,
    pub hash: Digest,
    /// The position of a direct import in the module's import list.
    pub direct: Option<u32>,
}

/// How the accepted submissions were obtained.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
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
    imports: &[Import<'_>],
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
    for import in imports {
        writer.blob(import.name.as_bytes())?;
        writer.bytes.extend_from_slice(&import.hash);
        match import.direct {
            None => writer.flag(false),
            Some(i) => {
                writer.flag(true);
                writer.u32(i);
            }
        }
    }
    Ok(())
}

pub(super) fn read(
    reader: &mut Reader<'_>,
    name: &str,
    toolchain: &Digest,
    imports: &[Import<'_>],
) -> Result<Provenance> {
    if reader.bytes(MAGIC.len())? != MAGIC || reader.u32()? != VERSION {
        return Err("unrecognized kernel artifact version".into());
    }
    if reader.bytes(32)? != toolchain {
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
    if reader.count(37)? != imports.len() {
        return Err("kernel artifact manifest length mismatch".into());
    }
    for import in imports {
        let name = reader.text()?;
        let hash = reader.bytes(32)?;
        let direct = if reader.flag()? {
            Some(reader.u32()?)
        } else {
            None
        };
        if name != import.name || hash != import.hash || direct != import.direct {
            return Err("kernel artifact import manifest mismatch".into());
        }
    }
    Ok(provenance)
}
