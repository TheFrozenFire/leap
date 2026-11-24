//! Registry accompanying the mapped stores of a stock bootstrap image.

use super::super::{Digest, Input, Installed, Provenance, Reader, Rows, Writer, index32};
use crate::check::Result;
use crate::flat::{DECL_INDEX, DECLS, Image, LEVELS, NAMES, NODES};
use std::sync::Arc;

const MAGIC: &[u8] = b"leap-stock-bootstrap";

pub(crate) fn encode_bootstrap_registry(
    input: &Input,
    sections: &[(u32, Digest)],
    toolchain: Digest,
) -> Result<Vec<u8>> {
    if !input.bootstrap_layout_matches(sections) {
        return Err(
            "kernel bootstrap image must contain exactly the requested modules in replay order"
                .into(),
        );
    }
    let mut writer = Writer::default();
    writer.bytes.extend_from_slice(MAGIC);
    writer.bytes.extend_from_slice(&toolchain);
    writer.count(sections.len())?;
    for &(module, hash) in sections {
        let installed = &input.views.artifacts[&module];
        if installed.provenance != Provenance::StockBootstrap {
            return Err("kernel bootstrap image requires StockBootstrap sections".into());
        }
        if installed.hash != hash || installed.toolchain != toolchain {
            return Err("kernel bootstrap image section identity mismatch".into());
        }
        writer.u32(module);
        writer.bytes.extend_from_slice(&hash);
        writer.byte(2);
    }
    for &(module, _) in sections {
        let installed = &input.views.artifacts[&module];
        writer.blob(installed.name.as_bytes())?;
        write_ids(&mut writer, &installed.direct)?;
        let rows = &installed.rows;
        write_ids(&mut writer, &rows.names)?;
        writer.count(rows.levels.len())?;
        for (&level, &has_param) in rows.levels.iter().zip(&rows.level_parameters) {
            writer.u32(level);
            writer.flag(has_param);
        }
        write_ids(&mut writer, &rows.terms)?;
        writer.count(rows.declarations.len())?;
        for (&name, (address, member)) in rows.declarations.iter().zip(&installed.addresses) {
            writer.u32(name);
            writer.u32(input.committed_display_name(name));
            writer.bytes.extend_from_slice(address);
            writer.u32(*member);
        }
    }
    Ok(writer.bytes)
}

fn write_ids(writer: &mut Writer, ids: &[u32]) -> Result<()> {
    writer.count(ids.len())?;
    for &id in ids {
        writer.u32(id);
    }
    Ok(())
}

fn read_ids(reader: &mut Reader<'_>, bound: usize) -> Result<Vec<u32>> {
    let count = reader.count(4)?;
    let mut ids = Vec::with_capacity(count);
    for _ in 0..count {
        ids.push(read_id(reader, bound)?);
    }
    Ok(ids)
}

fn read_id(reader: &mut Reader<'_>, bound: usize) -> Result<u32> {
    let id = reader.u32()?;
    if id as usize >= bound {
        return Err("kernel bootstrap image row out of bounds".into());
    }
    Ok(id)
}

pub(crate) fn decode_bootstrap_registry(
    input: &mut Input,
    image: &Image,
    sections: &[(u32, Digest)],
    toolchain: Digest,
) -> Result<()> {
    let mut reader = Reader::new(image.bootstrap());
    if reader.bytes(MAGIC.len())? != MAGIC || reader.bytes(32)? != toolchain {
        return Err("kernel bootstrap image format or toolchain mismatch".into());
    }
    if reader.count(37)? != sections.len() {
        return Err("kernel bootstrap image section count mismatch".into());
    }
    for &(module, hash) in sections {
        if reader.u32()? != module || reader.bytes(32)? != hash {
            return Err("kernel bootstrap image section identity mismatch".into());
        }
        if reader.byte()? != 2 {
            return Err("kernel bootstrap image requires StockBootstrap sections".into());
        }
    }
    for &(module, hash) in sections {
        let installed = read_module(input, image, &mut reader, module, hash, toolchain)?;
        input.views.artifacts.insert(module, Arc::new(installed));
    }
    if !input.bootstrap_layout_matches(sections) {
        return Err("kernel bootstrap image has incomplete declaration ownership".into());
    }
    reader.end()
}

fn read_module(
    input: &mut Input,
    image: &Image,
    reader: &mut Reader<'_>,
    module: u32,
    hash: Digest,
    toolchain: Digest,
) -> Result<Installed> {
    let name: Arc<str> = Arc::from(reader.text()?);
    let count = reader.count(4)?;
    let mut direct = Vec::with_capacity(count);
    for _ in 0..count {
        direct.push(reader.u32()?);
    }
    let ordinal = input.restore_bootstrap_module(module, &name, &direct)?;
    let name_bound = image.records(NAMES);
    let names = read_ids(reader, name_bound)?;
    let count = reader.count(5)?;
    let mut levels = Vec::with_capacity(count);
    let mut level_parameters = Vec::with_capacity(count);
    for _ in 0..count {
        levels.push(read_id(reader, image.records(LEVELS))?);
        level_parameters.push(reader.flag()?);
    }
    let terms = read_ids(reader, image.records(NODES))?;
    let count = reader.count(44)?;
    let mut declarations = Vec::with_capacity(count);
    let mut addresses = Vec::with_capacity(count);
    let declaration_index = image.u32s(DECL_INDEX);
    let declaration_records = image.u32s(DECLS).chunks_exact(8);
    for row in 0..count {
        let name = read_id(reader, name_bound)?;
        let display = read_id(reader, name_bound)?;
        let record = declaration_index[name as usize].wrapping_sub(1) as usize;
        if declaration_records
            .clone()
            .nth(record)
            .is_none_or(|words| words[0] != name)
        {
            return Err("kernel bootstrap image row has no declaration".into());
        }
        input.restore_bootstrap_declaration(ordinal, index32(row)?, name, display)?;
        declarations.push(name);
        let mut address = [0; 32];
        address.copy_from_slice(reader.bytes(32)?);
        addresses.push((address, reader.u32()?));
    }
    Ok(Installed {
        name,
        hash,
        toolchain,
        provenance: Provenance::StockBootstrap,
        direct,
        rows: Rows {
            names,
            levels,
            level_parameters,
            terms,
            declarations,
        },
        addresses,
    })
}
