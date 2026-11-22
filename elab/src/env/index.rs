//! A mapped dependency index with hash fingerprints in the unused bits of each term ID.
use super::{Info, replace_with};
use crate::expr;
use memmap2::Mmap;
use std::fs::File;
use std::io::{Read, Write};
use std::path::Path;

const HEADER: usize = 192;

fn mapped(file: &File) -> std::io::Result<Mmap> {
    // SAFETY: snapshot and derived-index files are immutable and replaced by rename.
    unsafe { Mmap::map(file) }
}

/// Read the exact index of this snapshot prefix. Its source-file identities and binary build identity
/// invalidate the disk cache without reading the source tables on a warm load.
pub(super) fn load(dir: &Path, nodes: usize) -> (&'static [Info], &'static [u32], &'static [u16]) {
    let cache = crate::elab::lean_meta::cache_dir().join("term-index");
    load_cached(dir, nodes, &cache)
}

fn load_cached(dir: &Path, nodes: usize, cache: &Path) -> (&'static [Info], &'static [u32], &'static [u16]) {
    if nodes == 0 {
        return (&[], &[], &[]);
    }
    let info_file = File::open(dir.join("info.bin")).expect("info.bin");
    let table_file = File::open(dir.join("table.bin")).expect("table.bin");
    let info_id = lean_rt::region::file_identity(&info_file.metadata().expect("info.bin identity"));
    let table_meta = table_file.metadata().expect("table.bin identity");
    let table_id = lean_rt::region::file_identity(&table_meta);
    let mut header = [0; HEADER];
    header[..8].copy_from_slice(b"LEXIDX02");
    header[8..16].copy_from_slice(&(nodes as u64).to_le_bytes());
    header[16..72].copy_from_slice(&info_id);
    header[72..128].copy_from_slice(&table_id);
    header[128..].copy_from_slice(env!("LEAP_BUILD_ID").as_bytes());
    let path = cache.join(format!("{}.bin", blake3::hash(&header)));
    let index = cached(&path, &header, table_meta.len() + nodes as u64 * 2).expect("read dependency term index").unwrap_or_else(|| {
        std::fs::create_dir_all(cache).expect("create dependency term index cache");
        let raw = mapped(&table_file).expect("map dependency term table");
        let raw: &[u32] = bytemuck::cast_slice(&raw);
        let infos = mapped(&info_file).expect("map dependency term info");
        let full_info: &[Info] = bytemuck::cast_slice(&infos);
        let info = &full_info[..nodes];
        let mut prefix;
        let raw = if nodes == full_info.len() { raw } else {
            prefix = raw.to_vec();
            for id in (nodes..full_info.len()).rev() {
                expr::table_remove_last(&mut prefix, id as u32, full_info[id].hash);
            }
            &prefix
        };
        let encoded = expr::encode_index(raw, info);
        assert_eq!(info_id, lean_rt::region::file_identity(&info_file.metadata().expect("info.bin identity")), "dependency term info changed while indexing");
        assert_eq!(table_id, lean_rt::region::file_identity(&table_file.metadata().expect("table.bin identity")), "dependency term table changed while indexing");
        replace_with(&path, |out| {
            out.write_all(&header)?;
            out.write_all(bytemuck::cast_slice(&encoded))?;
            // Ordinary traversals need only the flags and binder range, not the hash. A sentinel
            // refers to the full word in info.bin for expressions with a large binder range.
            let mut properties = Vec::with_capacity(8192);
            for chunk in info.chunks(8192) {
                properties.clear();
                properties.extend(chunk.iter().map(|i| u16::try_from(i.data).unwrap_or(u16::MAX)));
                out.write_all(bytemuck::cast_slice(&properties))?;
            }
            // Map the file we wrote before publication. Concurrent builders can publish this key independently.
            mapped(out)
        }).expect("publish dependency term index")
    });
    let infos = Box::leak(Box::new(mapped(&info_file).expect("map full term info")));
    let index = Box::leak(Box::new(index));
    let (table, properties) = index[HEADER..].split_at(table_meta.len() as usize);
    (&bytemuck::cast_slice(infos)[..nodes], bytemuck::cast_slice(table), bytemuck::cast_slice(properties))
}

fn cached(path: &Path, expected: &[u8; HEADER], payload_bytes: u64) -> std::io::Result<Option<Mmap>> {
    let mut file = match File::open(path) {
        Ok(file) => file,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
    };
    if file.metadata()?.len() != HEADER as u64 + payload_bytes { return Ok(None); }
    let mut header = [0; HEADER];
    file.read_exact(&mut header)?;
    if &header != expected { return Ok(None); }
    let index = mapped(&file)?;
    // The machine's disk guard prunes cached files by last use.
    let _ = file.set_modified(std::time::SystemTime::now());
    Ok(Some(index))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::{Node, E};
    use std::os::unix::fs::MetadataExt;

    #[test]
    fn cached_index_tracks_the_open_inputs_and_prefix() {
        let dir = std::env::temp_dir().join(format!("leap-term-index-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let infos: Vec<_> = (0..1000).map(|n| Info { hash: expr::hash_node(&Node::of(E::Nat(n))), data: n as u32 * 257 }).collect();
        let table = expr::build_table(infos.len(), infos.iter().map(|inf| inf.hash));
        super::super::replace(&dir.join("info.bin"), bytemuck::cast_slice(&infos)).unwrap();
        super::super::replace(&dir.join("table.bin"), bytemuck::cast_slice(&table)).unwrap();
        let cache = dir.join("cache");
        let entries = || std::fs::read_dir(&cache).unwrap().map(|entry| entry.unwrap().path()).collect::<Vec<_>>();
        let (info, full, properties) = load_cached(&dir, infos.len(), &cache);
        assert_eq!(properties[1], 257);
        assert_eq!(properties[300], u16::MAX);
        let nodes = Vec::leak((0..infos.len()).map(|n| Node::of(E::Nat(n as u64))).collect());
        let exprs = expr::Exprs::new(expr::Base { nodes: expr::BaseNodes::from_static(nodes), info, table: full, properties }, vec![], vec![], vec![]);
        for (id, entry) in infos.iter().enumerate() {
            let e = expr::Expr(id as u32);
            assert_eq!((exprs.lbr(e), exprs.flags(e)), (entry.data >> 8, entry.data & 0xff));
        }
        assert_eq!(full, expr::encode_index(&table, &infos));
        let files = entries();
        assert_eq!(files.len(), 1);
        let index = &files[0];
        let inode = std::fs::metadata(index).unwrap().ino();
        assert_eq!(load_cached(&dir, infos.len(), &cache).1, full);
        assert_eq!(std::fs::metadata(index).unwrap().ino(), inode);
        let (_, prefix, short_prefix) = load_cached(&dir, 123, &cache);
        assert_eq!(short_prefix, &properties[..123]);
        let mut raw = table.clone();
        for id in (123..infos.len()).rev() { expr::table_remove_last(&mut raw, id as u32, infos[id].hash); }
        assert_eq!(prefix, expr::encode_index(&raw, &infos[..123]));
        assert_eq!(entries().len(), 2);
        assert_eq!(load_cached(&dir, infos.len(), &cache).1, full);
        assert_eq!(std::fs::metadata(index).unwrap().ino(), inode);
        super::super::replace(&dir.join("info.bin"), bytemuck::cast_slice(&infos)).unwrap();
        assert_eq!(load_cached(&dir, infos.len(), &cache).1, full);
        assert_eq!(entries().len(), 3);
        assert_eq!(std::fs::metadata(index).unwrap().ino(), inode);
        std::fs::remove_dir_all(dir).unwrap();
    }
}
