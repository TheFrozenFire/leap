//! The locations of each extension's exported arrays in the immutable dependency images.
use lean_rt::images::{ImageEntries, Images};
use lean_rt::name::name_string;
use lean_rt::obj::O;
use lean_rt::region::Region;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// An array may belong to an earlier part of the same compaction.
#[derive(Serialize, Deserialize)]
struct Location {
    module: u32,
    private: bool,
    part: u8,
    offset: u64,
}

impl Location {
    fn new(module: usize, private: bool, parts: &[Region; 3], array: O) -> Option<Self> {
        for (part, region) in parts.iter().enumerate() {
            if let Some(offset) = (array as usize).checked_sub(region.begin)
                && offset < region.size
            {
                return Some(Self { module: module.try_into().ok()?, private, part: part as u8, offset: offset as u64 });
            }
        }
        None
    }

    fn array(&self, parts: &[Region; 3]) -> Option<O> {
        let r = parts.get(self.part as usize)?;
        let offset = usize::try_from(self.offset).ok()?;
        // The first object follows the region header and root word. An array includes its two size words.
        if offset < 96 || offset % 8 != 0 || offset.checked_add(24)? > r.size { return None; }
        Some((r.begin + offset) as O)
    }
}

type Directory = FxHashMap<Rc<str>, Vec<Location>>;

fn key(images: &Images, regions: &[[Region; 3]]) -> blake3::Hash {
    let mut h = blake3::Hasher::new();
    h.update(env!("LEAP_BUILD_ID").as_bytes());
    for (m, parts) in images.modules.iter().zip(regions) {
        let name = name_string(m.name);
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update(&m.ir.fingerprint);
        h.update(&parts[2].fingerprint);
    }
    h.finalize()
}

fn decode(raw: &[u8], key: blake3::Hash, regions: &[[Region; 3]]) -> Option<ImageEntries> {
    let (header, payload) = raw.split_at_checked(64)?;
    if &header[..32] != key.as_bytes() || &header[32..] != blake3::hash(payload).as_bytes() { return None; }
    let directory: Directory = bincode::deserialize(payload).ok()?;
    let mut indices = ImageEntries::default();
    for (name, entries) in directory {
        let rows = indices.entry(name).or_default();
        for loc in entries {
            let i = loc.module as usize;
            let array = loc.array(regions.get(i)?)?;
            if rows.last().is_some_and(|r| r.0 > i) { return None; }
            if rows.last().is_none_or(|r| r.0 != i) { rows.push((i, [std::ptr::null_mut(); 2])); }
            let slot = &mut rows.last_mut()?.1[usize::from(loc.private)];
            if !slot.is_null() { return None; }
            *slot = array;
        }
    }
    Some(indices)
}

/// Index the images' extension arrays from the cache in `dir` (this machine's cache, `startup/` by the images' key) or
/// build the index there, and name the runtime's function directory cache next to it.
fn populate(images: &mut Images, dir: &Path) -> Result<(), lean_rt::region::Error> {
    let regions: Vec<_> = (0..images.modules.len()).map(|i| images.olean(i)).collect::<Result<_, _>>()?;
    let key = key(images, &regions);
    let dir = dir.join(lean_rt::native::hex(&key.as_bytes()[..16]));
    std::fs::create_dir_all(&dir).map_err(|e| lean_rt::region::Error::Format(format!("{}: {e}", dir.display())))?;
    let path = dir.join("olean-entries.bin");
    let path = path.as_path();
    images.registration_cache = Some((dir.join("ir-functions.bin"), key));
    if let Ok(raw) = std::fs::read(path)
        && let Some(indices) = decode(&raw, key, &regions)
    {
        images.set_entry_directory(indices);
        return Ok(());
    }
    let mut directory = Directory::default();
    for (name, rows) in images.entry_directory()? {
        let locations = directory.entry(name.clone()).or_default();
        for &(i, arrays) in rows {
            for (side, array) in arrays.into_iter().enumerate() {
                if array.is_null() { continue; }
                locations.push(Location::new(i, side == 1, &regions[i], array)
                    .ok_or_else(|| lean_rt::region::Error::Format(format!("extension {name} outside its compacted image")))?);
            }
        }
    }
    // These .olean mappings were opened here and have only been read by the directory
    // scan. A displaced part may force pointer fixups in every later part, even when the
    // later mapping is at its preferred address. Keep all such groups resident.
    for (module, parts) in images.modules.iter().zip(&regions) {
        if module.ir_sig.is_some() && parts.iter().all(|r| r.begin == r.base) {
            for region in parts {
                unsafe { libc::madvise(region.begin as *mut libc::c_void, region.size, libc::MADV_DONTNEED); }
            }
        }
    }
    let payload = bincode::serialize(&directory).expect("serialize imported entry index");
    crate::env::replace_parts(path, &[key.as_bytes(), blake3::hash(&payload).as_bytes(), &payload])?;
    Ok(())
}

/// Index the images' extension arrays and set up the runtime's function directory cache, both kept by the images'
/// content in this machine's cache (`startup/`), so that every process loading the same images reads them.
pub(super) fn imported(search: Vec<PathBuf>, roots: &[O]) -> Images {
    let mut images = Images::imported(search, roots).unwrap_or_else(|e| panic!("loading imported Lean images: {e}"));
    populate(&mut images, &super::cache_dir().join("startup")).expect("index imported Lean extension entries");
    images
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn index_relocates_arrays_from_earlier_parts_and_rejects_changed_inputs() {
        let region = |begin| Region { base: 0, begin, size: 256, root: std::ptr::null_mut(), fingerprint: [0; 32] };
        let old = [region(4096), region(8192), region(12288)];
        let new = [region(16384), region(20480), region(24576)];
        let loc = Location::new(0, true, &old, (old[0].begin + 128) as O).unwrap();
        assert_eq!(loc.array(&new), Some((new[0].begin + 128) as O));
        let key = blake3::hash(b"images");
        let serialize = |offset| {
            let loc = Location { offset, ..loc };
            let entries = Directory::from_iter([("ext".into(), vec![loc])]);
            let data = bincode::serialize(&entries).unwrap();
            [key.as_bytes().as_slice(), blake3::hash(&data).as_bytes(), &data].concat()
        };
        let mut raw = serialize(128);
        let indices = decode(&raw, key, &[new]).unwrap();
        assert_eq!(indices["ext"][0].0, 0);
        assert!(indices["ext"][0].1[0].is_null());
        assert_eq!(indices["ext"][0].1[1] as usize, new[0].begin + 128);
        assert!(decode(&raw, blake3::hash(b"replacement"), &[new]).is_none());
        *raw.last_mut().unwrap() ^= 1;
        assert!(decode(&raw, key, &[new]).is_none());
        assert!(decode(&serialize(248), key, &[new]).is_none());
    }
}
