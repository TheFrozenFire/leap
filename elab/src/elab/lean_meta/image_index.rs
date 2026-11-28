//! The locations of each extension's exported arrays in the immutable dependency images.
use lean_rt::images::{ImageEntries, Images};
use lean_rt::name::name_string;
use lean_rt::obj::O;
use lean_rt::region::Region;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::path::PathBuf;
use std::sync::Arc;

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

type Directory = FxHashMap<Arc<str>, Vec<Location>>;

fn key(images: &Images, regions: &[[Region; 3]]) -> blake3::Hash {
    let mut h = blake3::Hasher::new();
    h.update(env!("LEAP_IMAGE_CACHE_ID").as_bytes());
    for (m, parts) in images.modules().iter().zip(regions) {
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

/// The three module-system parts must be fresh mappings seen only by the read-only index scan.
/// A displaced part can force pointer fixups even in later parts at their preferred addresses.
unsafe fn release_scan_pages(parts: &[Region; 3]) {
    if parts.iter().all(|r| r.begin == r.base) {
        for r in parts {
            unsafe { libc::madvise(r.begin as *mut libc::c_void, r.size, libc::MADV_DONTNEED); }
        }
    }
}

/// Index the images' extension arrays from their startup cache (`super::startup_cache`, by the images and the code
/// that reads them) or build the index there, and name the runtime's function directory cache next to it.
fn populate(images: &mut Images) -> Result<(), lean_rt::region::Error> {
    let regions: Vec<_> = (0..images.modules().len()).map(|i| images.olean(i)).collect::<Result<_, _>>()?;
    let key = key(images, &regions);
    let dir = super::startup_cache(&key);
    let path = dir.join("olean-entries.bin");
    let path = path.as_path();
    images.registration_cache = Some((dir.join("ir-functions.bin"), key));
    if let Ok(raw) = std::fs::read(path)
        && let Some(indices) = decode(&raw, key, &regions)
    {
        // SAFETY: decode resolves all entries to the permanent mapped regions.
        unsafe { images.set_entry_directory(indices); }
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
    // Only the module system has separate .olean parts opened by this scan.
    for (module, parts) in images.modules().iter().zip(&regions) {
        if module.ir_sig.is_some() {
            unsafe { release_scan_pages(parts); }
        }
    }
    let payload = bincode::serialize(&directory).expect("serialize imported entry index");
    // A pruning process may have removed the directory meanwhile: the next process then builds the index again.
    match crate::env::replace_parts(path, &[key.as_bytes(), blake3::hash(&payload).as_bytes(), &payload]) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        r => r?,
    }
    Ok(())
}

/// Index the images' extension arrays and set up the runtime's function directory cache, both kept by the images'
/// content in this machine's cache (`startup/`), so that every process loading the same images reads them.
pub(super) fn imported(search: Vec<PathBuf>, roots: &[O], provided: &mut dyn FnMut(&str) -> Option<lean_rt::images::Provided>) -> Images {
    let mut images = Images::imported(search, roots, provided).unwrap_or_else(|e| panic!("loading imported Lean images: {e}"));
    populate(&mut images).expect("index imported Lean extension entries");
    images
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scan_preserves_pointer_fixups_in_parts_at_their_preferred_address() {
        // Model three separate parts. The second and third contain relocated pointers
        // into the first, which could not be mapped at its preferred address.
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
        let ptr = unsafe { libc::mmap(std::ptr::null_mut(), 3 * page, libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0) };
        assert_ne!(ptr, libc::MAP_FAILED);
        let mut parts = std::array::from_fn(|i| {
            let begin = ptr as usize + i * page;
            Region { base: begin, begin, root: std::ptr::null_mut(), size: page, fingerprint: [0; 32] }
        });
        parts[0].base = 0;
        unsafe {
            for part in &parts[1..] { *(part.begin as *mut usize) = parts[0].begin; }
            release_scan_pages(&parts);
            for part in &parts[1..] { assert_eq!(*(part.begin as *const usize), parts[0].begin); }
            assert_eq!(libc::munmap(ptr, 3 * page), 0);
        }
    }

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
