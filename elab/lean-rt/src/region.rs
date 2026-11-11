//! Compacted regions: `.olean` and `.ir` files, which are images of Lean objects at the base address
//! their header names ([the `.olean` format](../../../refs/olean.md)).
//!
//! A file is mapped at its base address when that range is free, so its pointers are valid as they are;
//! otherwise it is mapped elsewhere and every pointer is relocated, as Lean's `region_reader` does. The
//! parts of a module-system module (`.olean`, `.olean.server`, `.olean.private`; `.ir.sig`, `.ir`) are
//! written as one compaction, so later parts point into earlier ones, which are given as dependencies.
use crate::obj::*;
use std::fs::File;
use std::os::unix::io::AsRawFd;
use std::os::unix::fs::MetadataExt;

const HEADER: usize = 88;

/// A mapped region; it lives as long as the process.
#[derive(Clone, Copy, Debug)]
pub struct Region {
    /// The address the file asks to be mapped at.
    pub base: usize,
    /// Where it is mapped.
    pub begin: usize,
    pub size: usize,
    pub root: O,
    /// File identity of this image and the images its pointers refer to.
    pub fingerprint: [u8; 32],
}

#[derive(Debug)]
pub enum Error {
    Io(std::io::Error),
    Format(String),
}
impl From<std::io::Error> for Error {
    fn from(e: std::io::Error) -> Self {
        Error::Io(e)
    }
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Error::Io(e) => write!(f, "{e}"),
            Error::Format(s) => write!(f, "{s}"),
        }
    }
}

/// Map `path`, whose pointers may also point into the regions `deps`.
pub fn read(path: &std::path::Path, deps: &[Region]) -> Result<Region, Error> {
    let f = File::open(path)?;
    let metadata = f.metadata()?;
    let size = metadata.len() as usize;
    if size < HEADER + 8 {
        return Err(Error::Format(format!("{}: too short", path.display())));
    }
    let mut hdr = [0u8; HEADER];
    std::io::Read::read_exact(&mut &f, &mut hdr)?;
    if &hdr[0..5] != b"olean" || hdr[5] != 2 {
        return Err(Error::Format(format!("{}: not a version 2 olean image", path.display())));
    }
    if &hdr[7..13] != b"4.35.0" {
        return Err(Error::Format(format!("{}: not written by Lean 4.35.0", path.display())));
    }
    let base = usize::from_le_bytes(hdr[80..88].try_into().unwrap());
    let fd = f.as_raw_fd();
    let prot = libc::PROT_READ | libc::PROT_WRITE;
    let mut begin = unsafe { libc::mmap(base as *mut libc::c_void, size, prot, libc::MAP_PRIVATE | libc::MAP_FIXED_NOREPLACE, fd, 0) };
    if begin == libc::MAP_FAILED || begin as usize != base {
        if begin != libc::MAP_FAILED {
            unsafe { libc::munmap(begin, size) };
        }
        begin = unsafe { libc::mmap(std::ptr::null_mut(), size, prot, libc::MAP_PRIVATE, fd, 0) };
        if begin == libc::MAP_FAILED {
            return Err(std::io::Error::last_os_error().into());
        }
    }
    let begin = begin as usize;
    let mut hash = blake3::Hasher::new();
    // Use the identity of the open file that supplies the mapping, including its inode and change time.
    hash.update(&file_identity(&metadata));
    hash.update(&(deps.len() as u64).to_le_bytes());
    for dependency in deps { hash.update(&dependency.fingerprint); }
    let mut r = Region { base, begin, size, root: std::ptr::null_mut(), fingerprint: *hash.finalize().as_bytes() };
    let root_slot = (begin + HEADER) as *const usize;
    if begin == base && deps.iter().all(|d| d.begin == d.base) {
        r.root = unsafe { *root_slot } as O;
    } else {
        r.root = unsafe { relocate(&r, deps) }.map_err(|e| Error::Format(format!("{}: {e}", path.display())))?;
    }
    Ok(r)
}

/// Change time also detects in-place rewrites that preserve length and modification time.
pub fn file_identity(metadata: &std::fs::Metadata) -> [u8; 56] {
    let mut bytes = [0; 56];
    let fields = [metadata.dev(), metadata.ino(), metadata.len(), metadata.mtime() as u64,
        metadata.mtime_nsec() as u64, metadata.ctime() as u64, metadata.ctime_nsec() as u64];
    for (slot, field) in bytes.chunks_exact_mut(8).zip(fields) { slot.copy_from_slice(&field.to_le_bytes()); }
    bytes
}

fn fix(p: O, own: &Region, deps: &[Region]) -> Result<O, String> {
    if is_scalar(p) {
        return Ok(p);
    }
    let a = p as usize;
    if a >= own.base && a < own.base + own.size {
        return Ok((own.begin + (a - own.base)) as O);
    }
    for d in deps {
        if a >= d.base && a < d.base + d.size {
            return Ok((d.begin + (a - d.base)) as O);
        }
    }
    Err(format!("pointer {a:#x} outside the region and its dependencies"))
}

/// The walk of `region_reader::read`: objects follow the root slot back to back, 8-byte aligned.
unsafe fn relocate(r: &Region, deps: &[Region]) -> Result<O, String> {
    unsafe {
        let root = fix(*((r.begin + HEADER) as *const usize) as O, r, deps)?;
        let mut next = r.begin + HEADER + 8;
        let end = r.begin + r.size;
        while next < end {
            let o = next as O;
            let t = tag(o);
            let sz;
            if t <= MAX_CTOR_TAG {
                for i in 0..ctor_num_objs(o) {
                    ctor_set(o, i, fix(ctor_get(o, i), r, deps)?);
                }
                sz = (*o).cs_sz as usize;
            } else {
                match t {
                    ARRAY => {
                        for i in 0..array_size(o) {
                            *array_data(o).add(i) = fix(array_get(o, i), r, deps)?;
                        }
                        sz = 24 + 8 * array_cap(o);
                    }
                    SCALAR_ARRAY => sz = 24 + other(o) as usize * array_cap(o),
                    STRING => sz = 32 + str_cap(o),
                    MPZ => {
                        let p = o as *mut u8;
                        let n = (*(p.add(12) as *const i32)).unsigned_abs() as usize;
                        *(p.add(16) as *mut usize) = p.add(24) as usize;
                        sz = 24 + 8 * n;
                    }
                    THUNK | REF | TASK => {
                        *cell_val(o) = fix(*cell_val(o), r, deps)?;
                        sz = if t == REF { 16 } else { 24 };
                    }
                    _ => return Err(format!("object with tag {t} in a compacted region")),
                }
            }
            next += (sz + 7) & !7;
        }
        Ok(root)
    }
}

/// `ModuleData`'s fields: `imports`, `constNames`, `constants`, `extraConstNames`, `entries`, then the
/// scalar `isModule`.
pub mod module_data {
    pub const IMPORTS: usize = 0;
    pub const CONST_NAMES: usize = 1;
    pub const CONSTANTS: usize = 2;
    pub const EXTRA_CONST_NAMES: usize = 3;
    pub const ENTRIES: usize = 4;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn image_identity_tracks_replaced_files_and_region_dependencies() {
        let dir = std::env::temp_dir().join(format!("leap-region-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("fixture.olean");
        let mut bytes = vec![0; HEADER + 8];
        bytes[..5].copy_from_slice(b"olean");
        bytes[5] = 2;
        bytes[7..13].copy_from_slice(b"4.35.0");
        bytes[HEADER..].copy_from_slice(&1usize.to_le_bytes());
        std::fs::write(&path, &bytes).unwrap();
        let time = path.metadata().unwrap().modified().unwrap();
        let old = read(&path, &[]).unwrap();
        bytes[15] = 1;
        let replacement = dir.join("replacement");
        std::fs::write(&replacement, bytes).unwrap();
        File::options().write(true).open(&replacement).unwrap().set_modified(time).unwrap();
        std::fs::rename(&replacement, &path).unwrap();
        let new = read(&path, &[]).unwrap();
        let again = read(&path, &[]).unwrap();
        let dependent = read(&path, &[old]).unwrap();
        assert_eq!(old.root, bx(0));
        assert_ne!(old.fingerprint, new.fingerprint);
        assert_eq!(new.fingerprint, again.fingerprint);
        assert_ne!(new.fingerprint, dependent.fingerprint);
        for region in [old, new, again, dependent] {
            unsafe { libc::munmap(region.begin as *mut libc::c_void, region.size); }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}
