//! Position-independent trusted image. Loading validates its envelope; individual
//! records are decoded with checked indexing when touched by storage operations.
use std::{
    fs::File,
    io::{self, Read, Write},
    sync::Arc,
};

pub const NODES: usize = 1;
pub const META: usize = 2;
pub const LEVELS: usize = 3;
pub const NAMES: usize = 4;
pub const DECLS: usize = 5;
pub const WORDS: usize = 6;
pub const BYTES: usize = 7;
pub const HINTS: usize = 8;
pub const HINT_TABLE: usize = 9;
pub const LEVEL_TABLE: usize = 10;
pub const NAME_TABLE: usize = 11;
pub const DISPLAY_TABLE: usize = 12;
pub const DECL_INDEX: usize = 13;
pub const FREE_NAMES: usize = 14;
pub const BOOTSTRAP: usize = 15;
const SECTIONS: usize = 15;
const WIDTHS: [u64; SECTIONS] = [20, 24, 12, 32, 32, 4, 1, 8, 4, 8, 8, 8, 4, 8, 1];
const MAGIC: &[u8; 8] = b"leapbase";
const VERSION: u64 = 8;
const HASH: &[u8; 24] = b"leap-splitmix32-v1\0\0\0\0\0\0";
const HEADER: u64 = 8 + 8 * 7 + 24 + SECTIONS as u64 * 32;

/// The bytes of a loaded base: a file mapping supplied by the caller, or a
/// heap copy of the file. Its start is 8-byte aligned.
pub type Backing = Arc<dyn AsRef<[u8]> + Send + Sync>;

#[derive(Clone)]
pub enum Data {
    U32(Arc<Vec<u32>>),
    U64(Arc<Vec<u64>>),
    Bytes(Arc<Vec<u8>>),
    /// A section of a loaded base, as a byte range of its backing.
    Loaded(Backing, std::ops::Range<usize>),
}
impl Data {
    pub(crate) fn bytes(&self) -> &[u8] {
        match self {
            Self::U32(v) => bytemuck::cast_slice(v.as_slice()),
            Self::U64(v) => bytemuck::cast_slice(v.as_slice()),
            Self::Bytes(v) => v,
            Self::Loaded(backing, range) => &(**backing).as_ref()[range.clone()],
        }
    }
}
/// A file's bytes in 8-byte aligned heap storage.
struct Words(Vec<u64>, usize);
impl AsRef<[u8]> for Words {
    fn as_ref(&self) -> &[u8] {
        &bytemuck::cast_slice(self.0.as_slice())[..self.1]
    }
}
pub struct Image {
    pub count: usize,
    pub sections: Vec<Data>,
}
fn bad(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}
fn read_u64(r: &mut impl Read) -> io::Result<u64> {
    let mut bytes = [0; 8];
    r.read_exact(&mut bytes)?;
    Ok(u64::from_le_bytes(bytes))
}
pub fn identity(path: &std::path::Path) -> io::Result<(u64, u64)> {
    let metadata = path.metadata()?;
    let modified = metadata
        .modified()?
        .duration_since(std::time::UNIX_EPOCH)
        .map_err(|_| bad("export timestamp predates epoch"))?;
    Ok((
        metadata.len(),
        u64::try_from(modified.as_nanos()).map_err(|_| bad("export timestamp out of range"))?,
    ))
}
fn fingerprint() -> u64 {
    u64::from_str_radix(env!("KERNEL_BASE_ABI"), 16).expect("kernel ABI fingerprint")
}

impl Image {
    pub fn u32s(&self, id: usize) -> &[u32] {
        bytemuck::cast_slice(self.sections[id - 1].bytes())
    }
    pub fn u64s(&self, id: usize) -> &[u64] {
        bytemuck::cast_slice(self.sections[id - 1].bytes())
    }
    pub(crate) fn section(&self, id: usize) -> Data {
        self.sections[id - 1].clone()
    }
    /// A hash table section as the owned vector the storage maps index.
    pub fn table(&self, id: usize) -> Arc<Vec<u64>> {
        match &self.sections[id - 1] {
            Data::U64(v) => v.clone(),
            _ => Arc::new(self.u64s(id).to_vec()),
        }
    }
    /// An index section as the owned vector the storage maps index.
    pub fn index(&self, id: usize) -> Arc<Vec<u32>> {
        match &self.sections[id - 1] {
            Data::U32(v) => v.clone(),
            _ => Arc::new(self.u32s(id).to_vec()),
        }
    }
    pub fn bytes(&self) -> &[u8] {
        self.sections[BYTES - 1].bytes()
    }
    pub fn bootstrap(&self) -> &[u8] {
        self.sections[BOOTSTRAP - 1].bytes()
    }
    pub fn records(&self, id: usize) -> usize {
        self.sections[id - 1].bytes().len() / WIDTHS[id - 1] as usize
    }
    /// Read a base file into aligned heap storage and load it.
    pub fn read(path: &std::path::Path, source: (u64, u64)) -> io::Result<Arc<Self>> {
        let mut f = File::open(path)?;
        let len = usize::try_from(f.metadata()?.len()).map_err(|_| bad("kernel base too large"))?;
        let mut words = Vec::new();
        words.try_reserve_exact(len.div_ceil(8)).map_err(io::Error::other)?;
        words.resize(len.div_ceil(8), 0u64);
        f.read_exact(&mut bytemuck::cast_slice_mut(words.as_mut_slice())[..len])?;
        Self::load(Arc::new(Words(words, len)), source)
    }
    /// Validate a base's envelope and section directory. Its sections are
    /// ranges of `backing`, which must start 8-byte aligned and must not change.
    pub fn load(backing: Backing, source: (u64, u64)) -> io::Result<Arc<Self>> {
        if !cfg!(target_endian = "little") {
            return Err(bad("flat bases require a little-endian host"));
        }
        let all: &[u8] = (*backing).as_ref();
        if all.as_ptr() as usize % 8 != 0 {
            return Err(bad("kernel base backing is not 8-byte aligned"));
        }
        let file_len = all.len() as u64;
        let mut f = io::Cursor::new(all);
        let mut magic = [0; 8];
        f.read_exact(&mut magic)?;
        if &magic != MAGIC || read_u64(&mut f)? != VERSION {
            return Err(bad("unsupported kernel base format"));
        }
        let mut hash = [0; 24];
        f.read_exact(&mut hash)?;
        if &hash != HASH || read_u64(&mut f)? != fingerprint() {
            return Err(bad("kernel base hash or ABI mismatch"));
        }
        if (read_u64(&mut f)?, read_u64(&mut f)?) != source {
            return Err(bad("kernel base export identity mismatch"));
        }
        let count =
            usize::try_from(read_u64(&mut f)?).map_err(|_| bad("declaration count too large"))?;
        if read_u64(&mut f)? != SECTIONS as u64 || read_u64(&mut f)? != file_len {
            return Err(bad("kernel base size mismatch"));
        }
        let mut counts = [0usize; SECTIONS];
        let mut ranges: [std::ops::Range<usize>; SECTIONS] = Default::default();
        let mut end = HEADER;
        for i in 0..SECTIONS {
            let id = read_u64(&mut f)?;
            let width = read_u64(&mut f)?;
            let n = read_u64(&mut f)?;
            let offset = read_u64(&mut f)?;
            let bytes = n
                .checked_mul(width)
                .ok_or_else(|| bad("section size overflow"))?;
            if id != (i + 1) as u64 || width != WIDTHS[i] || offset != end || offset % 8 != 0 {
                return Err(bad("invalid section directory"));
            }
            end = offset
                .checked_add(bytes)
                .and_then(|v| v.checked_add(7))
                .map(|v| v & !7)
                .ok_or_else(|| bad("section offset overflow"))?;
            if end > file_len || bytes > isize::MAX as u64 {
                return Err(bad("section exceeds file bounds"));
            }
            counts[i] = usize::try_from(n).map_err(|_| bad("section count too large"))?;
            ranges[i] = offset as usize..(offset + bytes) as usize;
        }
        if end != file_len
            || counts[NODES - 1] != counts[META - 1]
            || counts[DECL_INDEX - 1] != counts[NAMES - 1]
            || counts[LEVELS - 1] == 0
            || counts[NAMES - 1] == 0
            || counts[DECLS - 1] > counts[NAMES - 1]
            || counts[NODES - 1] >= u32::MAX as usize
            || counts[NAMES - 1] > u32::MAX as usize
            || counts[LEVELS - 1] > u32::MAX as usize
        {
            return Err(bad("inconsistent kernel base counts"));
        }
        // The hint index's directory has a bucket offset per key and one past the last, which counts its records.
        let directory = &ranges[HINT_TABLE - 1];
        if counts[HINT_TABLE - 1] != crate::hint_index::keys(counts[NODES - 1] as u32, counts[NAMES - 1] as u32) + 1
            || u32::from_le_bytes(all[directory.end - 4..directory.end].try_into().unwrap()) as usize != counts[HINTS - 1]
        {
            return Err(bad("inconsistent kernel base hint index"));
        }
        for (table, entries) in [
            (LEVEL_TABLE, LEVELS),
            (NAME_TABLE, NAMES),
            (DISPLAY_TABLE, NAMES),
        ] {
            let slots = counts[table - 1];
            if slots < 16 || !slots.is_power_of_two() || counts[entries - 1] > slots / 2 {
                return Err(bad("invalid base table capacity"));
            }
        }
        let sections = ranges
            .into_iter()
            .map(|range| Data::Loaded(backing.clone(), range))
            .collect();
        Ok(Arc::new(Self { count, sections }))
    }
    pub fn write(&self, mut w: impl Write, source: (u64, u64)) -> io::Result<()> {
        if !cfg!(target_endian = "little") {
            return Err(bad("flat bases require a little-endian host"));
        }
        let mut end = HEADER;
        for section in &self.sections {
            end = (end + section.bytes().len() as u64 + 7) & !7;
        }
        w.write_all(MAGIC)?;
        w.write_all(&VERSION.to_le_bytes())?;
        w.write_all(HASH)?;
        for n in [
            fingerprint(),
            source.0,
            source.1,
            self.count as u64,
            SECTIONS as u64,
            end,
        ] {
            w.write_all(&n.to_le_bytes())?;
        }
        let mut offset = HEADER;
        for (i, section) in self.sections.iter().enumerate() {
            let len = section.bytes().len() as u64;
            assert_eq!(len % WIDTHS[i], 0);
            for n in [(i + 1) as u64, WIDTHS[i], len / WIDTHS[i], offset] {
                w.write_all(&n.to_le_bytes())?;
            }
            offset = (offset + len + 7) & !7;
        }
        for section in &self.sections {
            let bytes = section.bytes();
            w.write_all(bytes)?;
            w.write_all(&[0; 7][..(8 - bytes.len() % 8) % 8])?;
        }
        w.flush()
    }
}
