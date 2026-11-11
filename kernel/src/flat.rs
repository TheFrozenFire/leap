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
const SECTIONS: usize = 13;
const WIDTHS: [u64; SECTIONS] = [20, 24, 12, 32, 32, 4, 1, 16, 8, 8, 8, 8, 4];
const MAGIC: &[u8; 8] = b"leapbase";
const VERSION: u64 = 4;
const HASH: &[u8; 24] = b"leap-splitmix32-v1\0\0\0\0\0\0";
const HEADER: u64 = 8 + 8 * 6 + 24 + 32 + SECTIONS as u64 * 32;

pub enum Data {
    U32(Arc<Vec<u32>>),
    U64(Arc<Vec<u64>>),
    Bytes(Arc<Vec<u8>>),
}
impl Data {
    fn bytes(&self) -> &[u8] {
        match self {
            Self::U32(v) => bytemuck::cast_slice(v.as_slice()),
            Self::U64(v) => bytemuck::cast_slice(v.as_slice()),
            Self::Bytes(v) => v,
        }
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
pub fn binary() -> &'static blake3::Hash {
    static BINARY: std::sync::OnceLock<blake3::Hash> = std::sync::OnceLock::new();
    BINARY.get_or_init(|| {
        let mut h = blake3::Hasher::new();
        h.update_reader(File::open("/proc/self/exe").expect("this program")).expect("hash this program");
        h.finalize()
    })
}

pub fn identity(path: &std::path::Path) -> io::Result<(u64, [u8; 32])> {
    let binary = binary();
    let mut file = File::open(path)?;
    let len = file.metadata()?.len();
    let mut h = blake3::Hasher::new();
    h.update(binary.as_bytes());
    h.update_reader(&mut file)?;
    Ok((len, *h.finalize().as_bytes()))
}
fn fingerprint() -> u64 {
    u64::from_str_radix(env!("KERNEL_BASE_ABI"), 16).expect("kernel ABI fingerprint")
}

impl Image {
    pub fn u32s(&self, id: usize) -> &Arc<Vec<u32>> {
        match &self.sections[id - 1] {
            Data::U32(v) => v,
            _ => panic!("wrong section type"),
        }
    }
    pub fn u64s(&self, id: usize) -> &Arc<Vec<u64>> {
        match &self.sections[id - 1] {
            Data::U64(v) => v,
            _ => panic!("wrong section type"),
        }
    }
    pub fn bytes(&self) -> &[u8] {
        match &self.sections[BYTES - 1] {
            Data::Bytes(v) => v,
            _ => unreachable!(),
        }
    }
    pub fn records(&self, id: usize) -> usize {
        let bytes = match &self.sections[id - 1] {
            Data::U32(v) => v.len() * 4,
            Data::U64(v) => v.len() * 8,
            Data::Bytes(v) => v.len(),
        };
        bytes / WIDTHS[id - 1] as usize
    }
    pub fn read(path: &std::path::Path, source: (u64, [u8; 32])) -> io::Result<Arc<Self>> {
        if !cfg!(target_endian = "little") {
            return Err(bad("flat bases require a little-endian host"));
        }
        let mut f = File::open(path)?;
        let file_len = f.metadata()?.len();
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
        let source_len = read_u64(&mut f)?;
        let mut source_hash = [0; 32];
        f.read_exact(&mut source_hash)?;
        if (source_len, source_hash) != source {
            return Err(bad("kernel base export identity mismatch"));
        }
        let count =
            usize::try_from(read_u64(&mut f)?).map_err(|_| bad("declaration count too large"))?;
        if read_u64(&mut f)? != SECTIONS as u64 || read_u64(&mut f)? != file_len {
            return Err(bad("kernel base size mismatch"));
        }
        let mut counts = [0usize; SECTIONS];
        let mut lengths = [0usize; SECTIONS];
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
            lengths[i] = bytes as usize;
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
        for (table, entries) in [
            (HINT_TABLE, HINTS),
            (LEVEL_TABLE, LEVELS),
            (NAME_TABLE, NAMES),
            (DISPLAY_TABLE, NAMES),
        ] {
            let slots = counts[table - 1];
            if slots < 16 || !slots.is_power_of_two() || counts[entries - 1] > slots / 2 {
                return Err(bad("invalid base table capacity"));
            }
        }
        let mut sections = Vec::with_capacity(SECTIONS);
        for (i, &length) in lengths.iter().enumerate() {
            let section = if i + 1 == BYTES {
                let mut v = Vec::new();
                v.try_reserve_exact(length).map_err(io::Error::other)?;
                v.resize(length, 0);
                f.read_exact(&mut v)?;
                Data::Bytes(Arc::new(v))
            } else if i + 1 == META || (HINT_TABLE..=DISPLAY_TABLE).contains(&(i + 1)) {
                let mut v = Vec::new();
                v.try_reserve_exact(length / 8).map_err(io::Error::other)?;
                v.resize(length / 8, 0u64);
                f.read_exact(bytemuck::cast_slice_mut(v.as_mut_slice()))?;
                Data::U64(Arc::new(v))
            } else {
                let mut v = Vec::new();
                v.try_reserve_exact(length / 4).map_err(io::Error::other)?;
                v.resize(length / 4, 0u32);
                f.read_exact(bytemuck::cast_slice_mut(v.as_mut_slice()))?;
                Data::U32(Arc::new(v))
            };
            sections.push(section);
            let mut padding = [0; 7];
            f.read_exact(&mut padding[..(8 - length % 8) % 8])?;
        }
        Ok(Arc::new(Self { count, sections }))
    }
    pub fn write(&self, mut w: impl Write, source: (u64, [u8; 32])) -> io::Result<()> {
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
        w.write_all(&fingerprint().to_le_bytes())?;
        w.write_all(&source.0.to_le_bytes())?;
        w.write_all(&source.1)?;
        for n in [self.count as u64, SECTIONS as u64, end] {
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
