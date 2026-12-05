//! Position-independent trusted image. Loading validates its envelope; individual
//! records are decoded with checked indexing when touched by storage operations.
use std::{
    io::{self, Read, Seek, SeekFrom, Write},
    sync::Arc,
};

pub(crate) const NODES: usize = 1;
pub(crate) const NODES_ESC: usize = 2;
pub(crate) const META: usize = 3;
pub(crate) const META_ESC: usize = 4;
pub(crate) const LEVELS: usize = 5;
pub(crate) const NAMES: usize = 6;
pub(crate) const DECLS: usize = 7;
pub(crate) const WORDS: usize = 8;
pub(crate) const BYTES: usize = 9;
pub(crate) const HINTS: usize = 10;
pub(crate) const HINT_TABLE: usize = 11;
pub(crate) const LEVEL_TABLE: usize = 12;
pub(crate) const NAME_TABLE: usize = 13;
pub(crate) const DISPLAY_TABLE: usize = 14;
pub(crate) const DECL_INDEX: usize = 15;
pub(crate) const FREE_NAMES: usize = 16;
pub(crate) const BOOTSTRAP: usize = 17;
const SECTIONS: usize = 17;
const WIDTHS: [u64; SECTIONS] = [12, 12, 4, 24, 12, 32, 32, 4, 1, 8, 4, 8, 8, 8, 4, 8, 1];
const MAGIC: &[u8; 8] = b"leapbase";
const VERSION: u64 = 9;
const HASH: &[u8; 24] = b"leap-splitmix32-v1\0\0\0\0\0\0";
const HEADER: u64 = 8 + 8 * 7 + 24 + SECTIONS as u64 * 32;

/// The bytes of a loaded base: a file mapping supplied by the caller, or a
/// heap copy of the file. Its start is 8-byte aligned.
pub(crate) type Backing = Arc<dyn AsRef<[u8]> + Send + Sync>;

#[derive(Clone)]
pub(crate) enum Data {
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
            Self::Loaded(backing, range) => &backing_bytes(backing)[range.clone()],
        }
    }
}
/// The bytes of `backing` and whether they start 8-byte aligned, from one reading of it.
fn observe(backing: &Backing) -> (&[u8], bool) {
    let all: &[u8] = (**backing).as_ref();
    (all, all.as_ptr() as usize % 8 == 0)
}
/// The bytes of `backing`.
fn backing_bytes(backing: &Backing) -> &[u8] {
    (**backing).as_ref()
}
/// A file's bytes in 8-byte aligned heap storage.
#[cfg(test)]
struct Words(Vec<u64>, usize);
#[cfg(test)]
impl AsRef<[u8]> for Words {
    fn as_ref(&self) -> &[u8] {
        &bytemuck::cast_slice(self.0.as_slice())[..self.1]
    }
}
pub(crate) struct Image {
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
pub(crate) fn identity(path: &std::path::Path) -> io::Result<(u64, u64)> {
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
    pub(crate) fn u32s(&self, id: usize) -> &[u32] {
        bytemuck::cast_slice(self.sections[id - 1].bytes())
    }
    pub(crate) fn u64s(&self, id: usize) -> &[u64] {
        bytemuck::cast_slice(self.sections[id - 1].bytes())
    }
    pub(crate) fn section(&self, id: usize) -> Data {
        self.sections[id - 1].clone()
    }
    pub(crate) fn section_bytes(&self, id: usize) -> &[u8] {
        self.sections[id - 1].bytes()
    }
    /// A hash table section as the owned vector the storage maps index.
    pub(crate) fn table(&self, id: usize) -> Arc<Vec<u64>> {
        match &self.sections[id - 1] {
            Data::U64(v) => v.clone(),
            _ => Arc::new(self.u64s(id).to_vec()),
        }
    }
    /// An index section as the owned vector the storage maps index.
    pub(crate) fn index(&self, id: usize) -> Arc<Vec<u32>> {
        match &self.sections[id - 1] {
            Data::U32(v) => v.clone(),
            _ => Arc::new(self.u32s(id).to_vec()),
        }
    }
    pub(crate) fn bytes(&self) -> &[u8] {
        self.sections[BYTES - 1].bytes()
    }
    pub(crate) fn bootstrap(&self) -> &[u8] {
        self.sections[BOOTSTRAP - 1].bytes()
    }
    pub(crate) fn records(&self, id: usize) -> usize {
        self.sections[id - 1].bytes().len() / WIDTHS[id - 1] as usize
    }
    /// Read a base file into aligned heap storage and load it.
    #[cfg(test)]
    pub(crate) fn read(path: &std::path::Path, source: (u64, u64)) -> io::Result<Arc<Self>> {
        let mut f = std::fs::File::open(path)?;
        let len = usize::try_from(f.metadata()?.len()).map_err(|_| bad("kernel base too large"))?;
        let mut words = Vec::new();
        words.try_reserve_exact(len.div_ceil(8)).map_err(io::Error::other)?;
        words.resize(len.div_ceil(8), 0u64);
        f.read_exact(&mut bytemuck::cast_slice_mut(words.as_mut_slice())[..len])?;
        Self::load(Arc::new(Words(words, len)), source)
    }
    /// Validate a base's envelope and section directory. Its sections are
    /// ranges of `backing`, which must start 8-byte aligned and must not change.
    pub(crate) fn load(backing: Backing, source: (u64, u64)) -> io::Result<Arc<Self>> {
        if !cfg!(target_endian = "little") {
            return Err(bad("flat bases require a little-endian host"));
        }
        let (all, aligned) = observe(&backing);
        if !aligned {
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
            || counts[NODES_ESC - 1] > counts[NODES - 1]
            || counts[META_ESC - 1] > counts[META - 1]
            || counts[META_ESC - 1] >= (1 << 31)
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
}

/// A base written section by section, in order, as its records are produced: the image's encoder holds no section
/// it has written. The header, which gives each section's length, is written last, over the space left for it.
pub(crate) struct Writer<W: Write + Seek> {
    w: W,
    /// The section being written (1-based), and the byte length of each so far.
    current: usize,
    lens: [u64; SECTIONS],
}

impl<W: Write + Seek> Writer<W> {
    /// A writer of a base into `w`, which must be empty and at its start: the header is written at offset 0 and the
    /// sections after it.
    pub(crate) fn new(mut w: W) -> io::Result<Self> {
        if !cfg!(target_endian = "little") {
            return Err(bad("flat bases require a little-endian host"));
        }
        if w.stream_position()? != 0 || w.seek(SeekFrom::End(0))? != 0 {
            return Err(bad("a base is written into an empty sink"));
        }
        w.write_all(&[0; HEADER as usize])?;
        Ok(Self { w, current: 1, lens: [0; SECTIONS] })
    }

    /// Append `bytes` to section `id`, which is the section being written or a later one: the sections between,
    /// and the one being written, end there.
    pub(crate) fn put(&mut self, id: usize, bytes: &[u8]) -> io::Result<()> {
        assert!(id >= self.current && id <= SECTIONS, "base section {id} written out of order");
        while self.current < id {
            self.end_section()?;
        }
        self.w.write_all(bytes)?;
        self.lens[id - 1] += bytes.len() as u64;
        Ok(())
    }

    pub(crate) fn u32s(&mut self, id: usize, words: &[u32]) -> io::Result<()> {
        self.put(id, bytemuck::cast_slice(words))
    }

    pub(crate) fn u64s(&mut self, id: usize, words: &[u64]) -> io::Result<()> {
        self.put(id, bytemuck::cast_slice(words))
    }

    fn end_section(&mut self) -> io::Result<()> {
        let len = self.lens[self.current - 1];
        assert_eq!(len % WIDTHS[self.current - 1], 0, "base section {} ends inside a record", self.current);
        self.w.write_all(&[0; 7][..((8 - len % 8) % 8) as usize])?;
        self.current += 1;
        Ok(())
    }

    /// End the last section and write the header, for a base of `count` declarations from `source`.
    pub(crate) fn finish(mut self, count: usize, source: (u64, u64)) -> io::Result<W> {
        while self.current <= SECTIONS {
            self.end_section()?;
        }
        let mut header = Vec::with_capacity(HEADER as usize);
        let mut end = HEADER;
        for len in self.lens {
            end = (end + len + 7) & !7;
        }
        header.extend_from_slice(MAGIC);
        header.extend_from_slice(&VERSION.to_le_bytes());
        header.extend_from_slice(HASH);
        for n in [fingerprint(), source.0, source.1, count as u64, SECTIONS as u64, end] {
            header.extend_from_slice(&n.to_le_bytes());
        }
        let mut offset = HEADER;
        for (i, len) in self.lens.into_iter().enumerate() {
            for n in [(i + 1) as u64, WIDTHS[i], len / WIDTHS[i], offset] {
                header.extend_from_slice(&n.to_le_bytes());
            }
            offset = (offset + len + 7) & !7;
        }
        debug_assert_eq!(header.len() as u64, HEADER);
        self.w.seek(SeekFrom::Start(0))?;
        self.w.write_all(&header)?;
        self.w.seek(SeekFrom::Start(end))?;
        self.w.flush()?;
        Ok(self.w)
    }
}

/// `bytes` as a backing for [`Image::load`]: a copy in 8-byte aligned heap storage.
#[cfg(test)]
pub(crate) fn owned(bytes: &[u8]) -> Backing {
    let mut words = vec![0u64; bytes.len().div_ceil(8)];
    bytemuck::cast_slice_mut::<u64, u8>(words.as_mut_slice())[..bytes.len()].copy_from_slice(bytes);
    Arc::new(Words(words, bytes.len()))
}
