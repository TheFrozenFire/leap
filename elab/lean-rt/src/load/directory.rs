//! The linked function directory of an immutable import closure. Names and declarations are
//! image-relative addresses. Only a name collision, a function call or a registered override
//! needs the underlying Lean objects on a warm load.
use crate::images::Images;
use crate::interp::{Fun, Functions, Host, Kind, Rt};
use crate::ir::Head;
use crate::name::{NameKey, name_eq_raw};
use crate::obj::*;
use crate::region::{Error, Region};
use rustc_hash::{FxBuildHasher, FxHashMap};
use serde::{Deserialize, Serialize};
use std::hash::BuildHasher;
use std::io::{self, Write};
use std::path::PathBuf;

#[derive(Clone, Default, Serialize, Deserialize)]
pub(crate) struct FunctionIndex {
    slots: Vec<u32>,
    id_mask: u32,
}

impl FunctionIndex {
    pub(crate) fn new<H: Host>(fns: &Functions<H>) -> Self {
        Self::new_prefix(fns, fns.len())
    }

    pub(crate) fn new_prefix<H: Host>(fns: &Functions<H>, count: usize) -> Self {
        let len = u32::try_from(count).expect("IR function count");
        let id_mask = u32::MAX >> len.leading_zeros().min(31);
        let capacity = (count + count / 2 + 1).next_power_of_two();
        let mut slots = vec![0; capacity];
        for (id, fun) in fns.iter().take(count).enumerate() {
            let hash = FxBuildHasher.hash_one(NameKey(fun.name));
            let mut i = hash as usize & (capacity - 1);
            while slots[i] != 0 { i = (i + 1) & (capacity - 1); }
            slots[i] = (id as u32 + 1) | ((hash >> 32) as u32 & !id_mask);
        }
        Self { slots, id_mask }
    }

    pub(crate) fn is_empty(&self) -> bool { self.slots.is_empty() }

    #[inline]
    pub(crate) fn find<H: Host>(&self, name: O, fns: &Functions<H>) -> Option<u32> {
        let hash = FxBuildHasher.hash_one(NameKey(name));
        self.find_hashed(hash, fns, |candidate| unsafe { name_eq_raw(name, candidate) })
    }

    #[inline]
    pub(crate) fn find_hashed<H: Host>(&self, hash: u64, fns: &Functions<H>, mut matches: impl FnMut(O) -> bool) -> Option<u32> {
        if self.slots.is_empty() { return None; }
        let mask = self.slots.len() - 1;
        let mut i = hash as usize & mask;
        let fingerprint = (hash >> 32) as u32 & !self.id_mask;
        loop {
            let word = self.slots[i];
            if word == 0 { return None; }
            if word & !self.id_mask == fingerprint {
                let id = (word & self.id_mask) - 1;
                if matches(fns[id as usize].name) { return Some(id); }
            }
            i = (i + 1) & mask;
        }
    }
}

#[derive(Serialize, Deserialize)]
struct Location {
    region: u32,
    offset: u64,
}

struct Regions {
    ordered: Vec<Region>,
    by_address: Vec<usize>,
}

impl Regions {
    fn new(images: &Images) -> Self {
        let ordered: Vec<_> = images.modules().iter().flat_map(|m| [m.ir_sig.unwrap_or(m.ir), m.ir]).collect();
        let mut by_address: Vec<_> = (0..ordered.len()).collect();
        by_address.sort_unstable_by_key(|&i| ordered[i].begin);
        Self { ordered, by_address }
    }

    fn locate(&self, value: O) -> Option<Location> {
        if is_scalar(value) { return Some(Location { region: u32::MAX, offset: value as u64 }); }
        let address = value as usize;
        let end = self.by_address.partition_point(|&i| self.ordered[i].begin <= address);
        let region = *self.by_address.get(end.checked_sub(1)?)?;
        let r = self.ordered[region];
        let offset = address - r.begin;
        (offset < r.size).then_some(Location { region: region.try_into().ok()?, offset: offset as u64 })
    }

    fn resolve(&self, loc: &Location) -> Option<O> {
        if loc.region == u32::MAX { return (loc.offset == 1).then_some(bx(0)); }
        let r = self.ordered.get(loc.region as usize)?;
        let offset = usize::try_from(loc.offset).ok()?;
        // A declaration or a name follows the image header and has at least one object field.
        if offset < 96 || offset % 8 != 0 || offset.checked_add(16)? > r.size { return None; }
        Some((r.begin + offset) as O)
    }
}

#[derive(Serialize, Deserialize)]
enum Binding { Ir, Missing, Registered, Alias(u32), Expand(u32) }

/// A function: its name, its declaration, how it is bound, and where its packed signature ([`DeclHead::pack`])
/// begins in the directory's signatures file.
#[derive(Serialize, Deserialize)]
struct Row { name: Location, declaration: Location, binding: Binding, signature: u32 }

#[derive(Serialize, Deserialize)]
struct Directory {
    rows: Vec<Row>,
    /// The signatures file beside the directory, named by its content hash, and its length.
    signatures: ([u8; 32], u64),
    names: FunctionIndex,
    inits: FxHashMap<u32, u32>,
    init_order: Vec<u32>,
    init_origins: Vec<(usize, bool)>,
    reduced: FxHashMap<u32, u32>,
    exported: FxHashMap<u32, u32>,
}

pub(super) struct Cache { path: PathBuf, pub(super) key: blake3::Hash }

impl Cache {
    pub(super) fn new<H: Host>(rt: &Rt<H>, images: &Images, first: &[bool]) -> Option<Self> {
        if !rt.fns.is_empty() { return None; }
        let (path, identity) = images.registration_cache.as_ref()?;
        let mut h = blake3::Hasher::new();
        h.update(identity.as_bytes());
        // The images whose IR registers first decide which declaration a shared name's function is.
        let marked: Vec<u8> = (0..images.modules().len()).map(|i| first.get(i).copied().unwrap_or(false) as u8).collect();
        h.update(&marked);
        for r in rt.registrations() {
            h.update(&(r.len() as u64).to_le_bytes());
            h.update(r.as_bytes());
        }
        Some(Self { path: path.clone(), key: h.finalize() })
    }

    pub(super) fn restore<H: Host>(&self, rt: &mut Rt<H>, im: &Images) -> Result<bool, Error> {
        let data = match std::fs::read(&self.path) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
            other => other?,
        };
        let Some((header, payload)) = data.split_at_checked(64) else { return Ok(false) };
        if &header[..32] != self.key.as_bytes() || &header[32..] != blake3::hash(payload).as_bytes() {
            return Ok(false);
        }
        let Ok(dir) = bincode::deserialize::<Directory>(payload) else { return Ok(false) };
        let Some(signatures) = map_signatures(&self.signatures_path(&dir.signatures.0), dir.signatures.1)? else { return Ok(false) };
        let regions = Regions::new(im);
        let n = dir.rows.len();
        let valid = |id: &u32| (*id as usize) < n;
        if !dir.names.slots.len().is_power_of_two() || dir.names.slots.len() <= n
            || !dir.names.slots.contains(&0)
            || dir.init_order.iter().any(|id| !valid(id))
            || dir.inits.iter().chain(&dir.reduced).chain(&dir.exported).any(|(a, b)| !valid(a) || !valid(b))
            || dir.names.slots.iter().any(|&word| word != 0 && !(1..=n).contains(&((word & dir.names.id_mask) as usize)))
            || dir.rows.iter().any(|r| r.signature as usize >= signatures.len())
        { return Ok(false); }
        // Keep the linked directory private until all its rows have been validated.
        let mut functions = Vec::with_capacity(n);
        for Row { name, declaration, binding, signature } in dir.rows {
            let (Some(name), Some(source)) = (regions.resolve(&name), regions.resolve(&declaration)) else { return Ok(false) };
            if is_scalar(source) { return Ok(false); }
            let (kind, host) = match binding {
                Binding::Ir => (Kind::Ir, false),
                Binding::Missing => (Kind::Missing, false),
                Binding::Alias(g) if valid(&g) => (Kind::Alias(g), false),
                Binding::Expand(g) if valid(&g) => (Kind::Expand(g), false),
                Binding::Registered => rt.registered_kind(name),
                Binding::Alias(_) | Binding::Expand(_) => return Ok(false),
            };
            // These immutable mappings outlive the interpreter.
            let packed = signatures[signature as usize..].as_ptr();
            functions.push(Fun::new(name, Some(unsafe { Head::from_image_packed(source, packed) }), kind, host));
        }
        rt.install_imports(functions);
        rt.imported_names = dir.names;
        rt.inits = dir.inits;
        rt.init_order = dir.init_order;
        rt.init_origins = dir.init_origins;
        rt.reduced_original = dir.reduced;
        rt.exported_original = dir.exported;
        Ok(true)
    }

    pub(super) fn save<H: Host>(&self, rt: &Rt<H>, im: &Images) -> Result<(), Error> {
        let regions = Regions::new(im);
        let mut packed = Vec::new();
        let row = |f: &Fun<H>| {
            let binding = match f.kind {
                Kind::Ir => Binding::Ir, Kind::Prim(..) => Binding::Registered,
                // A C function's address is this process's: the next one finds it again.
                Kind::Missing | Kind::Foreign(_) => Binding::Missing,
                Kind::Alias(g) => Binding::Alias(g), Kind::Expand(g) => Binding::Expand(g),
            };
            let head = f.head.as_ref()?;
            let signature = u32::try_from(packed.len()).expect("packed signatures below 4 GiB");
            head.pack(&mut packed);
            Some(Row { name: regions.locate(f.name)?, declaration: regions.locate(head.source())?, binding, signature })
        };
        let Some(rows) = rt.fns.iter().map(row).collect() else {
            return Err(Error::Format("imported IR function outside its compacted images".into()));
        };
        let hash = *blake3::hash(&packed).as_bytes();
        let signatures = self.signatures_path(&hash);
        if !signatures.exists() {
            let tmp = signatures.with_extension(format!("{}.tmp", std::process::id()));
            match std::fs::write(&tmp, &packed).and_then(|()| std::fs::rename(&tmp, &signatures)) {
                // A pruning process may have removed the directory meanwhile: the next process then links again.
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
                Err(e) => { let _ = std::fs::remove_file(tmp); return Err(e.into()); }
                Ok(()) => {}
            }
        }
        let dir = Directory { rows, signatures: (hash, packed.len() as u64), names: FunctionIndex::new(&rt.fns), inits: rt.inits.clone(),
            init_order: rt.init_order.clone(), init_origins: rt.init_origins.clone(), reduced: rt.reduced_original.clone(),
            exported: rt.exported_original.clone() };
        let payload = bincode::serialize(&dir).expect("serialize imported IR directory");
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let sequence = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let tmp = self.path.with_extension(format!("{}.{}.tmp", std::process::id(), sequence));
        let write = || -> io::Result<()> {
            let mut file = std::fs::File::create(&tmp)?;
            file.write_all(self.key.as_bytes())?;
            file.write_all(blake3::hash(&payload).as_bytes())?;
            file.write_all(&payload)?;
            std::fs::rename(&tmp, &self.path)
        };
        match write() {
            // A pruning process may have removed the directory meanwhile: the next process then links the images again.
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => {
                let _ = std::fs::remove_file(tmp);
                return Err(e.into());
            }
            Ok(()) => {}
        }
        Ok(())
    }
}

impl Cache {
    /// The signatures file of content hash `hash`, beside the directory.
    fn signatures_path(&self, hash: &[u8; 32]) -> PathBuf {
        let name = hash.iter().map(|b| format!("{b:02x}")).collect::<String>();
        self.path.with_file_name(format!("ir-signatures-{name}.bin"))
    }
}

/// The signatures file at `path`, of `len` bytes, mapped for the process without readahead: a build decodes the
/// signatures of the functions it calls, scattered over the file. `None` when it is missing or of another length.
fn map_signatures(path: &std::path::Path, len: u64) -> Result<Option<&'static [u8]>, Error> {
    use std::os::fd::AsRawFd;
    let file = match std::fs::File::open(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        other => other?,
    };
    if file.metadata()?.len() != len || len == 0 { return Ok(None); }
    let size = usize::try_from(len).map_err(|_| Error::Format("signatures file too large".into()))?;
    // SAFETY: the file is named by its content and replaced only by rename; the mapping lives for the process.
    let at = unsafe { libc::mmap(std::ptr::null_mut(), size, libc::PROT_READ, libc::MAP_PRIVATE, file.as_raw_fd(), 0) };
    if at == libc::MAP_FAILED { return Err(io::Error::last_os_error().into()); }
    if unsafe { libc::madvise(at, size, libc::MADV_RANDOM) } != 0 { return Err(io::Error::last_os_error().into()); }
    Ok(Some(unsafe { std::slice::from_raw_parts(at as *const u8, size) }))
}
