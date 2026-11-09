//! The gate's environment snapshot: the trusted environment read from an export, written by the
//! first gate run on it and loaded by later runs instead of reading the export again. A snapshot is the reader's state
//! exactly (terms, hash-consing tables, universes, names, declarations, export indices); value
//! stores, which only cache evaluation, start empty. A snapshot is valid for the kernel and gate
//! sources it was written with (`GATE_SNAPSHOT_VERSION`, in its name) and the export's length and
//! modification time.
use crate::expr_ast::{Node, UniverseArgs};
use crate::level_ast::Univ;
use crate::term::Meta;
use num_bigint::BigUint;
use rustc_hash::FxHashMap;
use std::hash::Hash;
use std::io::{BufWriter, Write};
use std::sync::Arc;
use crate::storage::{Base, Map, StableHash};

impl<T: Snap> Snap for Base<T> {
    fn put(&self, w: &mut W) {
        self.len().put(w);
        // Gate snapshots contain ordinary frozen storage, so the bulk codec
        // applies to the entire prefix.
        let values = self.contiguous();
        assert_eq!(values.len(), self.len(), "gate snapshot of packed storage");
        T::put_slice(values, w);
    }
    fn get(r: &mut Rd) -> Self {
        let mut values = Vec::get(r);
        let mut base = Base::new();
        base.append(&mut values);
        base
    }
}

impl<K: Snap + Eq + Hash + StableHash + Clone, V: Snap> Snap for Map<K, V> {
    fn put(&self, w: &mut W) {
        self.len().put(w);
        for (k, v) in self.iter() {
            k.put(w);
            v.put(w);
        }
    }
    fn get(r: &mut Rd) -> Self {
        let n = usize::get(r);
        let mut map = Map::default();
        for _ in 0..n {
            let key = K::get(r);
            map.insert(key, V::get(r));
        }
        map
    }
}

const MAGIC: &[u8; 8] = b"leapgate";
pub const VERSION: &str = env!("GATE_SNAPSHOT_VERSION");

pub struct W(BufWriter<std::fs::File>);
/// A snapshot decoded from a cursor over a chunk of it, refilled from the file.
pub struct Rd {
    file: std::fs::File,
    data: Vec<u8>,
    pos: usize,
}

const CHUNK: usize = 64 << 20;

/// The export's identity a snapshot is valid for: its length and modification time.
fn export_id(export: &str) -> (u64, u128) {
    let m = std::fs::metadata(export).expect("export");
    let t = m.modified().ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map_or(0, |d| d.as_nanos());
    (m.len(), t)
}

impl W {
    fn create(path: &str, export: &str) -> W {
        let mut w = W(BufWriter::with_capacity(1 << 24, std::fs::File::create(path).expect("create snapshot")));
        w.bytes(MAGIC);
        w.bytes(VERSION.as_bytes());
        export_id(export).put(&mut w);
        w
    }
    pub fn bytes(&mut self, b: &[u8]) {
        self.0.write_all(&(b.len() as u64).to_le_bytes()).expect("write snapshot");
        self.0.write_all(b).expect("write snapshot");
    }
    pub fn raw(&mut self, b: &[u8]) {
        self.0.write_all(b).expect("write snapshot");
    }
    fn finish(mut self) {
        self.0.flush().expect("write snapshot");
    }
}

impl Rd {
    /// Open the snapshot of `export` at `path`, if it is one for this export as it is now.
    fn open(path: &str, export: &str) -> Option<Rd> {
        let file = std::fs::File::open(path).ok()?;
        let mut r = Rd { file, data: Vec::new(), pos: 0 };
        r.fill(16);
        if r.data.len() < 16 || r.bytes() != MAGIC || r.bytes() != VERSION.as_bytes() {
            return None;
        }
        (<(u64, u128)>::get(&mut r) == export_id(export)).then_some(r)
    }
    /// Make at least `n` bytes available at the cursor (fewer only at the end of the file).
    #[cold]
    fn fill(&mut self, n: usize) {
        use std::io::Read;
        self.data.drain(..self.pos);
        self.pos = 0;
        let want = n.max(CHUNK);
        while self.data.len() < want {
            let old = self.data.len();
            self.data.resize(want, 0);
            let got = self.file.read(&mut self.data[old..]).expect("read snapshot");
            self.data.truncate(old + got);
            if got == 0 {
                break;
            }
        }
    }
    pub fn bytes(&mut self) -> Vec<u8> {
        let n = u64::get(self) as usize;
        if self.pos + n > self.data.len() {
            self.fill(n);
        }
        let v = self.data[self.pos..self.pos + n].to_vec();
        self.pos += n;
        v
    }
    #[inline(always)]
    pub fn raw<const N: usize>(&mut self) -> [u8; N] {
        if self.pos + N > self.data.len() {
            self.fill(N);
        }
        let b: [u8; N] = self.data[self.pos..self.pos + N].try_into().expect("snapshot truncated");
        self.pos += N;
        b
    }
}

/// A value the snapshot holds. Sequences go through `put_slice`/`get_vec`, which a type with a
/// fixed-size encoding overrides to decode in bulk.
pub trait Snap: Sized {
    fn put(&self, w: &mut W);
    fn get(r: &mut Rd) -> Self;
    fn put_slice(xs: &[Self], w: &mut W) {
        for x in xs {
            x.put(w);
        }
    }
    fn get_vec(r: &mut Rd, n: usize) -> Vec<Self> {
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(Self::get(r));
        }
        v
    }
}

impl Rd {
    /// Decode `n` records of `size` bytes each with `f`, chunk by chunk.
    fn records<T>(&mut self, n: usize, size: usize, mut f: impl FnMut(&[u8]) -> T) -> Vec<T> {
        let mut v = Vec::with_capacity(n);
        while v.len() < n {
            let left = n - v.len();
            if self.data.len() - self.pos < size {
                self.fill(size * left.min(CHUNK / size));
            }
            let k = ((self.data.len() - self.pos) / size).min(left);
            assert!(k > 0, "snapshot truncated");
            for rec in self.data[self.pos..self.pos + k * size].chunks_exact(size) {
                v.push(f(rec));
            }
            self.pos += k * size;
        }
        v
    }
}

fn le32(b: &[u8]) -> u32 {
    u32::from_le_bytes(b[..4].try_into().unwrap())
}
fn le64(b: &[u8]) -> u64 {
    u64::from_le_bytes(b[..8].try_into().unwrap())
}

macro_rules! ints {
    ($($t:ty),*) => {$(
        impl Snap for $t {
            fn put(&self, w: &mut W) { w.raw(&self.to_le_bytes()) }
            #[inline(always)]
            fn get(r: &mut Rd) -> Self { <$t>::from_le_bytes(r.raw()) }
        }
    )*};
}
ints!(u8, u64, u128);

impl Snap for u32 {
    fn put(&self, w: &mut W) {
        w.raw(&self.to_le_bytes())
    }
    #[inline(always)]
    fn get(r: &mut Rd) -> Self {
        u32::from_le_bytes(r.raw())
    }
    fn get_vec(r: &mut Rd, n: usize) -> Vec<Self> {
        r.records(n, 4, le32)
    }
}

impl Snap for usize {
    fn put(&self, w: &mut W) {
        (*self as u64).put(w)
    }
    fn get(r: &mut Rd) -> Self {
        u64::get(r) as usize
    }
}
impl Snap for bool {
    fn put(&self, w: &mut W) {
        (*self as u8).put(w)
    }
    fn get(r: &mut Rd) -> Self {
        u8::get(r) != 0
    }
}
impl<A: Snap, B: Snap> Snap for (A, B) {
    fn put(&self, w: &mut W) {
        self.0.put(w);
        self.1.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        let a = A::get(r);
        (a, B::get(r))
    }
}
impl<A: Snap, B: Snap, C: Snap> Snap for (A, B, C) {
    fn put(&self, w: &mut W) {
        self.0.put(w);
        self.1.put(w);
        self.2.put(w);
    }
    fn get(r: &mut Rd) -> Self {
        let a = A::get(r);
        let b = B::get(r);
        (a, b, C::get(r))
    }
}
impl<T: Snap> Snap for Vec<T> {
    fn put(&self, w: &mut W) {
        self.len().put(w);
        T::put_slice(self, w);
    }
    fn get(r: &mut Rd) -> Self {
        let n = usize::get(r);
        T::get_vec(r, n)
    }
}
impl<T: Snap> Snap for Option<T> {
    fn put(&self, w: &mut W) {
        match self {
            None => false.put(w),
            Some(x) => {
                true.put(w);
                x.put(w);
            }
        }
    }
    fn get(r: &mut Rd) -> Self {
        if bool::get(r) { Some(T::get(r)) } else { None }
    }
}
impl<T: Snap> Snap for Arc<T> {
    fn put(&self, w: &mut W) {
        (**self).put(w)
    }
    fn get(r: &mut Rd) -> Self {
        Arc::new(T::get(r))
    }
}
impl<T: Snap> Snap for Box<T> {
    fn put(&self, w: &mut W) {
        (**self).put(w)
    }
    fn get(r: &mut Rd) -> Self {
        Box::new(T::get(r))
    }
}
impl Snap for Arc<str> {
    fn put(&self, w: &mut W) {
        w.bytes(self.as_bytes())
    }
    fn get(r: &mut Rd) -> Self {
        Arc::from(String::from_utf8(r.bytes()).expect("snapshot string"))
    }
}
impl Snap for String {
    fn put(&self, w: &mut W) {
        w.bytes(self.as_bytes())
    }
    fn get(r: &mut Rd) -> Self {
        String::from_utf8(r.bytes()).expect("snapshot string")
    }
}
impl Snap for BigUint {
    fn put(&self, w: &mut W) {
        w.bytes(&self.to_bytes_le())
    }
    fn get(r: &mut Rd) -> Self {
        BigUint::from_bytes_le(&r.bytes())
    }
}
/// A map, entry by entry in its iteration order.
impl<K: Snap + Eq + Hash, V: Snap> Snap for FxHashMap<K, V> {
    fn put(&self, w: &mut W) {
        self.len().put(w);
        for (k, v) in self {
            k.put(w);
            v.put(w);
        }
    }
    fn get(r: &mut Rd) -> Self {
        let n = usize::get(r);
        let mut m = FxHashMap::with_capacity_and_hasher(n, Default::default());
        for _ in 0..n {
            let k = K::get(r);
            m.insert(k, V::get(r));
        }
        m
    }
}

impl Snap for UniverseArgs {
    fn put(&self, w: &mut W) {
        self.as_slice().to_vec().put(w)
    }
    fn get(r: &mut Rd) -> Self {
        UniverseArgs::new(Vec::get(r))
    }
}
/// A node as a 13-byte record (tag and three numbers); universe arguments, big numbers and strings
/// follow all the records, in order.
impl Snap for Node {
    fn put(&self, w: &mut W) {
        Node::put_slice(std::slice::from_ref(self), w)
    }
    fn get(r: &mut Rd) -> Self {
        Node::get_vec(r, 1).pop().unwrap()
    }
    fn put_slice(xs: &[Self], w: &mut W) {
        for x in xs {
            let (t, a, b, c) = match x {
                Node::Bound(a) => (0u8, *a, 0, 0),
                Node::Free(a) => (1, *a, 0, 0),
                Node::Sort(a) => (2, *a, 0, 0),
                Node::Const(a, us) => (3, *a, us.as_slice().len() as u32, 0),
                Node::App(a, b) => (4, *a, *b, 0),
                Node::Lam(a, b) => (5, *a, *b, 0),
                Node::Pi(a, b) => (6, *a, *b, 0),
                Node::Let(a, b, c) => (7, *a, *b, *c),
                Node::Proj(a, b, c) => (8, *a, *b, *c),
                Node::Nat(_) => (9, 0, 0, 0),
                Node::Str(_) => (10, 0, 0, 0),
            };
            w.raw(&[t]);
            w.raw(&a.to_le_bytes());
            w.raw(&b.to_le_bytes());
            w.raw(&c.to_le_bytes());
        }
        for x in xs {
            match x {
                Node::Const(_, us) => {
                    for u in us.as_slice() {
                        u.put(w);
                    }
                }
                Node::Nat(n) => n.put(w),
                Node::Str(s) => s.put(w),
                _ => {}
            }
        }
    }
    fn get_vec(r: &mut Rd, n: usize) -> Vec<Self> {
        let recs = r.records(n, 13, |b| (b[0], le32(&b[1..]), le32(&b[5..]), le32(&b[9..])));
        let mut v = Vec::with_capacity(n);
        for (t, a, b, c) in recs {
            v.push(match t {
                0 => Node::Bound(a),
                1 => Node::Free(a),
                2 => Node::Sort(a),
                3 => Node::Const(a, UniverseArgs::new(if b == 0 { Vec::new() } else { (0..b).map(|_| u32::get(r)).collect() })),
                4 => Node::App(a, b),
                5 => Node::Lam(a, b),
                6 => Node::Pi(a, b),
                7 => Node::Let(a, b, c),
                8 => Node::Proj(a, b, c),
                9 => Node::Nat(Arc::get(r)),
                10 => Node::Str(Arc::get(r)),
                t => panic!("snapshot: node tag {t}"),
            });
        }
        v
    }
}
/// Metadata as a 21-byte record.
impl Snap for Meta {
    fn put(&self, w: &mut W) {
        Meta::put_slice(std::slice::from_ref(self), w)
    }
    fn get(r: &mut Rd) -> Self {
        Meta::get_vec(r, 1).pop().unwrap()
    }
    fn put_slice(xs: &[Self], w: &mut W) {
        for m in xs {
            w.raw(&m.loose.to_le_bytes());
            w.raw(&m.mask.to_le_bytes());
            w.raw(&m.free.to_le_bytes());
            w.raw(&[m.polymorphic as u8]);
        }
    }
    fn get_vec(r: &mut Rd, n: usize) -> Vec<Self> {
        r.records(n, 21, |b| Meta { loose: le64(b), mask: le64(&b[8..]), free: le32(&b[16..]), polymorphic: b[20] != 0 })
    }
}

impl Snap for Univ {
    fn put(&self, w: &mut W) {
        match self {
            Univ::Zero => 0u8.put(w),
            Univ::Param(a) => (1u8, *a).put(w),
            Univ::Succ(a) => (2u8, *a).put(w),
            Univ::Max(a, b) => (3u8, *a, *b).put(w),
            Univ::IMax(a, b) => (4u8, *a, *b).put(w),
        }
    }
    fn get(r: &mut Rd) -> Self {
        match u8::get(r) {
            0 => Univ::Zero,
            1 => Univ::Param(u32::get(r)),
            2 => Univ::Succ(u32::get(r)),
            3 => {
                let (a, b) = <(u32, u32)>::get(r);
                Univ::Max(a, b)
            }
            4 => {
                let (a, b) = <(u32, u32)>::get(r);
                Univ::IMax(a, b)
            }
            t => panic!("snapshot: level tag {t}"),
        }
    }
}
impl Snap for crate::ingest::Index {
    fn put(&self, w: &mut W) {
        match self {
            crate::ingest::Index::Small(n) => (0u8, *n).put(w),
            crate::ingest::Index::Big(b) => {
                1u8.put(w);
                b.put(w);
            }
        }
    }
    fn get(r: &mut Rd) -> Self {
        match u8::get(r) {
            0 => crate::ingest::Index::Small(u64::get(r)),
            _ => crate::ingest::Index::Big(Box::get(r)),
        }
    }
}

/// The trusted environment of `export`: loaded from its snapshot `EXPORT.<VERSION>.gatesnap` when
/// that is current, otherwise read from the export and snapshotted (older snapshots of it removed).
pub fn environment(export: &str, threads: std::num::NonZeroUsize) -> Result<crate::parse::Input, String> {
    let path = format!("{export}.{VERSION}.gatesnap");
    if let Some(mut r) = Rd::open(&path, export) {
        return Ok(crate::parse::Input::get_snapshot(&mut r, threads));
    }
    let mut input = crate::parse::Input::new(threads);
    let f = std::fs::File::open(export).map_err(|e| format!("export {export}: {e}"))?;
    let size = f.metadata().ok().map(|m| m.len());
    input.read_trusted(std::io::BufReader::with_capacity(1 << 22, f), size).map_err(|e| format!("export rejected: {e}"))?;
    let tmp = format!("{path}.{}.tmp", std::process::id());
    let mut w = W::create(&tmp, export);
    input.put_snapshot(&mut w);
    w.finish();
    std::fs::rename(&tmp, &path).map_err(|e| format!("snapshot {path}: {e}"))?;
    let dir = std::path::Path::new(export).parent().map_or(std::path::PathBuf::from("."), |d| d.to_path_buf());
    let stem = std::path::Path::new(export).file_name().unwrap().to_string_lossy().to_string();
    for e in std::fs::read_dir(&dir).map_err(|e| e.to_string())?.flatten() {
        let n = e.file_name().to_string_lossy().to_string();
        if n != std::path::Path::new(&path).file_name().unwrap().to_string_lossy() && n.starts_with(&format!("{stem}.")) && n.ends_with(".gatesnap") {
            let _ = std::fs::remove_file(e.path());
        }
    }
    Ok(input)
}
