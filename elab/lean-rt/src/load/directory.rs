//! The linked function directory of an immutable import closure. Names and declarations are
//! image-relative addresses. Only a name collision, a function call or a registered override
//! needs the underlying Lean objects on a warm load.
use crate::images::Images;
use crate::interp::{Fun, Host, Kind, Rt};
use crate::ir::Head;
use crate::name::{NameKey, name_eq};
use crate::obj::*;
use crate::region::{Error, Region};
use rustc_hash::{FxBuildHasher, FxHashMap};
use serde::{Deserialize, Serialize};
use std::hash::BuildHasher;
use std::io::{self, Write};
use std::path::PathBuf;

#[derive(Default, Serialize, Deserialize)]
pub(crate) struct FunctionIndex {
    slots: Vec<u32>,
    id_mask: u32,
}

impl FunctionIndex {
    fn new<H: Host>(fns: &[Fun<H>]) -> Self {
        let len = u32::try_from(fns.len()).expect("IR function count");
        let id_mask = u32::MAX >> len.leading_zeros().min(31);
        let capacity = (fns.len() + fns.len() / 2 + 1).next_power_of_two();
        let mut slots = vec![0; capacity];
        for (id, fun) in fns.iter().enumerate() {
            let hash = FxBuildHasher.hash_one(NameKey(fun.name));
            let mut i = hash as usize & (capacity - 1);
            while slots[i] != 0 { i = (i + 1) & (capacity - 1); }
            slots[i] = (id as u32 + 1) | ((hash >> 32) as u32 & !id_mask);
        }
        Self { slots, id_mask }
    }

    #[inline]
    pub(crate) fn find<H: Host>(&self, name: O, fns: &[Fun<H>]) -> Option<u32> {
        if self.slots.is_empty() { return None; }
        let hash = FxBuildHasher.hash_one(NameKey(name));
        let mask = self.slots.len() - 1;
        let mut i = hash as usize & mask;
        let fingerprint = (hash >> 32) as u32 & !self.id_mask;
        loop {
            let word = self.slots[i];
            if word == 0 { return None; }
            if word & !self.id_mask == fingerprint {
                let id = (word & self.id_mask) - 1;
                if unsafe { name_eq(name, fns[id as usize].name) } { return Some(id); }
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
        let ordered: Vec<_> = images.modules.iter().flat_map(|m| [m.ir_sig.unwrap_or(m.ir), m.ir]).collect();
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

#[derive(Serialize, Deserialize)]
struct Row { name: Location, declaration: Location, binding: Binding }

#[derive(Serialize, Deserialize)]
struct Directory {
    rows: Vec<Row>,
    names: FunctionIndex,
    inits: FxHashMap<u32, u32>,
    init_order: Vec<u32>,
    reduced: FxHashMap<u32, u32>,
}

pub(super) struct Cache { path: PathBuf, key: blake3::Hash }

impl Cache {
    pub(super) fn new<H: Host>(rt: &Rt<H>, images: &Images) -> Option<Self> {
        if !rt.fns.is_empty() { return None; }
        let (path, identity) = images.registration_cache.as_ref()?;
        let mut h = blake3::Hasher::new();
        h.update(identity.as_bytes());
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
        let regions = Regions::new(im);
        let n = dir.rows.len();
        let valid = |id: &u32| (*id as usize) < n;
        if !dir.names.slots.len().is_power_of_two() || dir.names.slots.len() <= n
            || !dir.names.slots.contains(&0)
            || dir.init_order.iter().any(|id| !valid(id))
            || dir.inits.iter().chain(&dir.reduced).any(|(a, b)| !valid(a) || !valid(b))
            || dir.names.slots.iter().any(|&word| word != 0 && !(1..=n).contains(&((word & dir.names.id_mask) as usize)))
        { return Ok(false); }
        // Validate the complete directory before changing the interpreter.
        let resolve = |row: Row| {
            if matches!(&row.binding, Binding::Alias(g) | Binding::Expand(g) if !valid(g)) { return None; }
            let source = regions.resolve(&row.declaration)?;
            if is_scalar(source) { return None; }
            Some((regions.resolve(&row.name)?, source, row.binding))
        };
        let Some(rows) = dir.rows.into_iter().map(resolve).collect::<Option<Vec<_>>>() else { return Ok(false) };
        rt.fns.reserve_exact(n);
        for (name, source, binding) in rows {
            let (kind, host) = match binding {
                Binding::Ir => (Kind::Ir, false),
                Binding::Missing => (Kind::Missing, false),
                Binding::Alias(g) => (Kind::Alias(g), false),
                Binding::Expand(g) => (Kind::Expand(g), false),
                Binding::Registered => rt.registered_kind(name),
            };
            // These immutable mappings outlive the interpreter.
            rt.install_head(name, Some(unsafe { Head::from_image(source) }), kind, host);
        }
        rt.imported_names = dir.names;
        rt.inits = dir.inits;
        rt.init_order = dir.init_order;
        rt.reduced_original = dir.reduced;
        Ok(true)
    }

    pub(super) fn save<H: Host>(&self, rt: &Rt<H>, im: &Images) -> Result<(), Error> {
        let regions = Regions::new(im);
        let row = |f: &Fun<H>| {
            let binding = match f.kind {
                Kind::Ir => Binding::Ir, Kind::Missing => Binding::Missing, Kind::Prim(..) => Binding::Registered,
                Kind::Alias(g) => Binding::Alias(g), Kind::Expand(g) => Binding::Expand(g),
            };
            Some(Row { name: regions.locate(f.name)?, declaration: regions.locate(f.head.as_ref()?.source())?, binding })
        };
        let Some(rows) = rt.fns.iter().map(row).collect() else {
            return Err(Error::Format("imported IR function outside its compacted images".into()));
        };
        let dir = Directory { rows, names: FunctionIndex::new(&rt.fns), inits: rt.inits.clone(),
            init_order: rt.init_order.clone(), reduced: rt.reduced_original.clone() };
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
        if let Err(e) = write() {
            let _ = std::fs::remove_file(tmp);
            return Err(e.into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::{NoHost, Rt};
    use crate::images::mk_name;
    use crate::name::name_hash;

    #[test]
    fn colliding_image_names_keep_distinct_ids_after_linking_dynamic_functions() {
        let a = mk_name("Cache.first");
        let b = mk_name("Cache.second");
        unsafe { *ctor_scalar(b, 2, 0).cast::<u64>() = name_hash(a); }
        let mut rt = Rt::new(NoHost);
        let first = rt.fun_id(a);
        let second = rt.fun_id(b);
        assert_ne!(first, second);
        let mut linked = Rt::new(NoHost);
        for name in [a, b] { linked.install_head(name, None, Kind::Ir, false); }
        linked.imported_names = FunctionIndex::new(&rt.fns);
        assert_eq!(linked.fun_id(a), first);
        assert_eq!(linked.fun_id(b), second);
        let c = mk_name("Cache.third");
        assert_eq!(linked.fun_id(c), 2);
        assert_eq!(linked.find(c), Some(2));
        drop(linked);
        drop(rt);
        for name in [a, b, c] { dec(name); }
    }
}
