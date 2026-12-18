//! Partial artifacts, the leap cache's base tier: an artifact whose file ends at its first theorem-proof node
//! ([`cut`]). The artifact format puts the Constants section's proof nodes, the Kernel section and the ColdEntries
//! section last (`artifact::FILE_ORDER`), so the prefix holds everything an importing build reads but theorem proofs,
//! the kernel's declarations and cold entries; the rest, the artifact's deferred suffix, is a frame of the archive's
//! deferred pack on the server. A partial artifact lies at its place in the user's store with its record beside the
//! store (`partial/HASH.json`, [`Record`]), which `leap cache get` writes from the archive, whose SHA-256 the server's
//! `.sha256` names: the record binds the artifact, its cut and the digests of its prefix and suffix. A reader of a
//! deferred part completes the artifact first ([`complete`]): the suffix fetched and checked against the record, the
//! whole file checked against the artifact's hash, and renamed over the partial file as a new inode, so that what a
//! reader mapped of the partial file stays as it was.
use crate::artifact::{Artifact, Hash, Section};
use std::path::{Path, PathBuf};

/// Where an artifact's deferred suffix is: `len` bytes from `offset` of a frame of the deferred pack at `url`, the frame
/// `frame` bytes of the pack from `frame_at` (an independent zstd frame).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Deferred {
    pub url: String,
    pub frame_at: u64,
    pub frame: u64,
    pub offset: u64,
    pub len: u64,
}

/// A partial artifact's record: its cut, the BLAKE3 of its prefix and of its suffix, and where the suffix is.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Record {
    pub cut: u64,
    pub prefix: String,
    pub suffix: String,
    pub deferred: Deferred,
}

/// Why an artifact could not be completed: no verdict on the Lean input, a cache failure the build reports as such.
#[derive(Debug)]
pub(crate) struct CacheError {
    pub artifact: Hash,
    pub cause: String,
}

impl std::fmt::Display for CacheError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the leap cache: artifact {} is not complete here and could not be completed: {}; \
                   `leap cache get --full` downloads every artifact whole", crate::artifact::hex(&self.artifact), self.cause)
    }
}

/// Check `bytes`, the prefix of the partial artifact `hash` its record names ([`crate::artifact::Artifact::check_prefix`]).
pub(crate) fn check_prefix(bytes: &[u8], hash: &Hash, record: &Record) -> Result<(), String> {
    if blake3::hash(bytes).to_hex().as_str() != record.prefix { return Err("not the prefix its record names".into()); }
    let cut = usize::try_from(record.cut).map_err(|_| "a cut past memory")?;
    Artifact::check_prefix(bytes, hash, cut, super::const_section::ConstSectionLayout::proof_nodes_at)
}

/// Where the artifact `a`'s deferred suffix begins: its Constants section's first theorem-proof node, which the Kernel
/// and ColdEntries sections follow to the end of the file.
pub(crate) fn cut(a: &Artifact) -> Result<usize, String> {
    let (at, len, _) = a.place(Section::Constants)?;
    let proofs = super::const_section::ConstSectionLayout::proof_nodes_at(a.section_lazy(Section::Constants)?, len)?;
    assert!(proofs <= len, "proof nodes within the Constants section");
    Ok(at + proofs)
}

/// The directory of partial artifacts' records in the user's cache `cache`.
pub(crate) fn records(cache: &Path) -> PathBuf {
    cache.join("partial")
}

/// The record of the partial artifact `hash` in the user's cache `cache`: none for an artifact that is complete or absent.
pub(crate) fn record(cache: &Path, hash: &Hash) -> Option<Record> {
    let path = records(cache).join(format!("{}.json", crate::artifact::hex(hash)));
    let bytes = std::fs::read(&path).ok()?;
    Some(serde_json::from_slice(&bytes).unwrap_or_else(|e| panic!("{}: {e}", path.display())))
}

/// Write `record`, the record of the partial artifact `hash`, into the user's cache `cache`, replacing it by rename.
pub(crate) fn write(cache: &Path, hash: &Hash, record: &Record) -> Result<(), String> {
    let dir = records(cache);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let path = dir.join(format!("{}.json", crate::artifact::hex(hash)));
    let temp = dir.join(format!(".{}.{}", crate::artifact::hex(hash), std::process::id()));
    std::fs::write(&temp, serde_json::to_vec(record).expect("a record")).map_err(|e| format!("{}: {e}", temp.display()))?;
    std::fs::rename(&temp, &path).map_err(|e| format!("{}: {e}", path.display()))
}

/// The bytes `at..at + len` of `url`, by an HTTP range request.
fn fetch_range(url: &str, at: u64, len: u64) -> Result<Vec<u8>, String> {
    let mut curl = std::process::Command::new("curl");
    curl.args(["--silent", "--show-error", "--location", "--fail", "--retry", "2", "--range"])
        .arg(format!("{at}-{}", at + len - 1))
        .arg(url);
    leap_sys::process::die_with_parent_cmd(&mut curl);
    let out = curl.output().map_err(|e| format!("curl: {e}"))?;
    if !out.status.success() {
        return Err(format!("{url}: {} ({})", String::from_utf8_lossy(&out.stderr).trim(), out.status));
    }
    if out.stdout.len() as u64 != len {
        return Err(format!("{url}: {} bytes for the range of {len}", out.stdout.len()));
    }
    Ok(out.stdout)
}

/// The artifact `hash` in the user's cache `cache` complete at its place in the store: as it is when complete, else its
/// deferred suffix fetched, checked and joined to its prefix, the whole checked against `hash` and renamed over the
/// partial file. Its path.
pub(crate) fn complete(cache: &Path, hash: &Hash) -> Result<PathBuf, CacheError> {
    let fail = |cause: String| CacheError { artifact: *hash, cause };
    let store = cache.join("artifacts");
    let path = crate::artifact::path(&store, hash);
    let records = records(cache);
    std::fs::create_dir_all(&records).map_err(|e| fail(format!("{}: {e}", records.display())))?;
    // One completion of an artifact at a time; a second waits and finds it complete.
    let lock = records.join(format!("{}.lock", crate::artifact::hex(hash)));
    let _lock = super::cache::lock_path(&lock, libc::LOCK_EX).map_err(|e| fail(format!("{}: {e}", lock.display())))?;
    let Some(record) = record(cache, hash) else { return Ok(path) };
    let record_path = records.join(format!("{}.json", crate::artifact::hex(hash)));
    let prefix = std::fs::read(&path).map_err(|e| fail(format!("{}: {e}", path.display())))?;
    if prefix.len() as u64 != record.cut {
        // A completion that renamed the whole file and ended before it removed the record.
        Artifact::map(&path, hash).and_then(|a| a.verify()).map_err(|e| fail(format!("neither the partial artifact its record names nor complete: {e}")))?;
        std::fs::remove_file(&record_path).map_err(|e| fail(format!("{}: {e}", record_path.display())))?;
        return Ok(path);
    }
    if blake3::hash(&prefix).to_hex().as_str() != record.prefix {
        return Err(fail(format!("{}: not the partial artifact its record names", path.display())));
    }
    let d = &record.deferred;
    let frame = fetch_range(&d.url, d.frame_at, d.frame).map_err(&fail)?;
    let mut decoder = zstd::stream::read::Decoder::new(&frame[..]).map_err(|e| fail(format!("{}: {e}", d.url)))?;
    decoder.window_log_max(super::dependency_cache::WINDOW_LOG).map_err(|e| fail(format!("{}: {e}", d.url)))?;
    let mut bytes = Vec::new();
    std::io::Read::read_to_end(&mut decoder, &mut bytes).map_err(|e| fail(format!("{}: a frame of the deferred pack: {e}", d.url)))?;
    let suffix = usize::try_from(d.offset).ok().zip(usize::try_from(d.len).ok())
        .and_then(|(at, len)| bytes.get(at..at.checked_add(len)?))
        .ok_or_else(|| fail(format!("{}: the frame holds no bytes {}..+{}", d.url, d.offset, d.len)))?;
    if blake3::hash(suffix).to_hex().as_str() != record.suffix {
        return Err(fail(format!("{}: the deferred suffix is not the one its record names", d.url)));
    }
    let temp = store.join(format!(".complete-{}-{}", crate::artifact::hex(hash), std::process::id()));
    let written = (|| {
        let mut file = std::fs::File::create(&temp)?;
        std::io::Write::write_all(&mut file, &prefix)?;
        std::io::Write::write_all(&mut file, suffix)?;
        file.sync_all()
    })();
    written.map_err(|e| fail(format!("{}: {e}", temp.display())))?;
    let checked = Artifact::map(&temp, hash).and_then(|a| a.verify());
    if let Err(e) = checked {
        let _ = std::fs::remove_file(&temp);
        return Err(fail(e));
    }
    std::fs::rename(&temp, &path).map_err(|e| fail(format!("{}: {e}", path.display())))?;
    std::fs::remove_file(&record_path).map_err(|e| fail(format!("{}: {e}", record_path.display())))?;
    Ok(path)
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::env::{Block, Const, Env, Kind, Store};

    /// An artifact whose Constants section has a theorem, so proof nodes end it, with the Records section `records` and
    /// Kernel and ColdEntries sections.
    pub(in crate::build) fn artifact(store: &Path, records: &[u8]) -> Hash {
        let mut st = Store::empty();
        let (name, proof) = (st.names.of("thm"), st.names.of("proof"));
        let c = Const { name, lparams: vec![], ty: st.prop(), unsafe_: false, kind: Kind::Thm { value: st.cnst(proof, &[]).into(), all: Block::Alone } };
        let constants = super::super::const_section::write(&st, &[&c], &Env::new(vec![]));
        let header = crate::artifact::Header { module: "P".into(), origin: crate::artifact::Origin::Built, base: [0; 32], direct: vec![] };
        let cold = vec![4u8; 5000];
        crate::artifact::store(store, &header, &[], &[(Section::Constants, &constants), (Section::Records, records),
            (Section::Kernel, b"kernel"), (Section::ColdEntries, &cold)]).unwrap()
    }

    /// A partial artifact's prefix checks against its hash and cut; a prefix with another cut or another byte does not;
    /// completion joins the suffix its record names, served, and refuses a suffix that is not it.
    #[test]
    fn a_prefix_checks_and_completes() {
        let root = std::env::temp_dir().join(format!("leap-partial-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = root.join("cache");
        let store = cache.join("artifacts");
        let hash = artifact(&store, b"records");
        let path = crate::artifact::path(&store, &hash);
        let whole = std::fs::read(&path).unwrap();
        let at = cut(&Artifact::map(&path, &hash).unwrap()).unwrap();
        assert!(at < whole.len());
        let (prefix, suffix) = whole.split_at(at);
        let proof_at = super::super::const_section::ConstSectionLayout::proof_nodes_at;
        Artifact::check_prefix(prefix, &hash, at, proof_at).unwrap();
        assert!(Artifact::check_prefix(&whole[..at - 20], &hash, at - 20, proof_at).is_err());
        assert!(Artifact::check_prefix(&whole[..at + 20], &hash, at + 20, proof_at).is_err());
        let mut other = prefix.to_vec();
        let records_at = Artifact::map(&path, &hash).unwrap().place(Section::Records).unwrap().0;
        other[records_at] ^= 1;
        assert!(Artifact::check_prefix(&other, &hash, at, proof_at).is_err());
        // The deferred pack: a frame holding another artifact's suffix, then this one's.
        let served = root.join("served");
        std::fs::create_dir_all(&served).unwrap();
        let frame_bytes = [&[9u8; 100][..], suffix].concat();
        let frame = zstd::encode_all(&frame_bytes[..], 3).unwrap();
        std::fs::write(served.join("pack"), [&[0u8; 7][..], &frame].concat()).unwrap();
        let url = format!("{}/pack", super::super::dependency_cache::tests::serve(served.clone()));
        let record = |suffix_digest: String| Record {
            cut: at as u64, prefix: blake3::hash(prefix).to_hex().to_string(), suffix: suffix_digest,
            deferred: Deferred { url: url.clone(), frame_at: 7, frame: frame.len() as u64, offset: 100, len: suffix.len() as u64 },
        };
        let write_record = |r: &Record| {
            std::fs::create_dir_all(records(&cache)).unwrap();
            std::fs::write(records(&cache).join(format!("{}.json", crate::artifact::hex(&hash))), serde_json::to_vec(r).unwrap()).unwrap();
        };
        let partial = || std::fs::write(&path, prefix).unwrap();
        // A suffix that is not the record's: the artifact stays partial.
        partial();
        write_record(&record(blake3::hash(b"other").to_hex().to_string()));
        assert!(complete(&cache, &hash).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), prefix);
        // The record's suffix: complete, the record gone.
        write_record(&record(blake3::hash(suffix).to_hex().to_string()));
        check_prefix(prefix, &hash, &self::record(&cache, &hash).unwrap()).unwrap();
        assert_eq!(complete(&cache, &hash).unwrap(), path);
        assert_eq!(std::fs::read(&path).unwrap(), whole);
        assert!(self::record(&cache, &hash).is_none());
        assert_eq!(complete(&cache, &hash).unwrap(), path);
        // A record left by a completion that ended after its rename: the whole file stands, the record goes.
        write_record(&record(blake3::hash(suffix).to_hex().to_string()));
        assert_eq!(complete(&cache, &hash).unwrap(), path);
        assert!(self::record(&cache, &hash).is_none());
        let _ = std::fs::remove_dir_all(&root);
    }
}
