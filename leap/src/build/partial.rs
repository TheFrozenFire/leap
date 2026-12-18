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

/// Where the artifact `a`'s deferred suffix begins: its Constants section's first theorem-proof node, which the Kernel
/// and ColdEntries sections follow to the end of the file.
pub(crate) fn cut(a: &Artifact) -> Result<usize, String> {
    let (at, len, _) = a.place(Section::Constants)?;
    let proofs = super::const_section::ConstSectionLayout::proof_nodes_at(a.section_lazy(Section::Constants)?)?;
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
