//! The user's cache of module artifacts across `leap build`s (ideas/leap-build.md, "Caching by content"):
//! `~/.cache/leap/artifacts/`, a store as a build's is (files named by their artifact hash), and `~/.cache/leap/index/`,
//! one file per module key, which names the artifact built for the key, the module's messages, which a build that takes
//! the artifact reports again, and the files its elaboration read (`include_str` and the like) with their BLAKE3, which
//! a lookup checks: the artifact is the key's only while they are unchanged. A module's key is BLAKE3 over the artifact
//! toolchain identity, the checker revision, the identity of the dependency set it is built over (its artifact's header names it), the
//! module's name, its source, its Lake settings (all its effective options) and its direct imports' artifact hashes in
//! header order.
//! Artifacts and entries are written once, by rename, so concurrent builds need no lock.
use crate::artifact::Hash;
use std::path::{Path, PathBuf};

pub(crate) struct UserCache {
    store: PathBuf,
    index: PathBuf,
}

/// What the cache has for a module's key.
pub(crate) struct Entry {
    pub(crate) artifact: Hash,
    /// The module's messages, as its build wrote them (`M.messages`).
    pub(crate) messages: String,
}

impl UserCache {
    pub(crate) fn open() -> UserCache {
        let root = crate::elab::lean_meta::cache_dir();
        let (store, index) = (root.join("artifacts"), root.join("index"));
        for dir in [&store, &index] {
            std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
        }
        UserCache { store, index }
    }

    /// The key of module `module`, built over the dependency set `base` (its identity), with source `source`, Lake
    /// settings `settings` and direct imports' artifacts `imports`.
    pub(crate) fn key(base: &Hash, module: &str, source: &[u8], settings: &str, imports: &[Hash]) -> Hash {
        let mut h = blake3::Hasher::new_derive_key("leap module cache v2");
        h.update(&crate::artifact::toolchain());
        h.update(base);
        for part in [module.as_bytes(), source, settings.as_bytes()] {
            h.update(&(part.len() as u64).to_le_bytes());
            h.update(part);
        }
        for import in imports {
            h.update(import);
        }
        *h.finalize().as_bytes()
    }

    /// The store, where each artifact is the file its hash names.
    pub(crate) fn store(&self) -> &Path {
        &self.store
    }

    /// The entry of `key`, when the store has its artifact and the files the module read are unchanged.
    pub(crate) fn lookup(&self, key: &Hash) -> Option<Entry> {
        let path = self.index.join(crate::artifact::hex(key));
        let text = match std::fs::read_to_string(&path) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
            Err(e) => panic!("{}: {e}", path.display()),
        };
        let entry: serde_json::Value = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let artifact = crate::artifact::of_hex(entry["artifact"].as_str().expect("an index entry's artifact"))
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        // An artifact the store no longer has (pruned) leaves the module to build.
        let stored = crate::artifact::path(&self.store, &artifact);
        if !stored.is_file() { return None; }
        for read in entry["reads"].as_array().expect("an index entry's reads") {
            let [file, hash] = [0, 1].map(|i| read[i].as_str().expect("a read file and its hash"));
            if std::fs::read(file).map_or(true, |bytes| blake3::hash(&bytes).to_hex().as_str() != hash) { return None; }
        }
        Some(Entry { artifact, messages: entry["messages"].as_str().expect("an index entry's messages").to_owned() })
    }

    /// The store's artifact `artifact` in the build's store `build` as well.
    pub(crate) fn fetch(&self, artifact: &Hash, build: &Path) {
        link(&crate::artifact::path(&self.store, artifact), &crate::artifact::path(build, artifact));
    }

    /// Record the artifact `artifact` of the build's store `build` as `key`'s, with the module's messages `messages` and
    /// the files `reads` its elaboration read.
    pub(super) fn record(&self, key: &Hash, artifact: &Hash, messages: &str, reads: &[PathBuf], build: &Path) {
        link(&crate::artifact::path(build, artifact), &crate::artifact::path(&self.store, artifact));
        let path = self.index.join(crate::artifact::hex(key));
        let staging = path.with_extension(format!("{}.tmp", std::process::id()));
        let reads: Vec<[String; 2]> = reads.iter().filter_map(|file| {
            let bytes = std::fs::read(file).ok()?;
            Some([file.display().to_string(), blake3::hash(&bytes).to_hex().to_string()])
        }).collect();
        let entry = serde_json::json!({"artifact": crate::artifact::hex(artifact), "messages": messages, "reads": reads});
        std::fs::write(&staging, entry.to_string()).unwrap_or_else(|e| panic!("{}: {e}", staging.display()));
        std::fs::rename(&staging, &path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    }
}

/// `to` as a hard link to `from`, or a copy across filesystems, unless it exists; a copy is written beside its place and
/// renamed into it.
fn link(from: &Path, to: &Path) {
    if to.exists() { return; }
    let dir = to.parent().expect("a store's directory");
    std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    match std::fs::hard_link(from, to) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
        Err(e) if e.kind() == std::io::ErrorKind::CrossesDevices => {
            let staging = to.with_extension(format!("{}.tmp", std::process::id()));
            std::fs::copy(from, &staging).unwrap_or_else(|e| panic!("{}: {e}", staging.display()));
            std::fs::rename(&staging, to).unwrap_or_else(|e| panic!("{}: {e}", to.display()));
        }
        Err(e) => panic!("{}: {e}", to.display()),
    }
}
