//! The user's cache of module artifacts across `leap build`s (ideas/leap-build.md, "Caching by content"):
//! `~/.cache/leap/artifacts/`, a store as a build's is (files named by their artifact hash), and `~/.cache/leap/index/`,
//! one file per key, which names the artifact built for the key, the module's messages, which a build that takes
//! the artifact reports again, and the files its elaboration read (`include_str` and the like) with their BLAKE3, which
//! a lookup checks: the artifact is the key's only while they are unchanged. A module's key is BLAKE3 over its module key
//! and its direct imports' artifact hashes in header order; the module key is BLAKE3 over the build identity of the binary
//! that elaborates it (`LEAP_BUILD_ID`: its sources, LeapMeta's and the toolchain's, the artifact format among them), the
//! identity of the toolchain's set it is built over (its artifact's header names it, the same whether the build took the
//! rest of its imports from a dependency set or built them), the module's name, its source and its Lake settings (all its
//! effective options). `~/.cache/leap/modules/` has an empty file for each module key the cache has an entry under: a
//! module without one is built whatever its imports' artifacts are.
//! Artifacts and entries are written once, by rename, so concurrent builds need no lock.
use crate::artifact::Hash;
use std::path::{Path, PathBuf};

pub(crate) struct UserCache {
    store: PathBuf,
    index: PathBuf,
    modules: PathBuf,
}

/// What the cache has for a module's key.
pub(crate) struct Entry {
    pub(crate) artifact: Hash,
    /// The module's messages, as its build wrote them (`M.messages`).
    pub(crate) messages: String,
    /// The files its elaboration read, which the lookup found unchanged.
    pub(crate) reads: Vec<PathBuf>,
    /// The stock `.trace`/`.olean*`/`.ir*` files a converted stand-in entry depends on (empty for source builds).
    pub(crate) stock_files: Vec<PathBuf>,
    /// Whether the module's elaboration observed or embedded its source path (scoped per canonical source path).
    pub(crate) path_dependent: bool,
}

impl UserCache {
    pub(crate) fn open() -> UserCache {
        let root = crate::elab::lean_meta::cache_dir();
        let (store, index, modules) = (root.join("artifacts"), root.join("index"), root.join("modules"));
        for dir in [&store, &index, &modules] {
            std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
        }
        UserCache { store, index, modules }
    }

    /// The module key of module `module`, built over the toolchain's set `base` (its identity), with source `source` and
    /// Lake settings `settings`.
    pub(crate) fn module_key(base: &Hash, module: &str, source: &[u8], settings: &str) -> Hash {
        Self::module_key_of(env!("LEAP_BUILD_ID"), base, module, source, settings)
    }

    /// [`UserCache::module_key`] as the binary of build identity `build` computes it.
    fn module_key_of(build: &str, base: &Hash, module: &str, source: &[u8], settings: &str) -> Hash {
        let mut h = blake3::Hasher::new_derive_key("leap module cache v3: module");
        h.update(build.as_bytes());
        h.update(base);
        for part in [module.as_bytes(), source, settings.as_bytes()] {
            h.update(&(part.len() as u64).to_le_bytes());
            h.update(part);
        }
        *h.finalize().as_bytes()
    }

    /// The key of the module of module key `module` with direct imports' artifacts `imports`.
    pub(crate) fn key(module: &Hash, imports: &[Hash]) -> Hash {
        let mut h = blake3::Hasher::new_derive_key("leap module cache v3");
        h.update(module);
        for import in imports {
            h.update(import);
        }
        *h.finalize().as_bytes()
    }

    /// Whether the cache has an entry under a key of module key `module`.
    pub(crate) fn has_module(&self, module: &Hash) -> bool {
        self.modules.join(crate::artifact::hex(module)).exists()
    }

    /// The store, where each artifact is the file its hash names.
    pub(crate) fn store(&self) -> &Path {
        &self.store
    }

    /// Look up `key` for `source` in `workspace`: prefers Leap's own source-built entry (portable or
    /// source-path-scoped), and when `!leap_only` falls back to a workspace-, source-, and stock-file-scoped
    /// `.olean` conversion (`Origin::StandIn`) so unknown stock provenance never leaks across checkouts, distinct
    /// lexical symlinks, or rebuilt `.olean`s, while preserving same-checkout warm hits and `--no-olean` independence.
    pub(crate) fn lookup_in(&self, key: &Hash, source: &Path, workspace: &Path, leap_only: bool) -> Option<Entry> {
        if let Some(entry) = self.lookup(key, source)
            && (!leap_only || leap_built(self, &entry))
        {
            return Some(entry);
        }
        if leap_only {
            return None;
        }
        let canon_ws = canonical_path(workspace);
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        let skey = stand_in_key(key, &canon_ws, &norm_src, &real_src);
        let (path, entry) = self.read_index(&skey)?;
        if entry.get("workspace").and_then(|v| v.as_str()) != Some(canon_ws.to_string_lossy().as_ref()) {
            return None;
        }
        let stock_files_json = entry.get("stock_files").and_then(|v| v.as_array())?;
        if stock_files_json.is_empty() {
            return None;
        }
        let mut stock_files = Vec::with_capacity(stock_files_json.len());
        for item in stock_files_json {
            let (Some(file), Some(hash)) = (item[0].as_str(), item[1].as_str()) else { return None };
            // Read the recorded current path directly (without canonicalizing away symlinks) so retargeting a
            // symlink invalidates even if the old target file still exists on disk.
            if std::fs::read(file).map_or(true, |bytes| blake3::hash(&bytes).to_hex().as_str() != hash) {
                return None;
            }
            stock_files.push(PathBuf::from(file));
        }
        self.validate_entry(&entry, &path, &norm_src, Some((&norm_src, &real_src)), stock_files, true)
    }

    /// The entry of `key`, when the store has its artifact and the files the module read are unchanged: those its entry
    /// names relative to the directory of the module's source `source`, as [`UserCache::record`] keeps them, so that an
    /// entry another machine's build made serves a checkout of the same package anywhere. When the module observed or
    /// embedded its source path, lookup redirects to the entry scoped to both `source`'s lexical path (matching Lake's
    /// `mod.leanFile`) and its canonical target (so symlink retargeting with identical bytes still invalidates).
    pub(crate) fn lookup(&self, key: &Hash, source: &Path) -> Option<Entry> {
        let (path, entry) = self.read_index(key)?;
        let norm_src = normalize_source(source);
        if entry.get("path_dependent").and_then(|v| v.as_bool()) == Some(true) {
            let real_src = canonical_path(&norm_src);
            let path_key = key_for_path(key, &norm_src, &real_src);
            let (scoped_path, scoped_entry) = self.read_index(&path_key)?;
            return self.validate_entry(&scoped_entry, &scoped_path, &norm_src, Some((&norm_src, &real_src)), Vec::new(), true);
        }
        self.validate_entry(&entry, &path, &norm_src, None, Vec::new(), false)
    }

    fn read_index(&self, key: &Hash) -> Option<(PathBuf, serde_json::Value)> {
        let path = self.index.join(crate::artifact::hex(key));
        let text = match std::fs::read_to_string(&path) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
            Err(e) => panic!("{}: {e}", path.display()),
        };
        let entry: serde_json::Value = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        Some((path, entry))
    }

    fn validate_entry(
        &self,
        entry: &serde_json::Value,
        path: &Path,
        source: &Path,
        expected_source_path: Option<(&Path, &Path)>,
        stock_files: Vec<PathBuf>,
        path_dependent: bool,
    ) -> Option<Entry> {
        if let Some((norm_src, real_src)) = expected_source_path {
            if entry.get("source_path").and_then(|v| v.as_str()) != Some(norm_src.to_string_lossy().as_ref()) {
                return None;
            }
            if entry.get("real_source_path").and_then(|v| v.as_str()) != Some(real_src.to_string_lossy().as_ref()) {
                return None;
            }
        } else if entry.get("source_path").is_some()
            || entry.get("real_source_path").is_some()
            || entry.get("workspace").is_some()
        {
            return None;
        }
        let artifact = crate::artifact::of_hex(entry["artifact"].as_str().expect("an index entry's artifact"))
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        // An artifact the store no longer has (pruned) leaves the module to build.
        let stored = crate::artifact::path(&self.store, &artifact);
        if !stored.is_file() { return None; }
        let mut reads = Vec::new();
        for read in entry["reads"].as_array().expect("an index entry's reads") {
            let [file, hash] = [0, 1].map(|i| read[i].as_str().expect("a read file and its hash"));
            let file = source.parent().expect("a source's directory").join(file);
            if std::fs::read(&file).map_or(true, |bytes| blake3::hash(&bytes).to_hex().as_str() != hash) { return None; }
            reads.push(file);
        }
        Some(Entry {
            artifact,
            messages: entry["messages"].as_str().expect("an index entry's messages").to_owned(),
            reads,
            stock_files,
            path_dependent,
        })
    }

    /// The store's artifact `artifact` in the build's store `build` as well.
    pub(crate) fn fetch(&self, artifact: &Hash, build: &Path) {
        link(&crate::artifact::path(&self.store, artifact), &crate::artifact::path(build, artifact));
    }

    /// Record the artifact `artifact` of the build's store `build` as `key`'s, a key of module key `module`, with the
    /// module's messages `messages` and the files `reads` its elaboration read, each relative to the directory of the
    /// module's source `source`. When `path_dependent` is true, the entry is stored under a key scoped to both the
    /// lexical source path and its canonical target, with a redirect marker at `key` so distinct checkouts and distinct
    /// lexical symlinks never cross-contaminate or thrash each other.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record(
        &self,
        module: &Hash,
        key: &Hash,
        artifact: &Hash,
        messages: &str,
        reads: &[PathBuf],
        source: &Path,
        build: &Path,
        path_dependent: bool,
    ) {
        link(&crate::artifact::path(build, artifact), &crate::artifact::path(&self.store, artifact));
        let norm_src = normalize_source(source);
        let dir = norm_src.parent().expect("a source's directory");
        let reads: Vec<[String; 2]> = reads.iter().filter_map(|file| {
            let abs = normalize_source(file);
            let bytes = std::fs::read(&abs).ok()?;
            Some([relative(dir, &abs).display().to_string(), blake3::hash(&bytes).to_hex().to_string()])
        }).collect();
        if path_dependent {
            let real_src = canonical_path(&norm_src);
            let path_key = key_for_path(key, &norm_src, &real_src);
            let scoped = serde_json::json!({
                "artifact": crate::artifact::hex(artifact),
                "messages": messages,
                "reads": reads,
                "source_path": norm_src.to_string_lossy(),
                "real_source_path": real_src.to_string_lossy(),
            });
            self.write_index(&path_key, &scoped);
            self.write_index(key, &serde_json::json!({"path_dependent": true}));
        } else {
            let entry = serde_json::json!({"artifact": crate::artifact::hex(artifact), "messages": messages, "reads": reads});
            self.write_index(key, &entry);
        }
        self.touch_module_mark(module);
    }

    /// Record a converted stock `.olean` (`Origin::StandIn`) under a workspace- and source-scoped key bound to the
    /// exact `(current_path, blake3)` pairs consumed during conversion (`stock_files`), leaving `index/<key>` untouched
    /// so portable source builds and `--no-olean` remain independent and unknown stock provenance never crosses
    /// checkouts. Fails closed (declines to publish) if `stock_files` is empty or if any current path on disk no longer
    /// matches the consumed hash (e.g. concurrent Lake replacement or symlink retargeting).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_stand_in(
        &self,
        module: &Hash,
        key: &Hash,
        artifact: &Hash,
        messages: &str,
        source: &Path,
        workspace: &Path,
        stock_files: &[(PathBuf, Hash)],
        build: &Path,
    ) -> bool {
        if stock_files.is_empty() {
            return false;
        }
        let canon_ws = canonical_path(workspace);
        let mut hashed = Vec::with_capacity(stock_files.len());
        for (file, consumed_hash) in stock_files {
            // Preserve symlinks at `file`: only anchor relative paths against `canon_ws`.
            let current = if file.is_absolute() { file.clone() } else { canon_ws.join(file) };
            let Ok(bytes) = std::fs::read(&current) else { return false };
            if blake3::hash(&bytes).as_bytes() != consumed_hash {
                return false;
            }
            hashed.push([current.to_string_lossy().into_owned(), crate::artifact::hex(consumed_hash)]);
        }
        link(&crate::artifact::path(build, artifact), &crate::artifact::path(&self.store, artifact));
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        let skey = stand_in_key(key, &canon_ws, &norm_src, &real_src);
        let entry = serde_json::json!({
            "artifact": crate::artifact::hex(artifact),
            "messages": messages,
            "reads": [],
            "workspace": canon_ws.to_string_lossy(),
            "source_path": norm_src.to_string_lossy(),
            "real_source_path": real_src.to_string_lossy(),
            "stock_files": hashed,
        });
        self.write_index(&skey, &entry);
        self.touch_module_mark(module);
        true
    }

    fn touch_module_mark(&self, module: &Hash) {
        let mark = self.modules.join(crate::artifact::hex(module));
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&mark) {
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => panic!("{}: {e}", mark.display()),
        }
    }

    fn write_index(&self, key: &Hash, entry: &serde_json::Value) {
        let path = self.index.join(crate::artifact::hex(key));
        let staging = path.with_extension(format!("{}.tmp", std::process::id()));
        std::fs::write(&staging, entry.to_string()).unwrap_or_else(|e| panic!("{}: {e}", staging.display()));
        std::fs::rename(&staging, &path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    }
}

/// Normalize `source` to a clean lexical absolute path (removing `.` components) without resolving symlinks.
fn normalize_source(source: &Path) -> PathBuf {
    let abs = std::path::absolute(source).unwrap_or_else(|_| source.to_path_buf());
    let mut out = PathBuf::new();
    for comp in abs.components() {
        if !matches!(comp, std::path::Component::CurDir) {
            out.push(comp.as_os_str());
        }
    }
    out
}

fn canonical_path(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| normalize_source(path))
}

fn key_for_path(key: &Hash, source: &Path, real_source: &Path) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("leap module cache v3: path");
    h.update(key);
    for part in [source.as_os_str().as_encoded_bytes(), real_source.as_os_str().as_encoded_bytes()] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

fn stand_in_key(key: &Hash, workspace: &Path, source: &Path, real_source: &Path) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("leap module cache v3: stand-in");
    h.update(key);
    for part in [
        workspace.as_os_str().as_encoded_bytes(),
        source.as_os_str().as_encoded_bytes(),
        real_source.as_os_str().as_encoded_bytes(),
    ] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

/// Whether the artifact of `entry` is a stand-in of stock's build of the module (converted from its `.olean`).
pub(crate) fn stand_in(cache: &UserCache, entry: &Entry) -> bool {
    let path = crate::artifact::path(cache.store(), &entry.artifact);
    crate::artifact::Artifact::map(&path, &entry.artifact).is_ok_and(|a| a.header.origin == crate::artifact::Origin::StandIn)
}

/// Whether the artifact of `entry` is leap's own build over leap's own builds: not a stand-in of stock's build of the
/// module, and none in its import closure (its manifest's `stand_in` marks).
pub(crate) fn leap_built(cache: &UserCache, entry: &Entry) -> bool {
    let path = crate::artifact::path(cache.store(), &entry.artifact);
    crate::artifact::Artifact::map(&path, &entry.artifact).and_then(|a| {
        let own = a.header.origin != crate::artifact::Origin::StandIn;
        Ok(own && a.manifest()?.iter().all(|i| !i.stand_in))
    }).unwrap_or(false)
}

/// `path` (absolute) relative to the directory `dir` (absolute): `..` for each of `dir`'s components past their common
/// prefix, then the rest of `path`.
fn relative(dir: &Path, path: &Path) -> PathBuf {
    let (a, b): (Vec<_>, Vec<_>) = (dir.components().collect(), path.components().collect());
    let common = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let mut out: PathBuf = std::iter::repeat_n(std::path::Component::ParentDir, a.len() - common).collect();
    out.extend(&b[common..]);
    out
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

#[cfg(test)]
mod tests {
    use super::UserCache;

    /// A module another binary built is not this binary's: its entry is under the other build's key.
    #[test]
    fn another_binarys_entry_misses() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules") };
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build] { std::fs::create_dir_all(dir).unwrap(); }
        let artifact = *blake3::hash(b"an artifact").as_bytes();
        let file = crate::artifact::path(&build, &artifact);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, b"an artifact").unwrap();
        let (base, imports) = ([1; 32], [[2; 32]]);
        let other_module = UserCache::module_key_of("another build", &base, "M", b"def x := 1", "[]");
        let other = UserCache::key(&other_module, &imports);
        cache.record(&other_module, &other, &artifact, "", &[], &root.join("M.lean"), &build, false);
        assert!(cache.lookup(&other, &root.join("M.lean")).is_some());
        assert!(cache.has_module(&other_module));
        let own_module = UserCache::module_key(&base, "M", b"def x := 1", "[]");
        assert_eq!(own_module, UserCache::module_key_of(env!("LEAP_BUILD_ID"), &base, "M", b"def x := 1", "[]"));
        assert!(!cache.has_module(&own_module), "another binary's entry marks this one's module");
        let own = UserCache::key(&own_module, &imports);
        assert!(cache.lookup(&own, &root.join("M.lean")).is_none(), "another binary's entry serves this one");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A module's read files are kept relative to its source: the entry serves a checkout of the package elsewhere,
    /// with the files there, and misses when one of them changed.
    #[test]
    fn reads_follow_the_checkout() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-reads-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules") };
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &root.join("a/pkg/Src"), &root.join("a/pkg/js"), &root.join("b/pkg/Src"), &root.join("b/pkg/js")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let artifact = *blake3::hash(b"an artifact").as_bytes();
        let file = crate::artifact::path(&build, &artifact);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, b"an artifact").unwrap();
        for side in ["a", "b"] { std::fs::write(root.join(side).join("pkg/js/widget.js"), "widget").unwrap(); }
        let key = [3; 32];
        cache.record(&[4; 32], &key, &artifact, "", &[root.join("a/pkg/js/widget.js")], &root.join("a/pkg/Src/M.lean"), &build, false);
        let entry = cache.lookup(&key, &root.join("b/pkg/Src/M.lean")).expect("the entry from the other checkout");
        assert!(!entry.path_dependent);
        assert_eq!(entry.reads, [root.join("b/pkg/Src/../js/widget.js")]);
        std::fs::write(root.join("b/pkg/js/widget.js"), "changed").unwrap();
        assert!(cache.lookup(&key, &root.join("b/pkg/Src/M.lean")).is_none(), "a changed read file");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Path-dependent modules never cross-hit between distinct checkouts, do not thrash each other in a shared cache,
    /// resolve symlinks by canonical source path, and leave path-independent modules portable across checkouts.
    #[test]
    fn path_dependent_entries_isolate_checkouts_without_thrashing() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-pathdep-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules") };
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &root.join("checkout-a/Src"), &root.join("checkout-b/Src")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let src_a = root.join("checkout-a/Src/M.lean");
        let src_b = root.join("checkout-b/Src/M.lean");
        std::fs::write(&src_a, "def x := 1").unwrap();
        std::fs::write(&src_b, "def x := 1").unwrap();
        let link_a = root.join("link-a");
        std::os::unix::fs::symlink(root.join("checkout-a"), &link_a).unwrap();

        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let art_a = write_art(b"artifact-from-a");
        let art_b = write_art(b"artifact-from-b");
        let art_pure = write_art(b"artifact-pure");

        let key = [10; 32];
        let mod_key = [11; 32];
        cache.record(&mod_key, &key, &art_a, "1:0: warning: from-a\n", &[], &src_a, &build, true);

        // Hits in A (including clean lexical aliases like `Src/./M.lean`), misses at a distinct symlink path or checkout B.
        let hit_a = cache.lookup(&key, &src_a).expect("hit in checkout A");
        assert!(hit_a.path_dependent);
        assert_eq!(hit_a.artifact, art_a);
        assert_eq!(hit_a.messages, "1:0: warning: from-a\n");
        let hit_clean = cache.lookup(&key, &root.join("checkout-a/Src/./M.lean")).expect("hit via uncleaned lexical path");
        assert_eq!(hit_clean.artifact, art_a);
        assert!(
            cache.lookup(&key, &link_a.join("Src/M.lean")).is_none(),
            "distinct lexical symlink path must not reuse another path's path-dependent entry",
        );
        assert!(cache.lookup(&key, &src_b).is_none(), "must miss in checkout B");

        // Recording B caches B without clobbering A.
        cache.record(&mod_key, &key, &art_b, "1:0: warning: from-b\n", &[], &src_b, &build, true);
        let hit_b = cache.lookup(&key, &src_b).expect("hit in checkout B");
        assert!(hit_b.path_dependent);
        assert_eq!(hit_b.artifact, art_b);
        assert_eq!(hit_b.messages, "1:0: warning: from-b\n");
        let still_a = cache.lookup(&key, &src_a).expect("checkout A still hits without thrashing");
        assert_eq!(still_a.artifact, art_a);
        assert_eq!(still_a.messages, "1:0: warning: from-a\n");

        // Path-independent entry stays portable across checkouts A and B.
        let pure_key = [12; 32];
        cache.record(&[13; 32], &pure_key, &art_pure, "1:0: warning: unused\n", &[], &src_a, &build, false);
        let pure_b = cache.lookup(&pure_key, &src_b).expect("portable hit in checkout B");
        assert!(!pure_b.path_dependent);
        assert_eq!(pure_b.artifact, art_pure);
        assert_eq!(pure_b.messages, "1:0: warning: unused\n");

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Stock `.olean` stand-ins isolate distinct checkouts and distinct lexical symlinks sharing one canonical file,
    /// invalidate when their `.olean` changes, stay independent of `--no-olean`, and preserve portable source builds.
    #[test]
    fn stand_in_entries_isolate_checkouts_symlinks_and_no_olean() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-standin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules") };
        let build = root.join("build");
        let (ws_a, ws_b, shared) = (root.join("ws-a"), root.join("ws-checkout-b"), root.join("shared"));
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws_a, &ws_b, &shared] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let shared_src = shared.join("M.lean");
        std::fs::write(&shared_src, "def x := 1\n").unwrap();
        let sym_a = ws_a.join("M.lean");
        let sym_b = ws_b.join("M.lean");
        std::os::unix::fs::symlink(&shared_src, &sym_a).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym_b).unwrap();
        let olean_a = ws_a.join("M.olean");
        let olean_b = ws_b.join("M.olean");
        std::fs::write(&olean_a, b"stock-olean-a").unwrap();
        std::fs::write(&olean_b, b"stock-olean-b").unwrap();
        let hash_a = *blake3::hash(b"stock-olean-a").as_bytes();
        let hash_b = *blake3::hash(b"stock-olean-b").as_bytes();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "M".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let standin_a = mk_art(Origin::StandIn, b"standin-a");
        let standin_b = mk_art(Origin::StandIn, b"standin-b");
        let built_portable = mk_art(Origin::Built, b"built-portable");

        let (mod_key, key) = ([20; 32], [21; 32]);
        // Concurrent replacement before publication: consumed hash no longer matches disk -> fails closed.
        let stale_hash = *blake3::hash(b"v1-before-concurrent-lake").as_bytes();
        assert!(
            !cache.record_stand_in(&mod_key, &key, &standin_a, "v1\n", &sym_a, &ws_a, &[(olean_a.clone(), stale_hash)], &build),
            "concurrently replaced stock file must decline to publish",
        );
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, false).is_none());

        assert!(cache.record_stand_in(&mod_key, &key, &standin_a, "from-olean-a\n", &sym_a, &ws_a, &[(olean_a.clone(), hash_a)], &build));

        // Same-checkout warm hit works in A and exposes stock_files for memo invalidation.
        let hit_a = cache.lookup_in(&key, &sym_a, &ws_a, false).expect("warm stand-in hit in ws-a");
        assert_eq!(hit_a.artifact, standin_a);
        assert!(hit_a.path_dependent);
        assert_eq!(hit_a.stock_files, vec![olean_a.clone()]);

        // Distinct workspace sharing the SAME canonical source file must MISS.
        assert!(cache.lookup_in(&key, &sym_b, &ws_b, false).is_none(), "stand-in must not cross distinct symlinked workspaces");

        // `--no-olean` (`leap_only = true`) ignores stand-ins completely.
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, true).is_none(), "leap_only must ignore stand-in");

        // Recording B's stand-in does not clobber A's stand-in.
        assert!(cache.record_stand_in(&mod_key, &key, &standin_b, "from-olean-b\n", &sym_b, &ws_b, &[(olean_b.clone(), hash_b)], &build));
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, standin_b);
        assert_eq!(cache.lookup_in(&key, &sym_a, &ws_a, false).unwrap().artifact, standin_a);

        // Symlink retargeting with old target still present on disk MUST invalidate on reuse.
        let (target_v1, target_v2, link_olean) = (shared.join("v1.olean"), shared.join("v2.olean"), ws_a.join("Link.olean"));
        std::fs::write(&target_v1, b"olean-target-v1").unwrap();
        std::fs::write(&target_v2, b"olean-target-v2").unwrap();
        std::os::unix::fs::symlink(&target_v1, &link_olean).unwrap();
        let sym_key = [22; 32];
        let hash_v1 = *blake3::hash(b"olean-target-v1").as_bytes();
        assert!(cache.record_stand_in(&mod_key, &sym_key, &standin_a, "", &sym_a, &ws_a, &[(link_olean.clone(), hash_v1)], &build));
        assert!(cache.lookup_in(&sym_key, &sym_a, &ws_a, false).is_some());
        std::fs::remove_file(&link_olean).unwrap();
        std::os::unix::fs::symlink(&target_v2, &link_olean).unwrap();
        assert!(target_v1.is_file(), "old target stays present on disk");
        assert!(
            cache.lookup_in(&sym_key, &sym_a, &ws_a, false).is_none(),
            "retargeting symlinked stock file must invalidate even when old target still exists",
        );

        // Modifying A's `.olean` invalidates A's stand-in without affecting B.
        std::fs::write(&olean_a, b"stock-olean-a-v2").unwrap();
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, false).is_none(), "modified .olean must invalidate stand-in");
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, standin_b);

        // A verified portable source build (`Origin::Built`) is shared across A and B for both modes.
        cache.record(&mod_key, &key, &built_portable, "", &[], &sym_a, &build, false);
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, true).unwrap().artifact, built_portable);
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, built_portable);

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Individual symlinked `.lean` sources and symlinked read files isolate distinct lexical paths sharing one target,
    /// preserve portable cross-checkout hits when adjacent data matches, invalidate when either symlink is retargeted
    /// while its old target remains on disk, and enforce strict portable/scoped slot separation.
    #[test]
    fn symlink_source_and_reads_isolation_and_retargeting() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-symlink-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules") };
        let build = root.join("build");
        let (ws1, ws2, ws3, shared, targets) = (
            root.join("ws-1"),
            root.join("ws-checkout-2"),
            root.join("ws-3"),
            root.join("shared"),
            root.join("targets"),
        );
        for dir in [
            &cache.store,
            &cache.index,
            &cache.modules,
            &build,
            &ws1.join("Pkg"),
            &ws2.join("Pkg"),
            &ws3.join("Pkg"),
            &shared,
            &targets,
        ] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let shared_src = shared.join("M.lean");
        std::fs::write(&shared_src, "def x := 1\n").unwrap();
        std::fs::write(shared.join("data.txt"), "from-target-dir").unwrap();
        std::fs::write(ws1.join("d1.txt"), "from-ws-1").unwrap();
        std::fs::write(ws1.join("d2.txt"), "from-ws-1-retargeted").unwrap();
        std::os::unix::fs::symlink(ws1.join("d1.txt"), ws1.join("Pkg/data.txt")).unwrap();
        std::fs::write(ws2.join("Pkg/data.txt"), "from-ws-2").unwrap();
        std::fs::write(ws3.join("Pkg/data.txt"), "from-ws-1").unwrap();
        let (sym1, sym2, sym3) = (ws1.join("Pkg/M.lean"), ws2.join("Pkg/M.lean"), ws3.join("Pkg/M.lean"));
        std::os::unix::fs::symlink(&shared_src, &sym1).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym2).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym3).unwrap();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "Pkg.M".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let art1 = mk_art(Origin::Built, b"built-ws1");
        let art2 = mk_art(Origin::Built, b"built-ws2");
        let art_incl = mk_art(Origin::Built, b"built-include-only");
        let art_standin = mk_art(Origin::StandIn, b"standin-ws1");

        // 1. Path-dependent source builds at distinct lexical symlinks sharing `shared/M.lean` must isolate without thrashing.
        let (mod_key, pd_key) = ([30; 32], [31; 32]);
        cache.record(&mod_key, &pd_key, &art1, "ws1\n", &[], &sym1, &build, true);
        assert_eq!(cache.lookup(&pd_key, &sym1).expect("warm hit in ws1").artifact, art1);
        assert!(cache.lookup(&pd_key, &sym2).is_none(), "distinct lexical symlink must miss");
        cache.record(&mod_key, &pd_key, &art2, "ws2\n", &[], &sym2, &build, true);
        assert_eq!(cache.lookup(&pd_key, &sym2).expect("warm hit in ws2").artifact, art2);
        assert_eq!(cache.lookup(&pd_key, &sym1).expect("ws1 still hits without thrash").artifact, art1);

        // 2. Portable static-relative `include_str` keeps reads relative to the symlink's directory:
        // hits when adjacent data matches (ws3), misses when adjacent data differs (ws2), and misses when symlinked
        // `data.txt` is retargeted while `d1.txt` stays on disk.
        let incl_key = [32; 32];
        cache.record(&[33; 32], &incl_key, &art_incl, "", &[ws1.join("Pkg/data.txt")], &sym1, &build, false);
        let hit_ws3 = cache.lookup(&incl_key, &sym3).expect("portable hit in ws3 with equal adjacent data");
        assert!(!hit_ws3.path_dependent);
        assert_eq!(hit_ws3.reads, vec![ws3.join("Pkg/data.txt")]);
        assert!(cache.lookup(&incl_key, &sym2).is_none(), "different adjacent data in ws2 must miss");
        std::fs::remove_file(ws1.join("Pkg/data.txt")).unwrap();
        std::os::unix::fs::symlink(ws1.join("d2.txt"), ws1.join("Pkg/data.txt")).unwrap();
        assert!(ws1.join("d1.txt").is_file(), "old data target remains on disk");
        assert!(
            cache.lookup(&incl_key, &sym1).is_none(),
            "retargeting symlinked read file must invalidate even while old target remains on disk",
        );

        // 3. Retargeting a `.lean` source symlink to a different target with identical bytes while the old target
        // remains on disk must invalidate both path-dependent source builds and converted stock stand-ins.
        let (t1, t2) = (targets.join("v1.lean"), targets.join("longer-v2.lean"));
        std::fs::write(&t1, "def same := 1\n").unwrap();
        std::fs::write(&t2, "def same := 1\n").unwrap();
        let ret_src = ws1.join("Pkg/Retarget.lean");
        std::os::unix::fs::symlink(&t1, &ret_src).unwrap();
        let olean = ws1.join("Retarget.olean");
        std::fs::write(&olean, b"stock-olean").unwrap();
        let olean_hash = *blake3::hash(b"stock-olean").as_bytes();
        let (ret_key, ret_si_key) = ([34; 32], [35; 32]);
        cache.record(&[36; 32], &ret_key, &art1, "", &[], &ret_src, &build, true);
        assert!(cache.record_stand_in(&[37; 32], &ret_si_key, &art_standin, "", &ret_src, &ws1, &[(olean, olean_hash)], &build));
        assert!(cache.lookup(&ret_key, &ret_src).is_some());
        assert!(cache.lookup_in(&ret_si_key, &ret_src, &ws1, false).is_some());

        std::fs::remove_file(&ret_src).unwrap();
        std::os::unix::fs::symlink(&t2, &ret_src).unwrap();
        assert!(t1.is_file(), "old source target remains on disk");
        assert!(
            cache.lookup(&ret_key, &ret_src).is_none(),
            "retargeting path-dependent source symlink must invalidate even with identical bytes",
        );
        assert!(
            cache.lookup_in(&ret_si_key, &ret_src, &ws1, false).is_none(),
            "retargeting stand-in source symlink must invalidate even with identical bytes",
        );

        // 4. Strict slot separation: a direct portable index entry carrying scoped fields is rejected.
        let bad_key = [38; 32];
        cache.write_index(&bad_key, &serde_json::json!({
            "artifact": crate::artifact::hex(&art1),
            "messages": "",
            "reads": [],
            "source_path": sym1.to_string_lossy(),
        }));
        assert!(cache.lookup(&bad_key, &sym1).is_none(), "scoped field in portable slot must be rejected");

        std::fs::remove_dir_all(&root).unwrap();
    }
}
