//! Content identities for build artifacts. File metadata is not an identity: exporters can preserve it.
use std::path::Path;

struct Key(blake3::Hasher);

impl Key {
    fn new(kind: &[u8]) -> Self {
        let mut key = Self(blake3::Hasher::new());
        key.bytes(kind);
        key.bytes(binary().as_bytes());
        key
    }
    fn bytes(&mut self, bytes: &[u8]) {
        self.0.update(&(bytes.len() as u64).to_le_bytes());
        self.0.update(bytes);
    }
    fn file(&mut self, path: &Path) {
        let mut file = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let mut content = blake3::Hasher::new();
        content.update_reader(&mut file).expect("hash build input");
        self.bytes(content.finalize().as_bytes());
    }
    fn finish(self) -> String { self.0.finalize().to_hex().to_string() }
}

fn binary() -> &'static blake3::Hash {
    static HASH: std::sync::OnceLock<blake3::Hash> = std::sync::OnceLock::new();
    HASH.get_or_init(|| {
        let mut h = blake3::Hasher::new();
        h.update_reader(std::fs::File::open("/proc/self/exe").expect("this program")).expect("hash this program");
        h.finalize()
    })
}

pub(super) fn dependencies(dirs: &[&Path]) -> String {
    let mut key = Key::new(b"dependency snapshot");
    for dir in dirs {
        let mut files: Vec<_> = std::fs::read_dir(dir).expect("input directory")
            .map(|e| e.expect("input entry").path()).collect();
        files.sort();
        key.bytes(&(files.len() as u64).to_le_bytes());
        for path in files {
            key.bytes(path.file_name().expect("input name").as_encoded_bytes());
            key.file(&path);
        }
    }
    key.finish()
}

pub(super) fn parsers(export: &[u8], plan: &[u8], runtime: &[[u8; 32]]) -> String {
    let mut key = Key::new(b"dependency parsers");
    key.bytes(blake3::hash(export).as_bytes());
    key.bytes(plan);
    for fingerprint in runtime { key.bytes(fingerprint); }
    key.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn content_identity_covers_links_parser_plan_and_runtime_images() {
        let dir = std::env::temp_dir().join(format!("leap-cache-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("inputs")).unwrap();
        let source = dir.join("source");
        std::fs::write(&source, b"first").unwrap();
        std::os::unix::fs::symlink(&source, dir.join("inputs/0.bin")).unwrap();
        let dirs = &[dir.join("inputs")];
        let before = dependencies(&[&dirs[0]]);
        let time = source.metadata().unwrap().modified().unwrap();
        std::fs::write(&source, b"other").unwrap();
        std::fs::File::options().write(true).open(&source).unwrap().set_modified(time).unwrap();
        assert_ne!(before, dependencies(&[&dirs[0]]));
        let first = parsers(b"first", b"module A", &[[1; 32]]);
        assert_ne!(first, parsers(b"other", b"module A", &[[1; 32]]));
        assert_ne!(first, parsers(b"first", b"module B", &[[1; 32]]));
        assert_ne!(first, parsers(b"first", b"module A", &[[2; 32]]));
        std::fs::remove_dir_all(dir).unwrap();
    }
}
