//! The files a build's startup reads, learned from one startup and read into the page cache at the next one's start:
//! from a cold page cache the startup otherwise waits on its page faults one page at a time, at a small fraction of
//! the rate concurrent large reads get from the same disk.
//!
//! At the end of its startup the build lists the read-only file mappings of its process and of the processes it
//! started (the kernel worker), by file and range, in the leap cache (`startup-files/KEY`, KEY of the executable, the
//! build's inputs and toolchain). The next build with that key reads those ranges at its start, in 8 MiB pieces on
//! parallel threads, before it maps any of them. A file whose size changed since is skipped.

use std::path::{Path, PathBuf};

/// A mapped file and its ranges, as `(offset, length)`, merged and in file order.
struct Mapped {
    path: PathBuf,
    size: u64,
    ranges: Vec<(u64, u64)>,
}

/// The list's file for the build of `inputs` by this executable over the toolchain set in `LEAP_TOOLCHAIN`.
fn list_path(inputs: &super::Inputs) -> PathBuf {
    let mut h = blake3::Hasher::new();
    h.update(std::env::current_exe().expect("this executable").as_os_str().as_encoded_bytes());
    for a in inputs.args() {
        h.update(a.as_bytes());
        h.update(&[0]);
    }
    h.update(std::env::var_os("LEAP_TOOLCHAIN").unwrap_or_default().as_encoded_bytes());
    crate::elab::lean_meta::cache_dir().join("startup-files").join(crate::artifact::hex(h.finalize().as_bytes()))
}

/// The read-only file mappings of process `pid` and of its descendants, added to `out` by path.
fn collect(pid: u32, out: &mut std::collections::BTreeMap<PathBuf, Vec<(u64, u64)>>) {
    let Ok(maps) = std::fs::read_to_string(format!("/proc/{pid}/maps")) else { return };
    for line in maps.lines() {
        // `start-end perms offset dev inode path`
        let mut f = line.split_whitespace();
        let (Some(range), Some(perms), Some(offset), Some(_), Some(inode)) = (f.next(), f.next(), f.next(), f.next(), f.next()) else { continue };
        let path: Vec<&str> = f.collect();
        if inode == "0" || path.is_empty() || !perms.starts_with('r') || perms.as_bytes()[1] == b'w' || line.ends_with("(deleted)") { continue; }
        let path = PathBuf::from(path.join(" "));
        let Some((start, end)) = range.split_once('-') else { continue };
        let (Ok(start), Ok(end), Ok(offset)) = (u64::from_str_radix(start, 16), u64::from_str_radix(end, 16), u64::from_str_radix(offset, 16)) else { continue };
        out.entry(path).or_default().push((offset, end - start));
    }
    let Ok(tasks) = std::fs::read_dir(format!("/proc/{pid}/task")) else { return };
    for t in tasks.flatten() {
        let Ok(children) = std::fs::read_to_string(t.path().join("children")) else { continue };
        for c in children.split_whitespace().filter_map(|c| c.parse().ok()) {
            collect(c, out);
        }
    }
}

/// Record the files this process and the processes it started map now, for the next build of `inputs`.
pub(super) fn record(inputs: &super::Inputs) {
    let mut by_path = std::collections::BTreeMap::new();
    collect(std::process::id(), &mut by_path);
    let mut text = String::new();
    for (path, mut ranges) in by_path {
        let Ok(meta) = std::fs::metadata(&path) else { continue };
        let size = meta.len();
        ranges.sort_unstable();
        let mut merged: Vec<(u64, u64)> = Vec::new();
        for (off, len) in ranges {
            let end = (off + len).min(size);
            if off >= end { continue; }
            match merged.last_mut() {
                Some(last) if off <= last.0 + last.1 => last.1 = last.1.max(end - last.0),
                _ => merged.push((off, end - off)),
            }
        }
        for (off, len) in merged {
            text.push_str(&format!("{}\t{size}\t{off}\t{len}\n", path.display()));
        }
    }
    let file = list_path(inputs);
    let _ = std::fs::create_dir_all(file.parent().expect("the lists' directory"));
    let tmp = file.with_extension(format!("tmp{}", std::process::id()));
    if std::fs::write(&tmp, text).is_ok() {
        let _ = std::fs::rename(&tmp, &file);
    }
}

/// Read into the page cache the ranges the last startup of a build of `inputs` mapped (see the module's comment).
pub(super) fn prefetch(inputs: &super::Inputs) {
    let Ok(text) = std::fs::read_to_string(list_path(inputs)) else { return };
    let mut files: Vec<Mapped> = Vec::new();
    for line in text.lines() {
        let mut f = line.split('\t');
        let (Some(path), Some(size), Some(off), Some(len)) = (f.next(), f.next(), f.next(), f.next()) else { continue };
        let (Ok(size), Ok(off), Ok(len)) = (size.parse(), off.parse(), len.parse()) else { continue };
        let path = Path::new(path);
        match files.last_mut() {
            Some(m) if m.path == path => m.ranges.push((off, len)),
            _ => files.push(Mapped { path: path.to_path_buf(), size, ranges: vec![(off, len)] }),
        }
    }
    const PIECE: u64 = 8 << 20;
    let mut pieces: Vec<(usize, u64, u64)> = Vec::new();
    for (i, m) in files.iter().enumerate() {
        if std::fs::metadata(&m.path).map_or(true, |meta| meta.len() != m.size) { continue; }
        for &(off, len) in &m.ranges {
            let mut at = off;
            while at < off + len {
                let n = PIECE.min(off + len - at);
                pieces.push((i, at, n));
                at += n;
            }
        }
    }
    // Interleave the files' pieces so that each thread's contiguous share spans many of them.
    pieces.sort_unstable_by_key(|&(_, at, n)| (at / PIECE, std::cmp::Reverse(n)));
    super::par::map(&pieces, |&(i, at, n)| {
        use std::os::unix::fs::FileExt;
        let Ok(file) = std::fs::File::open(&files[i].path) else { return };
        let mut buf = vec![0u8; (n as usize).min(1 << 20)];
        let mut pos = at;
        while pos < at + n {
            let want = ((at + n - pos) as usize).min(buf.len());
            match file.read_at(&mut buf[..want], pos) {
                Ok(0) | Err(_) => break,
                Ok(k) => pos += k as u64,
            }
        }
    });
}
