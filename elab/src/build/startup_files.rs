//! What a build's startup reads from disk, learned from one cold startup and read into the page cache at the start of
//! the next: from a cold page cache the startup otherwise waits on its page faults one page at a time, at a small
//! fraction of the rate concurrent large reads get from the same disk.
//!
//! A build that starts with no list, or with one whose files have changed, records one at the end of its startup if
//! that startup ran cold ([`COLD_FAULTS`] major page faults or more): the pages of the read-only file mappings of its
//! process and of the processes it started (the kernel worker) that are in the page cache, by file and range, in the
//! leap cache (`startup-files/KEY`, KEY of the executable, the build's inputs and toolchain). From a cold page cache,
//! those are the pages the startup read, unless the startup made one of leap's large caches ([`cache_written`]):
//! then the whole cache is in the page cache because it was written, and the list waits for the next cold startup.
//! A build that finds a list reads its ranges at its start, in pieces of up to 8 MiB on parallel threads, before it
//! maps any of them, and keeps the list as it is: what the page cache holds after such a startup is no longer what
//! the startup read. A list no build has used for [`KEEP`] is removed.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// How long a list no build uses is kept.
const KEEP: std::time::Duration = std::time::Duration::from_secs(14 * 24 * 3600);

/// The major page faults from which a startup counts as cold: a cold startup takes hundreds of thousands, a warm one
/// almost none.
const COLD_FAULTS: u64 = 20_000;

/// Whether this build found a usable list ([`prefetch`]).
static FOUND: OnceLock<bool> = OnceLock::new();

/// Whether this process wrote one of leap's large caches ([`cache_written`]).
static WROTE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Note that this process wrote one of leap's large caches the startup maps (the startup region pack, a dependency
/// snapshot): its startup records no list.
pub(crate) fn cache_written() {
    WROTE.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// A mapped file and its ranges, as `(offset, length)`, in file order.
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

/// Process `pid` and its descendants.
fn tree(pid: u32, out: &mut Vec<u32>) {
    out.push(pid);
    let Ok(tasks) = std::fs::read_dir(format!("/proc/{pid}/task")) else { return };
    for t in tasks.flatten() {
        let Ok(children) = std::fs::read_to_string(t.path().join("children")) else { continue };
        for c in children.split_whitespace().filter_map(|c| c.parse().ok()) {
            tree(c, out);
        }
    }
}

/// Process `pid`'s major page faults (`/proc/PID/stat`'s tenth field after the command).
fn major_faults(pid: u32) -> u64 {
    let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) else { return 0 };
    stat.rsplit_once(')').and_then(|(_, rest)| rest.split_whitespace().nth(9)).and_then(|f| f.parse().ok()).unwrap_or(0)
}

/// The read-only file mappings of process `pid`, added to `out` by path.
fn mappings(pid: u32, out: &mut std::collections::BTreeMap<PathBuf, Vec<(u64, u64)>>) {
    let Ok(maps) = std::fs::read_to_string(format!("/proc/{pid}/maps")) else { return };
    for line in maps.lines() {
        // `start-end perms offset dev inode path`
        let mut f = line.split_whitespace();
        let (Some(range), Some(perms), Some(offset), Some(_), Some(inode)) = (f.next(), f.next(), f.next(), f.next(), f.next()) else { continue };
        let path: Vec<&str> = f.collect();
        if inode == "0" || path.is_empty() || !perms.starts_with('r') || perms.as_bytes()[1] == b'w' || line.ends_with("(deleted)") { continue; }
        let Some((start, end)) = range.split_once('-') else { continue };
        let (Ok(start), Ok(end), Ok(offset)) = (u64::from_str_radix(start, 16), u64::from_str_radix(end, 16), u64::from_str_radix(offset, 16)) else { continue };
        out.entry(PathBuf::from(path.join(" "))).or_default().push((offset, end - start));
    }
}

/// `ranges` of a file of `size` bytes, as `(offset, length)`, cut at its end and merged where they overlap or touch,
/// in file order.
fn merge(ranges: &mut [(u64, u64)], size: u64) -> Vec<(u64, u64)> {
    ranges.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::new();
    for &(off, len) in ranges.iter() {
        let end = (off + len).min(size);
        if off >= end { continue; }
        match merged.last_mut() {
            Some(last) if off <= last.0 + last.1 => last.1 = last.1.max(end - last.0),
            _ => merged.push((off, end - off)),
        }
    }
    merged
}

/// The runs of `file[off..off + len]` (`off` on a page boundary) that are in the page cache, as `(offset, length)`.
fn resident(file: &std::fs::File, off: u64, len: u64) -> Vec<(u64, u64)> {
    let Ok((map, 0)) = crate::artifact::map_immutable_range(file, off as usize, len as usize) else { return Vec::new() };
    let Ok((page, pages)) = leap_sys::mmap::resident_pages(&map) else { return Vec::new() };
    let page = page as u64;
    let mut runs: Vec<(u64, u64)> = Vec::new();
    for (i, _) in pages.iter().enumerate().filter(|(_, r)| **r) {
        let at = off + i as u64 * page;
        let n = page.min(off + len - at);
        match runs.last_mut() {
            Some(last) if last.0 + last.1 == at => last.1 += n,
            _ => runs.push((at, n)),
        }
    }
    runs
}

/// At the end of the startup of a build of `inputs`: record its list if it started with none and ran cold (see the
/// module's comment).
pub(super) fn record(inputs: &super::Inputs) {
    if FOUND.get() != Some(&false) || WROTE.load(std::sync::atomic::Ordering::Relaxed) { return; }
    let mut pids = Vec::new();
    tree(std::process::id(), &mut pids);
    if pids.iter().map(|&p| major_faults(p)).sum::<u64>() < COLD_FAULTS { return; }
    let mut by_path = std::collections::BTreeMap::new();
    for &p in &pids {
        mappings(p, &mut by_path);
    }
    let mut text = String::new();
    for (path, mut ranges) in by_path {
        let Ok(file) = std::fs::File::open(&path) else { continue };
        let Ok(meta) = file.metadata() else { continue };
        let size = meta.len();
        for (off, len) in merge(&mut ranges, size) {
            for (off, len) in resident(&file, off, len) {
                text.push_str(&format!("{}\t{size}\t{off}\t{len}\n", path.display()));
            }
        }
    }
    let file = list_path(inputs);
    let dir = file.parent().expect("the lists' directory");
    let _ = std::fs::create_dir_all(dir);
    let now = std::time::SystemTime::now();
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        if e.metadata().and_then(|m| m.modified()).is_ok_and(|t| now.duration_since(t).is_ok_and(|age| age > KEEP)) {
            let _ = std::fs::remove_file(e.path());
        }
    }
    let tmp = file.with_extension(format!("tmp{}", std::process::id()));
    if std::fs::write(&tmp, text).is_ok() {
        let _ = std::fs::rename(&tmp, &file);
    }
}

/// At the start of a build of `inputs`: read into the page cache the ranges of its list (see the module's comment).
/// A list some of whose files have changed size since is read for the others and recorded again.
pub(super) fn prefetch(inputs: &super::Inputs) {
    let list = list_path(inputs);
    let Ok(text) = std::fs::read_to_string(&list) else {
        let _ = FOUND.set(false);
        return;
    };
    let _ = std::fs::File::options().append(true).open(&list).and_then(|f| f.set_modified(std::time::SystemTime::now()));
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
    let mut changed = false;
    for (i, m) in files.iter().enumerate() {
        if std::fs::metadata(&m.path).map_or(true, |meta| meta.len() != m.size) {
            changed = true;
            continue;
        }
        for &(off, len) in &m.ranges {
            let mut at = off;
            while at < off + len {
                let n = PIECE.min(off + len - at);
                pieces.push((i, at, n));
                at += n;
            }
        }
    }
    let _ = FOUND.set(!changed);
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

#[cfg(test)]
mod tests {
    #[test]
    fn merge_cuts_at_the_end_and_joins_overlapping_and_touching_ranges() {
        let mut ranges = vec![(8192, 4096), (0, 4096), (4096, 2048), (20000, 100), (30000, 4096), (40000, 10)];
        assert_eq!(super::merge(&mut ranges, 32000), vec![(0, 6144), (8192, 4096), (20000, 100), (30000, 2000)]);
    }
}
