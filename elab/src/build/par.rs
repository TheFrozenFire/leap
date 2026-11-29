//! Independent file-system work of a build's command line and its sets, spread over threads: a workspace with Mathlib
//! has thousands of artifacts and sources, each a few system calls apart from the others.

/// How many threads take a share of the items.
const THREADS: usize = 16;

/// `f` of each of `items`, in order, on up to [`THREADS`] threads, each taking a contiguous share.
pub(crate) fn map<T: Sync, U: Send>(items: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    let share = items.len().div_ceil(THREADS).max(1);
    std::thread::scope(|s| {
        let parts: Vec<_> = items.chunks(share).map(|part| s.spawn(|| part.iter().map(&f).collect::<Vec<U>>())).collect();
        parts.into_iter().flat_map(|part| part.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))).collect()
    })
}

/// Remove the directory `dir` and what it holds, its files' entries removed in parallel ([`map`]): a set's directory
/// holds a link to each of its artifacts.
pub(crate) fn remove_dir_all(dir: &std::path::Path) -> std::io::Result<()> {
    let mut files = Vec::new();
    for e in std::fs::read_dir(dir.join("artifacts")).into_iter().flatten() {
        files.push(e?.path());
    }
    for r in map(&files, |f| std::fs::remove_file(f)) {
        r?;
    }
    std::fs::remove_dir_all(dir)
}

#[cfg(test)]
mod tests {
    #[test]
    fn map_keeps_the_order() {
        let items: Vec<u32> = (0..1000).collect();
        assert_eq!(super::map(&items, |x| x * 2), items.iter().map(|x| x * 2).collect::<Vec<_>>());
        assert!(super::map(&[] as &[u32], |x| *x).is_empty());
    }
}
