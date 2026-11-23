//! Load-only instruction benchmark: KERNEL_THREADS=1 perf stat -e instructions:u
//! kernel/target/release/examples/load-base EXPORT
use std::{num::NonZeroUsize, path::Path};
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;
fn main() {
    let export = std::env::args_os().nth(1).expect("usage: load-base EXPORT");
    let input =
        leap_kernel::snapshot::load(Path::new(&export), NonZeroUsize::MIN).expect("load base");
    eprintln!(
        "base loaded: {} declarations, {} nodes",
        input.count(),
        input.term_counts().0
    );
    std::mem::forget(std::hint::black_box(input));
}
