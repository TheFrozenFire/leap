//! Mimalloc, as in `leap-elab`. This bench is its own binary, so it sets the global allocator itself.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;
