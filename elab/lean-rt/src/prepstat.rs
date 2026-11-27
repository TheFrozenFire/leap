//! Experiment: instructions a process spends preparing code on first use.
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
pub static mut READ: Option<fn() -> u64> = None;
/// [store-hit instrs, hits, prepare instrs, prepares, slot instrs, slots, resolve instrs, resolves, store-read instrs, reads]
pub static C: [AtomicU64; 10] = [const { AtomicU64::new(0) }; 10];
#[inline(always)]
pub fn now() -> u64 { unsafe { READ.map_or(0, |f| f()) } }
#[inline(always)]
pub fn add(k: usize, start: u64) { C[k].fetch_add(now().wrapping_sub(start), Relaxed); C[k + 1].fetch_add(1, Relaxed); }
pub fn report() -> String {
    let c: Vec<u64> = C.iter().map(|x| x.load(Relaxed)).collect();
    format!("[prepstat] hit {} {} prepare {} {} slot {} {} resolve {} {} read {} {}", c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9])
}
pub fn reset() { for c in &C { c.store(0, Relaxed); } }
