//! Optional instrumentation for reproducing a deep-recursion failure.
//! Compiled out of ordinary builds; it never authorizes acceptance.
use std::cell::RefCell;
thread_local! {
    static CALLS: RefCell<Vec<(&'static str, u32)>> = const { RefCell::new(Vec::new()) };
}
pub struct Guard;
impl Drop for Guard {
    fn drop(&mut self) {
        CALLS.with(|calls| {
            calls.borrow_mut().pop();
        });
    }
}
pub fn enter(operation: &'static str, expression: u32) -> Guard {
    let limit = std::env::var("KERNEL_STACK_LIMIT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(5000);
    let deep = CALLS.with(|calls| {
        let mut calls = calls.borrow_mut();
        calls.push((operation, expression));
        if calls.len() > limit {
            eprintln!(
                "deep recursion: {:?}",
                &calls[calls.len().saturating_sub(64)..]
            );
            true
        } else {
            false
        }
    });
    if deep {
        eprintln!("{}", std::backtrace::Backtrace::force_capture());
        panic!("diagnostic recursion limit");
    }
    Guard
}
