//! The checking threads. Each is a long-lived thread with a stack of
//! [`super::STACK_BYTES`] that runs one batch worker at a time and then waits
//! for the next, so a thread and its allocator heap serve batch after batch.

use std::sync::mpsc::{channel, Receiver, RecvError, Sender};
use std::sync::{Mutex, PoisonError};

/// The value of work handed to a checking thread, received once the work is
/// done.
pub struct Handle<T>(Mutex<Receiver<T>>);

impl<T> Handle<T> {
    /// Wait for the value; an error when the work panicked.
    pub(super) fn wait(self) -> Result<T, RecvError> {
        self.0.into_inner().unwrap_or_else(PoisonError::into_inner).recv()
    }
}

/// Work for a checking thread, given the thread to return to the idle list
/// once the work is done; it yields whether the thread may run later work.
struct Task(Box<dyn FnOnce(&Thread) -> bool + Send>);

/// A checking thread, addressed by the channel of its tasks.
#[derive(Clone)]
struct Thread(Sender<Task>);

/// The idle checking threads, the most recently idle last.
static IDLE: Mutex<Vec<Thread>> = Mutex::new(Vec::new());

impl Thread {
    fn idle(&self) {
        IDLE.lock().unwrap_or_else(PoisonError::into_inner).push(self.clone());
    }
}

/// Run `work` on the most recently idle checking thread, or on a new one when
/// none is idle. `work` yields its value and whether its thread may run later
/// work; a thread that may not ends after it. The handle yields the value, or
/// an error when `work` panicked, which also ends the thread.
pub(super) fn run<T: Send + 'static>(
    work: impl FnOnce() -> (T, bool) + Send + 'static,
) -> std::io::Result<Handle<T>> {
    let (sender, receiver) = channel();
    let mut task = Task(Box::new(move |thread: &Thread| {
        let (value, reusable) = work();
        // Idle before the value is sent, so that whoever receives it finds
        // this thread available for its next batch.
        if reusable {
            thread.idle();
        }
        let _ = sender.send(value);
        reusable
    }));
    loop {
        let idle = IDLE.lock().unwrap_or_else(PoisonError::into_inner).pop();
        let Some(thread) = idle else { break };
        // An idle thread waits for tasks until the process ends. A send fails
        // only to a thread that has ended, and hands the task back.
        match thread.0.send(task) {
            Ok(()) => return Ok(Handle(Mutex::new(receiver))),
            Err(returned) => task = returned.0,
        }
    }
    let (tasks, queue) = channel::<Task>();
    let thread = Thread(tasks);
    // The queue is alive, so the send succeeds.
    let _ = thread.0.send(task);
    std::thread::Builder::new()
        .name("check".into())
        .stack_size(super::STACK_BYTES)
        .spawn(move || {
            while let Ok(Task(task)) = queue.recv() {
                if !task(&thread) {
                    break;
                }
            }
        })?;
    Ok(Handle(Mutex::new(receiver)))
}

#[cfg(test)]
mod tests {
    #[test]
    fn work_runs_on_a_checking_thread_and_panics_disconnect() {
        let name = super::run(|| (std::thread::current().name().map(str::to_owned), true)).unwrap();
        assert_eq!(name.wait().unwrap().as_deref(), Some("check"));
        let panicked = super::run(|| -> (u32, bool) { panic!("checking thread test") }).unwrap();
        assert!(panicked.wait().is_err());
        let value = super::run(|| (7, true)).unwrap();
        assert_eq!(value.wait().unwrap(), 7);
    }

    #[test]
    fn an_idle_thread_runs_the_next_work() {
        let first = super::run(|| (std::thread::current().id(), true)).unwrap().wait().unwrap();
        // Other tests share the idle list, so the thread may serve one of
        // theirs in between; it is idle again once each of them is received.
        let reused = (0..64).any(|_| {
            super::run(|| (std::thread::current().id(), true)).unwrap().wait().unwrap() == first
        });
        assert!(reused);
    }
}
