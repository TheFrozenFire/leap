//! Source tactic snapshots for the divergence probe. Render at the native InfoTree recording point, while each
//! side's metavariable assignments are still those of the step, rather than at declaration reset.
use crate::{core::Core, elab::Elab, syntax::{Info, Syntax}};
use std::{cell::RefCell, io::Write, path::Path};

struct Recorder {
    start: u32,
    end: u32,
    source: String,
    file: std::fs::File,
}

thread_local! { static RECORDER: RefCell<Option<Recorder>> = const { RefCell::new(None) }; }

pub fn init(source: &Path, out: &Path, start: u32, end: u32) {
    std::fs::create_dir_all(out).expect("probe output directory");
    RECORDER.with(|r| *r.borrow_mut() = Some(Recorder {
        start, end, source: std::fs::read_to_string(source).expect("probe source"),
        file: std::fs::File::create(out.join("tactics.jsonl")).expect("tactic dump"),
    }));
}

pub fn enabled() -> bool { RECORDER.with(|r| r.borrow().is_some()) }

pub fn done(pos: u32) -> bool { RECORDER.with(|r| r.borrow().as_ref().is_some_and(|r| pos >= r.end)) }

pub fn selected(stx: &Syntax) -> bool {
    let Info::Orig { pos, end, .. } = stx.1 else { return false };
    RECORDER.with(|r| r.borrow().as_ref().is_some_and(|r| pos >= r.start && end <= r.end && pos < end))
}

pub fn goals<C: Core>(e: &mut Elab<C>, goals: &[u32]) -> String {
    if goals.is_empty() { return "no goals".into() }
    match e.unsolved_goals_error(goals) {
        crate::meta::Ex::Error(s) => s.strip_prefix("unsolved goals\n").unwrap_or(&s).trim().to_string(),
        x => panic!("goal pretty printing: {x:?}"),
    }
}

pub fn record<C: Core>(e: &Elab<C>, info: &crate::elab::info_tree::Info, before: String, after: String, error: Option<String>) {
    let crate::elab::info_tree::Info::Tactic { stx, goals_before, goals_after, .. } = info else { unreachable!() };
    let Info::Orig { pos, end, .. } = stx.1 else { unreachable!() };
    RECORDER.with(|r| {
        let mut r = r.borrow_mut();
        let r = r.as_mut().expect("selected tactic recorder");
        let row = serde_json::json!({"start":pos,"end":end,"kind":e.m.st_ref().names.display(stx.kind()),
            "line":r.source[..pos as usize].matches('\n').count()+1,
            "tactic":&r.source[pos as usize..end as usize],"before":before,"after":after,
            "goalsBefore":goals_before.len(),"goalsAfter":goals_after.len(),"error":error});
        writeln!(r.file, "{row}").expect("write tactic snapshot");
        r.file.flush().expect("flush tactic snapshot");
    });
}
