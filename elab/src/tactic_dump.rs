//! Source tactic snapshots for the divergence probe. Render at the native InfoTree recording point, while each
//! side's metavariable assignments are still those of the step, rather than at declaration reset.
use crate::{core::Core, elab::Elab, syntax::{Info, Node, Syntax}};
use std::{cell::RefCell, io::Write, path::Path};

struct Recorder {
    traces: Vec<String>,
    state: serde_json::Value,
    start: u32,
    end: u32,
    source: String,
    file: std::fs::File,
}

thread_local! { static RECORDER: RefCell<Option<Recorder>> = const { RefCell::new(None) }; }

pub fn init(source: &Path, out: &Path, start: u32, end: u32, traces: &[String]) {
    std::fs::create_dir_all(out).expect("probe output directory");
    RECORDER.with(|r| *r.borrow_mut() = Some(Recorder {
        traces: traces.to_vec(),
        state: serde_json::from_slice(&std::fs::read(out.parent().expect("probe parent").join("command.json")).expect("prefix state")).expect("prefix state JSON"),
        start, end, source: std::fs::read_to_string(source).expect("probe source"),
        file: std::fs::File::create(out.join("tactics.jsonl")).expect("tactic dump"),
    }));
}

pub fn enabled() -> bool { RECORDER.with(|r| r.borrow().is_some()) }

pub fn options<C: Core>(e: &mut Elab<C>) {
    RECORDER.with(|r| {
        if let Some(r) = r.borrow().as_ref() {
            for trace in &r.traces { e.project_options.push((format!("trace.{trace}"), "true".into())); }
        }
    });
}

pub fn done(pos: u32) -> bool { RECORDER.with(|r| r.borrow().as_ref().is_some_and(|r| pos >= r.end)) }

/// Lean's source range, which parser nodes inherit from their first and last tokens.
fn span(stx: &Syntax) -> Option<(u32, u32)> {
    fn head(s: &Syntax) -> Option<Info> {
        if s.1 != Info::None { Some(s.1) } else { s.args().iter().find_map(head) }
    }
    fn tail(s: &Syntax) -> Option<Info> {
        if s.1 != Info::None { Some(s.1) } else { s.args().iter().rev().find_map(tail) }
    }
    match (head(stx)?, tail(stx)?) {
        (Info::Orig { pos, .. }, Info::Orig { end, .. }) => Some((pos, end)),
        _ => None,
    }
}

pub fn selected(stx: &Syntax) -> bool {
    if !enabled() { return false }
    if !matches!(&*stx.0, Node::Node(..)) { return false }
    let Some((pos, end)) = span(stx) else { return false };
    RECORDER.with(|r| r.borrow().as_ref().is_some_and(|r| pos >= r.start && end <= r.end && pos < end))
}

/// The file-local caches and declaration generator that `.olean` does not serialize.
pub fn enter_command<C: Core>(e: &mut Elab<C>, stx: &Syntax) {
    RECORDER.with(|r| {
        let r = r.borrow();
        let Some(r) = r.as_ref() else { return };
        if !stx.head_pos().is_some_and(|pos| pos >= r.start && pos < r.end) { return }
        e.command_aux_name_idx = r.state["commandIndex"].as_u64().expect("command name index") as usize;
        e.module_matchers = r.state["matchers"].as_array().expect("prefix matchers").iter()
            .map(|n| crate::info::name(&mut e.m.st().names, n)).collect();
        e.module_aux_lemmas = r.state["auxLemmas"].as_array().expect("prefix auxiliary lemmas").iter().map(|a| crate::elab::AuxLemma {
            name: crate::info::name(&mut e.m.st().names, &a["name"]),
            private: a["private"].as_bool().expect("private flag"), defeq: a["defeq"].as_bool().expect("defeq flag"),
        }).collect();
    });
}

pub fn goals<C: Core>(e: &mut Elab<C>, goals: &[u32]) -> String {
    if goals.is_empty() { return "no goals".into() }
    let s = e.diagnostic_goals(goals).expect("diagnostic goal pretty printing");
    s.strip_prefix("unsolved goals\n").expect("unsolved-goal message prefix").trim().to_string()
}

pub fn record<C: Core>(e: &Elab<C>, info: &crate::elab::info_tree::Info, before: String, after: String, error: Option<String>) {
    let crate::elab::info_tree::Info::Tactic { stx, goals_before, goals_after, .. } = info else { unreachable!() };
    let (pos, end) = span(stx).expect("selected source tactic range");
    RECORDER.with(|r| {
        let mut r = r.borrow_mut();
        let r = r.as_mut().expect("selected tactic recorder");
        let row = serde_json::json!({"start":pos,"end":end,"kind":e.m.st_ref().names.display(stx.kind()),
            "depth":e.info.frames.len(),
            "line":r.source[..pos as usize].matches('\n').count()+1,
            "tactic":&r.source[pos as usize..end as usize],"before":before,"after":after,
            "goalsBefore":goals_before.len(),"goalsAfter":goals_after.len(),"error":error});
        writeln!(r.file, "{row}").expect("write tactic snapshot");
        r.file.flush().expect("flush tactic snapshot");
    });
}
