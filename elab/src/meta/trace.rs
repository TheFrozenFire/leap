//! Structured trace events retain the local and metavariable context of their message.
use super::{Meta, R, msg_data::MsgData, projection::DiagnosticContext};
use crate::elab::lean_meta::StructuredMessage;
use std::rc::Rc;

#[derive(Clone, Copy)]
pub(crate) enum Class {
    Synth,
    Apply,
    Instances,
    TryResolve,
    Answer,
    Resume,
    UnusedArgs,
    NewAnswer,
    Cache,
    Pending,
}

impl Class {
    const ALL: [Self; 10] = [
        Self::Synth, Self::Apply, Self::Instances, Self::TryResolve, Self::Answer,
        Self::Resume, Self::UnusedArgs, Self::NewAnswer, Self::Cache, Self::Pending,
    ];

    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Synth => "Meta.synthInstance",
            Self::Apply => "Meta.synthInstance.apply",
            Self::Instances => "Meta.synthInstance.instances",
            Self::TryResolve => "Meta.synthInstance.tryResolve",
            Self::Answer => "Meta.synthInstance.answer",
            Self::Resume => "Meta.synthInstance.resume",
            Self::UnusedArgs => "Meta.synthInstance.unusedArgs",
            Self::NewAnswer => "Meta.synthInstance.newAnswer",
            Self::Cache => "Meta.synthInstance.cache",
            Self::Pending => "Meta.synthPending",
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Options {
    specified: u16,
    enabled: u16,
}

impl Options {
    pub(crate) fn set(&mut self, key: &str, enabled: bool) {
        if let Some(class) = Class::ALL.into_iter().find(|c| c.name() == key) {
            let bit = 1 << class as u8;
            self.specified |= bit;
            self.enabled = (self.enabled & !bit) | if enabled { bit } else { 0 };
        }
    }

    pub(crate) fn any_enabled(self) -> bool { self.enabled != 0 }

    fn enabled(self, class: Class) -> bool {
        let bit = 1 << class as u8;
        if self.specified & bit != 0 {
            return self.enabled & bit != 0;
        }
        matches!(class, Class::Apply | Class::Instances | Class::TryResolve | Class::Answer | Class::Resume)
            && self.enabled & (1 << Class::Synth as u8) != 0
    }
}

/// Lean's trace result. Zero denotes a plain, uncollapsed trace item.
#[derive(Clone, Copy)]
pub(crate) enum Outcome {
    Message,
    Success,
    Failure,
    Error,
}

pub struct Event {
    pub(crate) class: Class,
    pub message: StructuredMessage,
    pub(crate) outcome: Outcome,
    pub children: Vec<Event>,
    pub start: u64,
    pub stop: u64,
    pub heartbeats: bool,
}

#[derive(Default)]
pub(crate) struct Journal {
    entries: Vec<Event>,
    depth: usize,
}

impl Journal {
    pub(crate) fn take(&mut self) -> Vec<Event> {
        if self.depth == 0 { std::mem::take(&mut self.entries) } else { Vec::new() }
    }
}

impl Meta {
    pub(super) fn trace_enabled(&self, class: Class) -> bool {
        self.opts.trace_meta.enabled(class)
    }

    fn trace_message(&mut self, data: MsgData) -> StructuredMessage {
        let mut roots = Vec::new();
        data.roots(&mut self.st, &mut roots);
        let context = DiagnosticContext::capture(self, &roots);
        StructuredMessage::native(context, super::Msg::Data { data: Rc::new(data), roots })
    }

    #[inline]
    pub(super) fn trace_leaf(&mut self, class: Class, message: impl FnOnce(&mut Self) -> MsgData) {
        if self.trace_enabled(class) {
            let data = message(self);
            let message = self.trace_message(data);
            self.trace_journal.entries.push(Event {
                class, message, outcome: Outcome::Message, children: Vec::new(), start: 0, stop: 0, heartbeats: false,
            });
        }
    }

    #[inline]
    pub(super) fn trace_action<T>(
        &mut self, class: Class, action: impl FnOnce(&mut Self) -> R<T>,
        header: impl FnOnce(&mut Self, &R<T>) -> (MsgData, bool),
    ) -> R<T> {
        let enabled = self.trace_enabled(class);
        let opts = self.opts;
        if !enabled && !opts.trace_profiler {
            return action(self);
        }
        let from = self.trace_journal.entries.len();
        let time = |me: &mut Self| if !opts.trace_profiler { 0 } else if opts.trace_profiler_heartbeats {
            me.heartbeats()
        } else {
            lean_rt::prims::sys::nanos()
        };
        self.trace_journal.depth += 1;
        let start = time(self);
        let result = action(self);
        let stop = time(self);
        self.trace_journal.depth -= 1;
        let unit = if opts.trace_profiler_heartbeats { 1 } else { 1_000_000 };
        if enabled || stop.saturating_sub(start) > opts.trace_profiler_threshold.saturating_mul(unit) {
            let children = self.trace_journal.entries.split_off(from);
            let (data, success) = header(self, &result);
            let message = self.trace_message(data);
            let outcome = match result {
                Err(_) => Outcome::Error,
                Ok(_) if success => Outcome::Success,
                Ok(_) => Outcome::Failure,
            };
            self.trace_journal.entries.push(Event {
                class, message, outcome, children, start, stop, heartbeats: opts.trace_profiler_heartbeats,
            });
        }
        result
    }
}
