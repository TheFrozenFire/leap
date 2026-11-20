//! Command messages in emission order, shared by native and interpreted elaboration.
use super::{Elab, lean_meta::LeanMessage};
use crate::{core::Core, meta::{Ex, R}, syntax::Syntax};
use std::rc::Rc;

pub(crate) use crate::meta::ErrMsg as MessageData;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Severity { Information, Warning, Error }

impl Severity {
    fn label(self) -> &'static str {
        match self { Self::Information => "info", Self::Warning => "warning", Self::Error => "error" }
    }
}

pub(super) struct Message {
    pub severity: Severity,
    pub line: usize,
    pub column: usize,
    pub text: String,
    pub lean: Option<LeanMessage>,
}

/// Saving a branch shares the log. A later restore can revisit either branch.
#[derive(Default, Clone)]
pub(super) struct MessageLog(Option<Rc<Entries>>);

#[derive(Default, Clone)]
struct Entries {
    items: im::Vector<Rc<Message>>,
    errors: usize,
}

impl MessageLog {
    pub fn len(&self) -> usize { self.0.as_ref().map_or(0, |log| log.items.len()) }
    fn has_errors(&self) -> bool { self.0.as_ref().is_some_and(|log| log.errors != 0) }

    pub fn push(&mut self, message: Message) {
        let log = Rc::make_mut(self.0.get_or_insert_with(Default::default));
        log.errors += usize::from(message.severity == Severity::Error);
        log.items.push_back(Rc::new(message));
    }

    pub fn iter_from(&self, from: usize) -> impl Iterator<Item = &Rc<Message>> {
        self.0.iter().flat_map(move |log| log.items.iter().skip(from))
    }

    pub fn has_errors_since(&self, from: usize) -> bool {
        self.has_errors() && (from == 0 || self.iter_from(from).any(|m| m.severity == Severity::Error))
    }

    pub fn errors_since(&self, from: usize) -> Vec<String> {
        if !self.has_errors() { return Vec::new(); }
        self.iter_from(from)
            .filter(|m| m.severity == Severity::Error).map(|m| m.text.clone()).collect()
    }

    pub fn take_since(&mut self, from: usize) -> impl Iterator<Item = Rc<Message>> {
        let items = match self.0.as_mut() {
            None => None,
            Some(_) if from == 0 => self.0.take().map(|log| Rc::unwrap_or_clone(log).items),
            Some(log) => {
                let log = Rc::make_mut(log);
                let items = log.items.split_off(from);
                log.errors -= items.iter().filter(|m| m.severity == Severity::Error).count();
                Some(items)
            }
        };
        items.into_iter().flatten()
    }
}

impl<C: Core> Elab<C> {
    pub(crate) fn get_ref(&self) -> &Syntax { &self.reference }

    #[inline]
    pub(super) fn with_ref<T>(&mut self, reference: &Syntax, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let outer = reference.head_pos().map(|_| std::mem::replace(&mut self.reference, reference.clone()));
        let mut result = f(self);
        if let Err(Ex::Error(msg)) = &mut result {
            msg.set_ref(&self.reference);
        }
        if let Some(r) = outer { self.reference = r; }
        result
    }

    pub(crate) fn has_errors(&self) -> R<bool> {
        super::lean_meta::has_errors(self)
    }

    pub(crate) fn log_at(&mut self, reference: &Syntax, severity: Severity, msg: MessageData) -> R<()> {
        let reference = if reference.head_pos().is_some() { reference } else { self.get_ref() }.clone();
        self.emit_message(&reference, severity, msg)
    }

    pub(crate) fn log_exception(&mut self, ex: &Ex) -> R<()> {
        let msg: MessageData = match ex {
            Ex::Abort => return Ok(()),
            Ex::Error(msg) => msg.clone(),
            Ex::Postpone => "internal exception: postpone".into(),
            Ex::Stuck => "internal exception: isDefEqStuck".into(),
            Ex::AutoBound(_) => "internal exception: autoBoundImplicit".into(),
        };
        let reference = msg.reference().unwrap_or(self.get_ref()).clone();
        self.log_at(&reference, Severity::Error, msg)
    }

    pub(crate) fn command_logged_errors(&mut self) -> Vec<String> {
        let errors = self.messages.errors_since(0);
        self.module_messages.extend(self.messages.take_since(0)
            .map(|m| format!("{}:{}: {}: {}", m.line, m.column, m.severity.label(), m.text)));
        errors
    }

    pub(crate) fn logged_errors_message(&mut self) -> String {
        let errors = self.command_logged_errors();
        if errors.is_empty() { "elaboration aborted".into() } else { errors.join("\n") }
    }

    pub(crate) fn take_module_messages(&mut self) -> Vec<String> {
        self.command_logged_errors();
        std::mem::take(&mut self.module_messages)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, meta::Meta};

    fn elab() -> Elab<Meta> {
        Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Default::default()))
    }

    #[test]
    fn a_positionless_head_token_uses_the_enclosing_reference() {
        use crate::syntax::{Info, Node};
        let mut el = elab();
        let positioned = Syntax::with_info(Node::Atom("x".into()), Info::Synth { pos: 7, end: 8, canonical: true });
        let expanded = Syntax::node(crate::name::Name::ANON, vec![Syntax::atom("generated"), positioned.clone()]);
        assert_eq!(expanded.head_pos(), None);
        el.with_ref(&positioned, |el| el.with_ref(&expanded, |el| {
            assert_eq!(el.get_ref().head_pos(), Some(7));
            Ok(())
        })).unwrap();
        assert_eq!(el.get_ref().head_pos(), None);
    }

    #[test]
    fn saved_branches_keep_their_own_messages_and_failure_state() {
        let mut el = elab();
        let r = Syntax::missing();
        el.log_at(&r, Severity::Information, "first".into()).unwrap();
        let base = el.save_elab();
        el.log_at(&r, Severity::Error, "discard".into()).unwrap();
        let failed = el.save_elab();
        el.restore_elab(&base);
        assert!(!el.has_errors().unwrap());
        el.log_at(&r, Severity::Warning, "keep".into()).unwrap();
        let good = el.save_elab();
        el.restore_elab(&failed);
        assert_eq!(el.command_logged_errors(), ["discard"]);
        el.take_module_messages();
        el.restore_elab(&good);
        el.log_exception(&Ex::Abort).unwrap();
        assert_eq!(el.take_module_messages(), ["1:0: info: first", "1:0: warning: keep"]);
    }

}
