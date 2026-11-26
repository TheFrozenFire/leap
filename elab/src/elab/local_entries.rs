//! A scope's local entries (Lean's local entries of scoped environment extensions, its activated namespaces), each in
//! the environment layer it was taken in (`crate::record::RecordLayer`). Lean keeps them in the environment, so Lean code
//! that goes back to an environment without them drops them; the native scope drops the entries of the layers Lean code
//! dropped (`Elab::drop_scope_layers`).
use crate::record::{MODULE_LAYER, RecordLayer};
use std::rc::Rc;

#[derive(Clone, Debug)]
pub struct LocalEntries<T> {
    items: Rc<Vec<T>>,
    /// The layer of each item, empty while every item is the module's.
    layers: Rc<Vec<RecordLayer>>,
}

impl<T> Default for LocalEntries<T> {
    fn default() -> Self {
        LocalEntries { items: Rc::new(Vec::new()), layers: Rc::new(Vec::new()) }
    }
}

impl<T> std::ops::Deref for LocalEntries<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.items
    }
}

impl<T: Clone> LocalEntries<T> {
    /// The module's entries `items`.
    pub fn of_module(items: Vec<T>) -> Self {
        LocalEntries { items: Rc::new(items), layers: Rc::new(Vec::new()) }
    }

    /// The entries as one shared vector.
    pub fn shared(&self) -> &Rc<Vec<T>> {
        &self.items
    }

    pub fn push(&mut self, x: T, layer: RecordLayer) {
        if layer != MODULE_LAYER || !self.layers.is_empty() {
            if self.layers.is_empty() {
                self.layers = Rc::new(vec![MODULE_LAYER; self.items.len()]);
            }
            Rc::make_mut(&mut self.layers).push(layer);
        }
        Rc::make_mut(&mut self.items).push(x);
    }

    /// The entries from the `n`th on.
    pub fn since(&self, n: usize) -> Self {
        let layers = if self.layers.is_empty() { Vec::new() } else { self.layers[n..].to_vec() };
        LocalEntries { items: Rc::new(self.items[n..].to_vec()), layers: Rc::new(layers) }
    }

    /// Add the entries of `other` after these.
    pub fn append(&mut self, other: &Self) {
        for (i, x) in other.items.iter().enumerate() {
            self.push(x.clone(), other.layers.get(i).copied().unwrap_or(MODULE_LAYER));
        }
    }

    /// The entries `keep` accepts, each in its layer.
    pub fn filtered(&self, keep: impl Fn(&T) -> bool) -> Self {
        let mut out = Self::default();
        for (i, x) in self.items.iter().enumerate() {
            if keep(x) {
                out.push(x.clone(), self.layers.get(i).copied().unwrap_or(MODULE_LAYER));
            }
        }
        out
    }

    /// Take out the entries of the layers `dropped` says Lean code dropped.
    pub fn drop_layers(&mut self, dropped: &dyn Fn(RecordLayer) -> bool) {
        if !self.layers.iter().any(|&l| dropped(l)) {
            return;
        }
        let (items, layers): (Vec<T>, Vec<RecordLayer>) =
            self.items.iter().cloned().zip(self.layers.iter().copied()).filter(|&(_, l)| !dropped(l)).unzip();
        let layers = if layers.iter().all(|&l| l == MODULE_LAYER) { Vec::new() } else { layers };
        *self = LocalEntries { items: Rc::new(items), layers: Rc::new(layers) };
    }
}

impl<C: crate::core::Core> super::Elab<C> {
    /// Activate namespace `ns` in the scope, in the current environment layer.
    pub(crate) fn scope_open(&mut self, ns: crate::name::Name) {
        let layer = self.m.local_entry_layer();
        self.scope.open_namespace(ns, self.m.info(), layer);
        self.m.set_reducibility_scope(self.scope.red_scope.shared());
    }

    pub(super) fn scope_reducibility(&mut self, name: crate::name::Name, status: crate::info::Red) {
        let entry = crate::info::RedScopeEvent {
            after: self.m.info().red.extra_len(), change: crate::info::RedScopeChange::Local(name, status),
        };
        self.scope.red_scope.push(entry, self.m.local_entry_layer());
        self.m.set_reducibility_scope(self.scope.red_scope.shared());
    }

    /// An operation on the scope's active instances, in the current environment layer.
    pub(crate) fn scope_instance_event(&mut self, action: crate::info::InstanceScopeAction) {
        let layer = self.m.local_entry_layer();
        self.scope.instance_event(self.m.info(), action, layer);
    }

    /// Take the local entries of the environment layers `dropped` says Lean code dropped out of the scope stack, as
    /// they leave the scoped extension states of the environments that had them. The engine takes the scope up at
    /// its next `Scope::sync`.
    pub(crate) fn drop_scope_layers(&mut self, dropped: &dyn Fn(RecordLayer) -> bool) {
        self.scope.drop_layers(dropped);
        for outer in &mut self.scopes {
            outer.saved.drop_layers(dropped);
        }
        self.m.set_reducibility_scope(self.scope.red_scope.shared());
    }

    /// Take the syntax the environment layers `dropped` says Lean code dropped declared out: their global and scoped
    /// native macros, and their parser changes out of the command's parser effects and the parser state
    /// (`ParserFrontend::drop_layers`), as they leave the macro attribute's and the parser extension's states.
    pub(crate) fn drop_syntax_layers(&mut self, dropped: &dyn Fn(RecordLayer) -> bool) -> Result<(), String> {
        self.module_macros.drop_layers(dropped);
        if self.effects.parser.iter().any(|p| dropped(p.layer())) {
            self.effects.parser.retain(|p| !dropped(p.layer()));
        }
        let Some(mut frontend) = self.parser_frontend.take() else { return Ok(()) };
        let r = frontend.drop_layers(self, dropped);
        self.parser_frontend = Some(frontend);
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn entries_leave_with_their_layers() {
        let mut e = LocalEntries::default();
        e.push(1, 3);
        e.push(2, MODULE_LAYER);
        e.push(3, 4);
        assert_eq!(&*e.since(1), &[2, 3]);
        e.drop_layers(&|l| l == 3);
        assert_eq!(&*e, &[2, 3]);
        e.drop_layers(&|l| l == 4);
        assert_eq!(&*e, &[2]);
        e.push(5, MODULE_LAYER);
        e.drop_layers(&|_| true);
        assert_eq!(&*e, &[2, 5]);
    }
}
