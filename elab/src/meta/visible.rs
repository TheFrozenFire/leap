//! Per-module environments: a declaration of module M sees the constants and entries of M and its import closure,
//! what a build of M sees.
use super::Meta;
use crate::info::ALWAYS;
use crate::name::Name;

impl Meta {
    /// Whether the current declaration sees entries module `m` added.
    #[inline]
    pub fn visible_module(&self, m: u32) -> bool {
        m == ALWAYS || self.visible.as_ref().is_none_or(|v| v.contains(m))
    }
    /// The constant named `n` as the current declaration sees it (with `--module-env`, as a build of its module
    /// does: maybe not at all, or as an axiom), without noting the lookup as `find` does.
    #[inline]
    pub(crate) fn seen(&self, n: Name) -> Option<&crate::env::Const> {
        let (i, c) = self.env.get_indexed(n)?;
        match &self.visible {
            None => Some(c),
            Some(v) => self.module_seen(v, i, c),
        }
    }
    /// Out of line, so that `find` stays small where every caller inlines it.
    #[inline(never)]
    fn module_seen<'a>(&'a self, v: &crate::modules::ModuleSet, i: usize, c: &'a crate::env::Const) -> Option<&'a crate::env::Const> {
        self.modules.as_ref().expect("modules").as_seen(v, i, c)
    }
    /// The modules the current declaration sees (after `enter_module`), each with whether it sees the module's private
    /// part: Lean code run for it sees their entries at that level.
    pub fn module_view(&self) -> Vec<(Name, bool)> {
        self.modules.as_ref().expect("modules").view(self.visible.as_ref().expect("module_view before enter_module"))
    }
    /// Elaborate the following declarations as declarations of `module`: see only its import closure and itself.
    /// Cross-declaration results that depend on what is visible (instance answers and candidates) are dropped.
    pub fn enter_module(&mut self, module: Name) {
        let modules = self.modules.as_ref().expect("enter_module without the snapshot's modules");
        let m = modules.index(module).unwrap_or_else(|| panic!("module {} not in the environment", self.st.names.display(module)));
        let visible = modules.visible(m);
        if self.visible.as_ref() == Some(&visible) {
            return;
        }
        // The view is over the environment's instances: the scope's local ones go first, and the next declaration
        // sets its own.
        self.set_local_instances(&[]);
        self.info.view(|m| m == ALWAYS || visible.contains(m));
        self.visible = Some(visible);
        self.inst_trie = std::mem::take(&mut self.info.inst_trie);
        self.prepare_instance_indexes();
        self.xcache.clear_answers();
        self.xcands.clear();
    }
}
