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
    /// Elaborate the following declarations as declarations of `module`: see only its import closure and itself.
    /// Cross-declaration results that depend on what is visible (instance answers and candidates) are dropped.
    pub fn enter_module(&mut self, module: Name) {
        let modules = self.modules.as_ref().expect("enter_module without the snapshot's modules");
        let m = modules.index(module).unwrap_or_else(|| panic!("module {} not in the environment", self.st.names.display(module)));
        let visible = modules.visible(m);
        if self.visible.as_ref() == Some(&visible) {
            return;
        }
        self.info.view(|m| m == ALWAYS || visible.contains(m));
        self.visible = Some(visible);
        self.inst_trie = std::mem::take(&mut self.info.inst_trie);
        self.prepare_instance_indexes();
        self.xcache.clear_answers();
        self.xcands.clear();
    }
}
