//! Set up declaration resolution for stock imports.

use super::Input;
use crate::check::Result;
use crate::parse::artifact::Digest;
use crate::storage::{Base, Map};
use crate::term::Name;
use std::sync::Arc;

impl Input {
    /// Generated recursors are formed from their inductive's actual name.
    #[cfg(test)]
    pub(crate) fn plan_bootstrap_recursor(
        &mut self,
        display: Name,
        formers: &rustc_hash::FxHashMap<Name, usize>,
    ) {
        let crate::env::NameKey::Str(display_parent, suffix) = self.env.name_key(display) else { return };
        let Some(&nested) = formers.get(display_parent) else { return };
        let suffix = suffix.clone();
        if suffix.as_ref() != "rec"
            && !suffix.strip_prefix("rec_").is_some_and(|s| !s.starts_with('0')
                && s.bytes().all(|b| b.is_ascii_digit())
                && s.parse::<usize>().is_ok_and(|i| i <= nested))
        {
            return;
        }
        let parent = self.visible_constant(*display_parent);
        let actual = self.env.str_name(parent, &suffix);
        if self.views.local.get(&display) != Some(&actual) {
            self.views.local.insert(display, actual);
            self.views.generation += 1;
        }
    }

    /// A loaded image's layout, which its reader requires: [`Self::bootstrap_layout_writable`], and no module named
    /// besides those of `sections`.
    pub(crate) fn bootstrap_layout_matches(&self, sections: &[(u32, Digest)]) -> bool {
        self.views.native_modules.len() == sections.len() && self.bootstrap_layout_writable(sections)
    }

    /// Whether an image of the input records exactly the modules of `sections`, which an image's writer requires: no
    /// base modules, none entered now, the modules entered and installed exactly those of `sections` in replay order,
    /// each named, and every declaration owned by one. Other modules may be named ([`Input::name_native_module`]): a
    /// build names all of its own before their sections come. No row of the image refers to them, and the image's
    /// reader names them again after loading it.
    pub(crate) fn bootstrap_layout_writable(&self, sections: &[(u32, Digest)]) -> bool {
        self.views.base == 0
            && self.views.current.is_none()
            && sections.iter().all(|(module, _)| self.views.native_modules.contains_key(module))
            && self.views.modules.len() == sections.len()
            && self.views.artifacts.len() == sections.len()
            && !self.has_unowned_declarations()
            && sections.iter().enumerate().all(|(ordinal, (module, _))| {
                self.views
                    .modules
                    .get(module)
                    .is_some_and(|&n| n as usize == ordinal)
            })
    }

    pub(crate) fn restore_bootstrap_module(
        &mut self,
        module: u32,
        name: &str,
        direct: &[u32],
    ) -> Result<u32> {
        self.name_native_module(module, name)?;
        self.views.add_module(module, name, direct)
    }

    pub(crate) fn restore_bootstrap_declaration(
        &mut self,
        index: &mut [u32],
        owners: &mut Vec<(Name, u32)>,
        rows: &mut Vec<(Name, (u32, u32))>,
        module: u32,
        row: u32,
        name: Name,
        display: Name,
    ) -> Result<()> {
        let Some(slot) = index.get_mut(name as usize) else {
            return Err("kernel bootstrap image row out of bounds".into());
        };
        if *slot != 0 {
            return Err("duplicate declaration in kernel bootstrap image".into());
        }
        let entry = u32::try_from(owners.len() + 1)
            .map_err(|_| "kernel bootstrap image declaration count overflow")?;
        *slot = entry;
        owners.push((name, module));
        rows.push((name, (module, row)));
        if name != display {
            let mut copies = match self.views.copies.get(&display) {
                Some(copies) => copies.clone(),
                None => {
                    self.views.repeated.push(display);
                    // Replay registers declarations in row order. The mapped
                    // environment includes later rows, so use the owners seen so far.
                    if index.get(display as usize).is_some_and(|&s| s != 0) {
                        vec![display]
                    } else {
                        Vec::new()
                    }
                }
            };
            copies.push(name);
            self.views.copies.insert(display, copies);
            self.views.copy_of.insert(name, display);
        } else if let Some(copies) = self.views.copies.get(&display) {
            let mut copies = copies.clone();
            if !copies.contains(&name) {
                copies.push(name);
                self.views.copies.insert(display, copies);
            }
        }
        Ok(())
    }

    pub(crate) fn finish_bootstrap_declarations(
        &mut self,
        index: Vec<u32>,
        mut owners: Vec<(Name, u32)>,
        mut rows: Vec<(Name, (u32, u32))>,
    ) {
        let index = Arc::new(index);
        let mut owner_base = Base::new();
        owner_base.append(&mut owners);
        let mut row_base = Base::new();
        row_base.append(&mut rows);
        self.views.owner = Map::from_dense(owner_base, Arc::clone(&index));
        self.views.declaration_rows = Map::from_dense(row_base, index);
        self.forget_fingerprints();
    }
}
