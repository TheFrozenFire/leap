//! Source references the mutual inductive driver publishes before elaborating any of its members.
use crate::core::Core;
use crate::elab::Elab;
use crate::meta::{R, err};
use crate::name::Name;
use crate::syntax::{Node, Syntax};
use rustc_hash::FxHashMap;
use std::rc::Rc;

struct DeclRef {
    name: Name,
    is_type: bool,
    range: Syntax,
    selection: Syntax,
    id: Syntax,
}

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn structure_ctor_name(&mut self, owner: Name, block: &Syntax) -> R<Name> {
        let force_private = self.module_file && block.arg(2).arg(0).args().iter().any(|f| f.arg(0).arg(2).has_atom("private"));
        let opt = block.arg(1);
        let (id, private) = if opt.nargs() == 0 {
            (self.m.n("mk"), force_private)
        } else {
            let ctor = opt.arg(0);
            let mods = ctor.arg(0);
            if mods.args().iter().enumerate().any(|(i, m)| i != 0 && i != 2 && m.nargs() > 0) {
                return err("structure constructor modifiers not supported yet");
            }
            let private = mods.arg(2).has_atom("private");
            if !private && force_private {
                return err("Constructor must be `private` because one or more of this structure's fields are `private`");
            }
            (ctor.arg(1).ident_name().unwrap_or(Name::ANON), private)
        };
        let name = self.m.st().names.append_scoped(owner, id);
        Ok(if private { self.mk_private_name(name) } else { name })
    }

    /// `inductiveSyntaxToView` and `checkNoInductiveNameConflicts`. The range extension
    /// uses resolved names; conflict checking compares the underlying user names.
    pub(in crate::elab) fn prepare_inductive_views(&mut self, cmds: &[Syntax], names: &[Name], coinductive: bool) -> R<bool> {
        let mut refs = Vec::new();
        for (cmd, &owner) in cmds.iter().zip(names) {
            let d = cmd.arg(1);
            let id = d.arg(1);
            let first = refs.len();
            refs.push(DeclRef {
                name: owner, is_type: true, range: Syntax::node(self.k.null, vec![cmd.arg(0), d.clone()]),
                selection: id.arg(0), id: id.clone(),
            });
            if d.kind() == self.k.structure {
                let block = d.arg(4);
                let name = self.structure_ctor_name(owner, &block)?;
                let ctor = block.arg(1).arg(0).arg(1);
                let id = if ctor.is_ident() { ctor } else { id };
                refs.push(DeclRef { name, is_type: false, range: id.clone(), selection: id.clone(), id });
            } else {
                for ctor in d.arg(4).args() {
                    let leading = ctor.arg(0);
                    let mods = ctor.arg(2);
                    if leading.nargs() > 0 && mods.arg(0).nargs() > 0 {
                        self.log_at(&leading.arg(0), crate::elab::log::Severity::Error, "Duplicate doc string".into())?;
                    }
                    self.with_ref(ctor, |me| me.check_ctor_modifiers(ctor, &mods,
                        cmd.arg(0).arg(2).has_atom("private"), d.kind() == me.k.coinductive))?;
                    let id = ctor.arg(3);
                    let name = self.user_ctor_name(owner, &id, &mods);
                    refs.push(DeclRef { name, is_type: false, range: ctor.clone(), selection: id.clone(), id });
                }
                let keyword = d.arg(3);
                if keyword.arg(0).atom_val() == Some(":=") {
                    self.lean_builtin_command("Leap.inductiveDeprecatedSyntax", "inductive syntax", false, &keyword.to_stx())?;
                }
            }
            if self.scope.meta || cmd.arg(0).has_atom("meta") {
                for decl in &refs[first..] {
                    self.mark_meta(decl.name);
                }
            }
        }
        // A range needs only its two byte offsets. Avoid transferring the whole constructor/type twice.
        let span = |s: &Syntax| Syntax::with_info(Node::Atom(Rc::from("")), s.synth_info());
        let entries: Vec<_> = refs.iter().filter(|d| d.range.head_pos().is_some()).map(|d| {
            Syntax::node(self.k.null, vec![Syntax::ident(d.name), span(&d.range), span(&d.selection)])
        }).collect();
        if !entries.is_empty() && crate::elab::lean_meta::in_file_build() {
            let ranges = Syntax::node(self.k.null, entries);
            self.lean_builtin_command("Leap.inductiveRanges", "inductive declaration ranges", false, &ranges.to_stx())?;
        }
        let kind = if coinductive { "coinductive predicate" } else { "inductive type" };
        let mut seen = FxHashMap::default();
        for d in &refs {
            let name = self.private_to_user(d.name);
            if let Some(first) = seen.insert(name, d) {
                let kinds = match (first.is_type, d.is_type) {
                    (true, true) => format!("multiple {kind}s"),
                    (false, false) => "multiple constructors".to_string(),
                    _ => format!("an {kind} and a constructor"),
                };
                let msg = format!("Cannot define {kinds} with the same name `{}`", self.m.st_ref().names.display(name));
                self.log_at(&first.id, crate::elab::log::Severity::Error, msg.clone().into())?;
                self.log_at(&d.id, crate::elab::log::Severity::Error, msg.into())?;
                return Ok(false);
            }
        }
        Ok(true)
    }
}
