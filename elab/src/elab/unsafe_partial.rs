//! Lean's `addAndCompileUnsafe` and `addAndCompilePartialRec` (`PreDefinition/Basic.lean`): a recursive `unsafe`
//! definition added as itself, and the `f._unsafe_rec` definition the compiler runs for a `partial` definition and for
//! one by structural or well-founded recursion, the clique's recursive calls renamed to their `_unsafe_rec`.
use super::Elab;
use super::decl::{AuxDecl, AuxKind, DeclKind, Elaborated};
use super::predef::{ComputeKind, PreDef};
use crate::core::Core;
use crate::env::Hints;
use crate::expr::E;
use crate::meta::R;
use crate::name::Name;

impl<C: Core> Elab<C> {
    /// `addAndCompileUnsafe`: each pre-definition a definition with opaque hints, unsafe; the one named `target` is
    /// the declaration's own.
    pub(super) fn add_and_compile_unsafe(&mut self, clique: &[PreDef], target: Name) -> R<Option<Elaborated>> {
        let names: Vec<_> = clique.iter().map(|p| p.name).collect();
        let all = crate::env::Block::of(names[0], names.clone());
        let mut out = None;
        for p in clique {
            let value = self.erase_rec_app_syntax(p.value);
            let kind = AuxKind::Def(Hints::Opaque);
            let exported = self.clique_export(p.name, kind, clique.len());
            if p.name == target {
                out = Some(Elaborated { all: all.clone(), lparams: p.lparams.clone(), ty: p.ty, value, kind: p.kind, aux_before: self.aux_decls.len(), hints: Some(Hints::Opaque), exported, groups: Vec::new() });
            } else {
                self.add_aux_decl(AuxDecl { name: p.name, lparams: p.lparams.clone(), ty: p.ty, value, kind, exported, unsafe_: true, partial: false, all: all.clone() }, None, None);
            }
        }
        // One mutual declaration: one `addDecl`, one `compileDecl`.
        self.fork_on_add(AuxKind::Def(Hints::Opaque), true);
        self.compile_predefinition(&names);
        Ok(out)
    }

    /// `addAndCompilePartialRec`: when code is generated for every pre-definition (none a theorem or
    /// `noncomputable`), `f._unsafe_rec` for each, its value the pre-definition's with the clique's constants renamed
    /// to their `_unsafe_rec`.
    pub(super) fn add_and_compile_partial_rec(&mut self, clique: &[PreDef]) -> R<()> {
        if !clique.iter().all(|p| p.kind != DeclKind::Theorem && p.modifiers.compute_kind != ComputeKind::Noncomputable) {
            return Ok(());
        }
        let names: Vec<Name> = clique.iter().map(|p| p.name).collect();
        let recs: Vec<Name> = names.iter().map(|&n| self.m.st().names.str(n, "_unsafe_rec")).collect();
        for (p, &rec) in clique.iter().zip(&recs) {
            let value = self.m.st().replace(p.value, &mut |st, e, _| match st.get(e) {
                E::Const(n, us) => names.iter().position(|&m| m == n).map(|i| st.cnst_l(recs[i], us)),
                _ => None,
            });
            let value = self.erase_rec_app_syntax(value);
            self.add_aux_decl(AuxDecl { name: rec, lparams: p.lparams.clone(), ty: p.ty, value, kind: AuxKind::Def(Hints::Opaque), exported: self.clique_export(rec, AuxKind::Def(Hints::Opaque), clique.len()), unsafe_: false, partial: true, all: crate::env::Block::of(rec, recs.clone()) }, None, None);
        }
        // `addAndCompileUnsafe`: one mutual declaration, one `addDecl` and one `compileDecl`.
        self.fork_on_add(AuxKind::Def(Hints::Opaque), true);
        self.compile_predefinition(&recs);
        Ok(())
    }
}
