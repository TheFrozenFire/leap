import Proof.Inductive.CheckedConstructorLists
import Proof.Inductive.CheckedConstructorParent
import Proof.Inductive.ConstructorPackageMetadata
import Proof.Inductive.GenerationDeclarations

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Successful ordinary generation certifies all reciprocal metadata between the original type formers and constructors directly from its accepted checks. -/
theorem generate_constructor_links {before after inds ctors recnames decls recursive reflexive}
    (h : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    (∀ i ∈ inds.val,
      i.ctors.val = (ctors.val.filter (fun c => c.induct == i.d.name)).map (·.d.name)) ∧
    (∀ c ∈ ctors.val, ∃ i ∈ inds.val, i.d.name = c.induct) := by
  unfold inductive.generate at h
  iterate 4
    obtain ⟨_, _, h⟩ := bind_eq_ok h
  iterate 6
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  obtain ⟨⟨typeResult, checker, params⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
  try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  cases typeResult with
  | Err error => simp at h
  | Ok level =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨formerResult, withFormers⟩, formers, h⟩ := bind_eq_ok h
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases formerResult with
    | Err error => simp at h
    | Ok _ =>
      iterate 3
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨ctorResult, checker'⟩, constructors, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases ctorResult with
      | Err error => simp at h
      | Ok flag => exact ⟨checked_constructor_lists formers, check_ctors_parents constructors⟩

/-- The exact ordinary-generation installation carries a source certificate for the complete type-former and constructor prefix. Recursor certificates additionally require the generated opened-field counts to agree with declared constructor counts. -/
theorem generate_constructor_metadata {before after inds ctors recnames decls recursive reflexive}
    (h : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    ∃ first names, Slice.index_usize inds 0#usize = ok first ∧
      names.val = inds.val.map (·.d.name) ∧
      PackageMetadata before.env
        (inds.val.map (formerDeclaration first.params names recursive) ++
          ctors.val.map (constructorDeclaration first.params)) ∧
      DeclarationAdditions before.env after.env
        ((inds.val.map (formerDeclaration first.params names recursive) ++
          ctors.val.map (constructorDeclaration first.params)) ++ decls.val) := by
  obtain ⟨first, names, head, order, effect, _⟩ := generate_declarations h
  obtain ⟨lists, parents⟩ := generate_constructor_links h
  exact ⟨first, names, head, order,
    constructor_package_metadata _ _ _ _ _ _ lists parents, effect⟩

end Kernel.Proof.Inductive
