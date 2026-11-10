import Proof.Inductive.AddInstallation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- The exact declaration list of the generated block: original type formers with the computed common metadata, original constructors and returned recursors. -/
def generatedDeclarationList (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (first : inductive.Ind) (names : alloc.vec.Vec U32) (recursive : Bool)
    (recursors : alloc.vec.Vec env.Decl) : List env.Decl :=
  (inds.val.map (formerDeclaration first.params names recursive) ++
    ctors.val.map (constructorDeclaration first.params)) ++ recursors.val

/-- Successful public installation has exactly the generated block's declaration effect followed by the verified supplied replacements. Its generation phase retains every declaration in the original parser input. -/
theorem add_declarations {before after value}
    (h : inductive.add before value = ok (.Ok (), after)) :
    ∃ prepared generatedState inds ctors recnames first names generated recursive reflexive nested,
    ∃ (supplied : alloc.vec.Vec inductive.Rec) (replacements : List env.Decl),
      inductive.generate_nested prepared inds ctors recnames (.Export supplied) =
        ok (.Ok (generated, recursive, reflexive, nested), generatedState) ∧
      Slice.index_usize inds 0#usize = ok first ∧
      names.val = inds.val.map (·.d.name) ∧
      (∀ former ∈ inds.val, former.recursive = recursive ∧ former.reflexive = reflexive) ∧
      DeclarationAdditions before.env generatedState.env
        (generatedDeclarationList inds ctors first names recursive generated) ∧
      suppliedDeclarations generated.val supplied.val = some replacements ∧
      PrunedOverrides generatedState.env after.env replacements generated.val ∧
      ∃ removed : List U32, (∀ n ∈ removed, ∃ d ∈ generated.val, d.name = n) ∧
      ∀ n, lookupDecl after.env n =
        if n ∈ removed then ok none else match replacements.reverse.find? (fun d => decide (d.name = n)) with
        | some d => ok (some d)
        | none => match (generatedDeclarationList inds ctors first names recursive generated).find?
            (fun d => decide (d.name = n)) with
          | some d => ok (some d)
          | none => lookupDecl before.env n := by
  obtain ⟨prepared, generatedState, verified, inds, ctors, recnames, supplied, sourceNames,
    generated, recursive, reflexive, nested, used, replacements, generation, verification,
    validation, suppliedDecls, overrides, flags, present, baseline, preparation⟩ := add_installation h
  obtain ⟨first, names, head, namesEq, effect, _⟩ := generate_nested_declarations generation
  have additions : DeclarationAdditions before.env generatedState.env
      (generatedDeclarationList inds ctors first names recursive generated) :=
    effect.maps (fun n => by unfold lookupDecl; rw [baseline]) (fun _ => rfl)
  refine ⟨prepared, generatedState, inds, ctors, recnames, first, names, generated,
    recursive, reflexive, nested, supplied, replacements, generation, head, namesEq,
    flags, additions, suppliedDecls, overrides, ?_⟩
  obtain ⟨installed, removed, replaced, pruned, sources⟩ := overrides
  refine ⟨removed, sources, ?_⟩
  intro n
  rw [pruned n, replaced.lookup n, additions.lookup n]
  rfl

end Kernel.Proof.Inductive
