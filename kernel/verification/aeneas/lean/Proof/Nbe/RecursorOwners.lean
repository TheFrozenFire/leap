import Proof.Nbe.StructuralNames

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- Every installed rule's constructor belongs to the recursor's inductive, and both declarations retain their actual installer metadata in the world. -/
theorem StructuralWorldMatches.ruleConstructor {W names en n di np ni nm nmin rules k induct rule}
    (world : StructuralWorldMatches W names en) (declared : W.decl n = some di)
    (kind : di.kind = .Recursor np ni nm nmin rules k induct) (member : rule ∈ rules.val) :
    ∃ id inp ini ctors recursive reflexive nested all cd cparams fields, W.decl induct = some id ∧
      id.kind = .Inductive inp ini ctors recursive reflexive nested all ∧ rule.ctor ∈ ctors.val ∧
      W.decl rule.ctor = some cd ∧ cd.kind = .Constructor induct cparams fields := by
  obtain ⟨d, found, info⟩ := world.declLookup declared
  obtain ⟨image, installer⟩ := world.installer
  have rawKind : d.kind = .Recursor np ni nm nmin rules k induct := info.kind.symm.trans kind
  obtain ⟨ctor, params, ctorFound, ctorKind⟩ := installer.rules n d np ni nm nmin rules k induct found rawKind rule member
  obtain ⟨parent, indices, ctors, recursive, reflexive, nested, all, parentFound, parentKind, ctorMember⟩ :=
    installer.constructors rule.ctor ctor induct params rule.nfields ctorFound ctorKind
  have lookupToWorld {key actual} (lookup : lookupDecl en.env key = ok (some actual)) :
      ∃ data, W.decl key = some data ∧ DeclInfoReads en.env actual data := by
    rcases world.decls key with ⟨actual', data, found', dataFound, read⟩ | ⟨absent, _⟩
    · cases Option.some.inj (Result.ok_injective (lookup.symm.trans found'))
      exact ⟨data, dataFound, read⟩
    · cases Result.ok_injective (lookup.symm.trans absent)
  obtain ⟨parentInfo, parentDecl, parentRead⟩ := lookupToWorld parentFound
  obtain ⟨ctorInfo, ctorDecl, ctorRead⟩ := lookupToWorld ctorFound
  exact ⟨parentInfo, params, indices, ctors, recursive, reflexive, nested, all, ctorInfo, params, rule.nfields,
    parentDecl, parentRead.kind.trans parentKind, ctorMember, ctorDecl, ctorRead.kind.trans ctorKind⟩


end Kernel.Proof.Nbe
