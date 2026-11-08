import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- Every occupied declaration slot carries a structural name. -/
theorem WorldMatches.declaredName {W names en n} (world : WorldMatches W names en)
    (present : (W.decl n).isSome) : ∃ nm, CNameReads en.env n nm := by
  obtain ⟨info, declared⟩ := Option.isSome_iff_exists.mp present
  exact world.declName declared

/-- Every declaration reached through the environment has its installed syntax reading. -/
theorem WorldMatches.installedDecl {W names en n d} (world : WorldMatches W names en)
    (found : lookupDecl en.env n = ok (some d)) : ∃ ci, DeclReads en.t en.env d ci := by
  obtain ⟨image, installer⟩ := world.installer
  cases installer.reading with
  | image coverage slots =>
    obtain ⟨slot, _, read⟩ := forall₂_mem_left slots (List.mem_range.mpr (coverage n d found))
    cases read with
    | missing bound missing =>
      have eq : U32.ofNat n.val bound = n := UScalar.eq_of_val_eq rfl
      rw [eq, found] at missing
      cases Result.ok_injective missing
    | present bound lookup read =>
      have eq : U32.ofNat n.val bound = n := UScalar.eq_of_val_eq rfl
      rw [eq, found] at lookup
      cases Option.some.inj (Result.ok_injective lookup)
      exact ⟨_, read⟩

/-- Constructor names in a declared inductive's package have structural readings. -/
theorem WorldMatches.ctorName {W names en n d np ni ctors recursive all ctor}
    (world : WorldMatches W names en) (found : lookupDecl en.env n = ok (some d))
    (kind : d.kind = .Inductive np ni ctors recursive all) (member : ctor ∈ ctors.val) :
    ∃ nm, CNameReads en.env ctor nm := by
  obtain ⟨ci, read⟩ := world.installedDecl found
  cases read with
  | decl value kindRead =>
    rw [kind] at kindRead
    cases kindRead with
    | inductiveK _ ctorsRead =>
      obtain ⟨nm, _, read⟩ := forall₂_mem_left ctorsRead member
      exact ⟨nm, read⟩

/-- A declared constructor's owning family has an installed structural name. -/
theorem WorldMatches.constructorParentName {W names en n d parent np nf}
    (world : WorldMatches W names en) (found : lookupDecl en.env n = ok (some d))
    (kind : d.kind = .Constructor parent np nf) : ∃ nm, CNameReads en.env parent nm := by
  obtain ⟨image, installer⟩ := world.installer
  obtain ⟨p, ni, ctors, recursive, all, lookup, _⟩ := installer.constructors n d parent np nf found kind
  obtain ⟨ci, read⟩ := world.installedDecl lookup
  exact ⟨_, installer.lookup.keys parent p lookup ▸ read.name⟩

end Kernel.Proof.Nbe
