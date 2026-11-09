import Proof.Inductive.Metadata
import Proof.Inductive.DeclareSupplied

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Declarations referenced by the installer's reciprocal metadata: inductive parents and constructors. -/
def MetadataTarget (d : env.Decl) : Prop :=
  match d.kind with
  | .Inductive .. | .Constructor .. => True
  | _ => False

/-- Reciprocal metadata needs membership preservation only for inductive parents and constructors. -/
theorem MetadataLinks.mono_targets {before after : U32 → env.Decl → Prop} {id d}
    (growth : ∀ n decl, before n decl → MetadataTarget decl → after n decl)
    (h : MetadataLinks before id d) : MetadataLinks after id d := by
  unfold MetadataLinks at *
  cases hk : d.kind <;> simp only [hk] at h ⊢
  case Inductive np ni ctors recursive reflexive nested all =>
    intro ctor member
    obtain ⟨cd, nf, present, kind⟩ := h ctor member
    exact ⟨cd, nf, growth _ _ present (by simp [MetadataTarget, kind]), kind⟩
  case Constructor parent np nf =>
    obtain ⟨p, ni, ctors, recursive, reflexive, nested, all, present, kind, member⟩ := h
    exact ⟨p, ni, ctors, recursive, reflexive, nested, all, growth _ _ present (by simp [MetadataTarget, kind]), kind, member⟩
  case Recursor np ni nm minors rules k parent =>
    obtain ⟨⟨p, ctors, recursive, reflexive, nested, all, present, kind⟩, hr⟩ := h
    refine ⟨⟨p, ctors, recursive, reflexive, nested, all, growth _ _ present (by simp [MetadataTarget, kind]), kind⟩, ?_⟩
    intro rule member
    obtain ⟨ctor, params, present, kind⟩ := hr rule member
    exact ⟨ctor, params, growth _ _ present (by simp [MetadataTarget, kind]), kind⟩

/-- A replacement sequence preserves a binding whose name is absent from the replacement declarations. -/
theorem Overrides.retains_unreplaced {before after ds} (h : Overrides before after ds)
    {id d} (old : lookupDecl before id = ok (some d))
    (absent : ∀ replacement ∈ ds, replacement.name ≠ id) :
    lookupDecl after id = ok (some d) := by
  rw [lookupDecl_eq, h.lookup]
  cases found : ds.reverse.find? (fun decl => decide (decl.name = id)) with
  | none => simpa only [lookupDecl_eq, Result.ok.injEq] using old
  | some replacement =>
    have member : replacement ∈ ds := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
    have nameEq : replacement.name = id := by simpa using List.find?_some found
    exact (absent replacement member nameEq).elim

/-- Every final binding of an overwrite sequence is either an original binding or a member of its replacement list. -/
theorem Overrides.coverage {before after ds} (h : Overrides before after ds)
    {id d} (present : lookupDecl after id = ok (some d)) :
    lookupDecl before id = ok (some d) ∨ d ∈ ds ∧ d.name = id := by
  rw [lookupDecl_eq, h.lookup] at present
  cases found : ds.reverse.find? (fun decl => decide (decl.name = id)) with
  | none =>
    rw [found] at present
    exact .inl (by simpa only [lookupDecl_eq] using present)
  | some replacement =>
    rw [found] at present
    cases Option.some.inj (Result.ok_injective present)
    exact .inr ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some found),
      by simpa using List.find?_some found⟩

/-- Replacing declarations outside the metadata target kinds preserves the installer's metadata invariant when each replacement already has reciprocal links in the original environment. -/
theorem overrides_metadata {before after ds}
    (trace : Overrides before after ds) (old : MetadataInvariant before)
    (replaced : ∀ replacement ∈ ds, ∃ previous,
      lookupDecl before replacement.name = ok (some previous) ∧ ¬ MetadataTarget previous)
    (fresh : ∀ replacement ∈ ds, MetadataGood before replacement.name replacement) :
    MetadataInvariant after := by
  have growth : ∀ id d, lookupDecl before id = ok (some d) → MetadataTarget d →
      lookupDecl after id = ok (some d) := by
    intro id d present target
    apply trace.retains_unreplaced present
    intro replacement member nameEq
    obtain ⟨previous, wasPresent, notTarget⟩ := replaced replacement member
    rw [nameEq] at wasPresent
    have equal : previous = d := Option.some.inj (Result.ok_injective (wasPresent.symm.trans present))
    exact notTarget (equal ▸ target)
  intro id d present
  rcases trace.coverage present with original | ⟨member, nameEq⟩
  · exact MetadataLinks.mono_targets growth (old id d original)
  · subst id
    exact MetadataLinks.mono_targets growth (fresh d member)

end Kernel.Proof.Inductive
