import Proof.Inductive.Install
import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

set_option backward.isDefEq.respectTransparency false

/-- A structural name reading occupies its name-arena slot. -/
theorem cname_index_bound {environment handle nm}
    (reading : CNameReads environment handle nm) :
    handle.val < (arenaData environment.name_keys).length := by
  obtain ⟨nm, read, _⟩ := reading
  cases read with
  | root stored => exact (List.getElem?_eq_some_iff.mp stored).1
  | str stored _ _ => exact (List.getElem?_eq_some_iff.mp stored).1
  | num stored _ _ => exact (List.getElem?_eq_some_iff.mp stored).1

private theorem list_related_exists {α β : Type} (relation : α → β → Prop) (xs : List α)
    (existsRight : ∀ x ∈ xs, ∃ y, relation x y) :
    ∃ ys, List.Forall₂ relation xs ys := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨y, related⟩ := existsRight x (by simp)
    obtain ⟨ys, relations⟩ := ih (fun x member => existsRight x (by simp [member]))
    exact ⟨y :: ys, .cons related relations⟩

/-- Complete readings of the actual declaration lookup construct its canonical
image and coherent denotation lookup. The image follows name-arena order;
there is no assumption that a target image or installer invariant exists. -/
theorem declaration_image_exists {terms environment}
    (storage : ArenaWF environment.name_keys)
    (nodes : ArenaWF terms.scope.nodes) (levels : ArenaWF terms.u.levels)
    (valid : DeclarationLookupValid environment)
    (displayStorage : ArenaWF environment.names)
    (bound : (arenaData environment.name_keys).length ≤ U32.max + 1)
    (keys : ∀ handle raw, lookupDecl environment handle = ok (some raw) → raw.name = handle)
    (names : ∀ a b nm, CNameReads environment a nm → CNameReads environment b nm → a = b)
    (readable : ∀ handle raw, lookupDecl environment handle = ok (some raw) →
      ∃ declaration, DeclReads terms environment raw declaration) :
    ∃ image, EnvironmentReads terms environment image ∧ LookupCoherent terms environment image := by
  have coverage : ∀ handle raw, lookupDecl environment handle = ok (some raw) →
      handle.val < (arenaData environment.name_keys).length := by
    intro handle raw found
    obtain ⟨declaration, reading⟩ := readable handle raw found
    have occupied := cname_index_bound reading.name
    simpa only [keys handle raw found] using occupied
  have slotsExist : ∀ index ∈ List.range (arenaData environment.name_keys).length,
      ∃ slot, SlotReads terms environment index slot := by
    intro index member
    have within : index < (arenaData environment.name_keys).length := List.mem_range.mp member
    have fitting : index ≤ UScalar.cMax .U32 := by scalar_tac
    let handle := U32.ofNat index fitting
    obtain ⟨slot, found⟩ := valid handle
    cases slot with
    | none => exact ⟨none, .missing fitting (found)⟩
    | some raw =>
      have lookup : lookupDecl environment handle = ok (some raw) := found
      obtain ⟨declaration, reading⟩ := readable handle raw lookup
      exact ⟨some declaration, .present fitting lookup reading⟩
  obtain ⟨slots, readings⟩ := list_related_exists (SlotReads terms environment) _ slotsExist
  let image : ConLeche.Env := ⟨slots.filterMap id, projectionTables (slots.filterMap id)⟩
  have imageReading : EnvironmentReads terms environment image := .image coverage readings
  refine ⟨image, imageReading, keys, names, ?_, storage, nodes, levels, valid, displayStorage⟩
  intro declaration member other included same
  obtain ⟨handle, raw, found, reading⟩ := (imageReading.mem_iff declaration).mp member
  obtain ⟨otherHandle, otherRaw, otherFound, otherReading⟩ := (imageReading.mem_iff other).mp included
  have firstName : CNameReads environment handle declaration.name := keys handle raw found ▸ reading.name
  have otherName : CNameReads environment otherHandle declaration.name := by
    rw [same]
    exact keys otherHandle otherRaw otherFound ▸ otherReading.name
  have handles := names handle otherHandle declaration.name firstName otherName
  subst otherHandle
  have rawEq := Option.some.inj (Result.ok_injective (found.symm.trans otherFound))
  subst otherRaw
  exact reading.functional otherReading

/-- An occupied raw declaration has a complete reading in a canonical image. -/
theorem environment_read_lookup {terms environment image handle raw}
    (reading : EnvironmentReads terms environment image)
    (found : lookupDecl environment handle = ok (some raw)) :
    ∃ declaration, DeclReads terms environment raw declaration := by
  cases reading with
  | image coverage slots =>
    obtain ⟨slot, _, related⟩ := forall₂_mem_left slots (List.mem_range.mpr (coverage handle raw found))
    cases related with
    | missing bound absent =>
      have same : U32.ofNat handle.val bound = handle := UScalar.eq_of_val_eq rfl
      rw [same, found] at absent
      cases Result.ok_injective absent
    | present bound present read =>
      have same : U32.ofNat handle.val bound = handle := UScalar.eq_of_val_eq rfl
      rw [same, found] at present
      cases Option.some.inj (Result.ok_injective present)
      exact ⟨_, read⟩

/-- A canonical image bounds every index in its name arena by the runtime name
representation, including slots containing no declaration. -/
theorem environment_read_name_bound {terms environment image}
    (reading : EnvironmentReads terms environment image) :
    (arenaData environment.name_keys).length ≤ U32.max + 1 := by
  cases reading with
  | image coverage readings =>
    by_contra tooLong
    have member : U32.max + 1 ∈ List.range (arenaData environment.name_keys).length :=
      List.mem_range.mpr (by omega)
    obtain ⟨slot, _, related⟩ := forall₂_mem_left readings member
    cases related with
    | missing fitting _ => scalar_tac
    | present fitting _ _ => scalar_tac

end Kernel.Proof.Inductive
