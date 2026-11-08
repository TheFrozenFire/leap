import Proof.Inductive.RestorationReading
import Proof.Inductive.IteratorFind

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- First-match searches agree through a pointwise reading: both are absent, or their selected entries satisfy the same reading. -/
def FindReading (relation : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some raw, some value => relation raw value
  | _, _ => False

/-- Pointwise agreement of pure predicates transfers first-match lookup, including its absent case. -/
theorem find_reading {relation : α → β → Prop} {raw : List α} {values : List β}
    (reading : List.Forall₂ relation raw values) (left : α → Bool) (right : β → Bool)
    (tests : ∀ a b, relation a b → left a = right b) :
    FindReading relation (raw.find? left) (values.find? right) := by
  induction reading with
  | nil => trivial
  | cons entry _ ih =>
    simp only [List.find?_cons, tests _ _ entry]
    split
    · exact entry
    · exact ih

/-- Equal structural names have equal raw handles in a canonical name arena. -/
theorem cname_handle_eq {environment left right a b}
    (names : Levels.NamesInjective environment.name_keys)
    (leftRead : CNameReads environment left a) (rightRead : CNameReads environment right b)
    (equal : a = b) : left = right := by
  obtain ⟨ln, leftRead, leftEq⟩ := leftRead
  obtain ⟨rn, rightRead, rightEq⟩ := rightRead
  exact names _ _ _ _ leftRead rightRead (leftEq.symm.trans (equal.trans rightEq))

/-- Raw name-handle equality and structural-name equality make the same lookup decision. -/
theorem cname_equality_test {environment left right a b}
    (names : Levels.NamesInjective environment.name_keys)
    (leftRead : CNameReads environment left a) (rightRead : CNameReads environment right b) :
    decide (left = right) = (a == b) := by
  by_cases same : left = right
  · subst right
    have equal := leftRead.functional rightRead
    simp [equal]
  · have different : a ≠ b := fun equal => same (cname_handle_eq names leftRead rightRead equal)
    simp [same, different]

/-- Recursor renaming selects precisely the mathematical map's first matching source name. -/
theorem RestorationReading.recursor_find {terms environment locals nested recmap m handle nm}
    (model : RestorationReading terms environment locals nested recmap m)
    (nameRead : CNameReads environment handle nm) :
    FindReading (fun raw names =>
      CNameReads environment raw.1 names.1 ∧ CNameReads environment raw.2 names.2)
      (recmap.val.find? (fun p => decide (p.1 = handle)))
      (m.recursors.find? (fun p => p.1 == nm)) :=
  find_reading model.recursors _ _ (fun _ _ r => cname_equality_test model.names r.1 nameRead)

/-- Family-template lookup uses the same first matching auxiliary in both representations. -/
theorem RestorationReading.family_find {terms environment locals nested recmap m handle nm}
    (model : RestorationReading terms environment locals nested recmap m)
    (nameRead : CNameReads environment handle nm) :
    FindReading (fun raw family => raw.1 ≠ 0#u32 ∧
      CNameReads environment raw.1 family.auxiliary ∧ ExprReads terms environment locals raw.2 family.body)
      (nested.mapping.val.find? (fun p => decide (p.1 = handle)))
      (m.families.find? (fun f => f.auxiliary == nm)) :=
  find_reading model.families _ _ (fun _ _ r => cname_equality_test model.names r.2.1 nameRead)

/-- Constructor-template lookup agrees with the mathematical constructor substitution. -/
theorem RestorationReading.constructor_find {terms environment locals nested recmap m handle nm}
    (model : RestorationReading terms environment locals nested recmap m)
    (nameRead : CNameReads environment handle nm) :
    FindReading (fun raw ctor => raw.2.2 ≠ 0#u32 ∧ CNameReads environment raw.1 ctor.auxiliary ∧
      CNameReads environment raw.2.1 ctor.original ∧ CNameReads environment raw.2.2 ctor.family)
      (nested.ctor_mapping.val.find? (fun p => decide (p.1 = handle)))
      (m.constructors.find? (fun c => c.auxiliary == nm)) :=
  find_reading model.constructors _ _ (fun _ _ r => cname_equality_test model.names r.2.1 nameRead)

end Kernel.Proof.Inductive
