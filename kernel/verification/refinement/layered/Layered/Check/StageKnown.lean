import Layered.Check.StageObligations

/-!
# The known constants of a later stage

Two stage captures of an inductive block read their known constants as the spellings of the known texts at their
entries. Between the entries the block only adds rows, and the name map is unchanged, so a known constant of the
later stage differs from the earlier one only where its text names one of the added rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement (arenaCell)

namespace Layered.Check

/-- A known constant read at a later entry that differs from the one at an earlier entry is an added row whose
display text is the constant's text. -/
theorem known_classify {E1 E3 : parse.Input} {k1 k3 : nbe.Known} {rows rows3 : U32 → Option env.Decl}
    {added : List U32}
    (hr1 : EnvRows E1.env rows) (hr3 : EnvRows E3.env rows3)
    (idle1 : E1.views.current = none)
    (localLen1 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash E1.views.local = ok 0#usize)
    (idle3 : E3.views.current = none)
    (localLen3 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash E3.views.local = ok 0#usize)
    (unpacked : E1.env.name_map.flat = none) (hmap : E3.env.name_map = E1.env.name_map)
    (hnt : NameTablesOK E3.env)
    (hold : ∀ n, (rows n).isSome → (rows3 n).isSome)
    (hnew : ∀ n, (rows3 n).isSome → (rows n).isSome ∨ n ∈ added)
    (hk1 : ∀ (i : Nat) text o, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o →
      parse.views.Input.spelling E1 text = ok o)
    (hk3 : ∀ (i : Nat) text o, (knownTexts.map toStr)[i]? = some text → (knownOptions k3)[i]? = some o →
      parse.views.Input.spelling E3 text = ok o) :
    ∀ (i : Nat) text o1 o3, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o1 →
      (knownOptions k3)[i]? = some o3 →
      o3 = o1 ∨ ∃ n ∈ added, o3 = some n ∧ arenaCell E3.env.names n.val = some text := by
  intro i text o1 o3 ht h1 h3
  obtain ⟨o, ho⟩ := nameGet_total unpacked text
  have ho3 : nameGet E3.env text = ok o := by unfold nameGet at ho ⊢; rw [hmap]; exact ho
  have s1 := (hk1 i text o1 ht h1).symm.trans (spelling_idle_rows hr1 idle1 localLen1 ho)
  have s3 := (hk3 i text o3 ht h3).symm.trans (spelling_idle_rows hr3 idle3 localLen3 ho3)
  cases Result.ok_injective s1
  cases Result.ok_injective s3
  cases o with
  | none => exact .inl rfl
  | some n =>
    simp only [Option.bind_some]
    by_cases h : (rows n).isSome
    · simp [h, hold n h]
    · by_cases h3' : (rows3 n).isSome
      · refine .inr ⟨n, (hnew n h3').resolve_left h, by simp [h3'], ?_⟩
        exact hnt.2.2.2.2.2.1 text n ho3
      · simp [h, h3']

end Layered.Check
