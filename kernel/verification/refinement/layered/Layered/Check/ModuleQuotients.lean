import Layered.Check.QuotientCalls
import Layered.Session.ValidateKind

/-! # Quotient display names and the successful member exclusion check -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Leap.Refinement.Terms Layered.Terms Layered.Session

namespace Layered.Check

private theorem NameTablesOK.key_unique {ev : env.Environment} (tables : NameTablesOK ev)
    {a b : U32} {key : env.NameKey}
    (one : arenaCell ev.name_keys a.val = some key)
    (two : arenaCell ev.name_keys b.val = some key) : a = b := by
  obtain ⟨_, _, _, _, _, _, _, lookup, _⟩ := tables
  obtain ⟨x, ix, hx⟩ := lookup a.val key one
  obtain ⟨y, iy, hy⟩ := lookup b.val key two
  have same := Option.some.inj (Result.ok_injective (hx.symm.trans hy))
  exact UScalar.eq_of_val_eq (ix.symm.trans ((congrArg UScalar.val same).trans iy))

private theorem NameTablesOK.denotes_injective {ev : env.Environment} (tables : NameTablesOK ev)
    {a b : U32} {nameA nameB : Lean.Name}
    (one : NameKeyDenotes (arenaCell ev.name_keys) a nameA)
    (two : NameKeyDenotes (arenaCell ev.name_keys) b nameB)
    (same : nameA = nameB) : a = b := by
  induction one generalizing b nameB with
  | root atA =>
    cases two with
    | root atB => exact tables.key_unique atA atB
    | str _ _ _ | num _ _ => cases same
  | str atA textA _ ih =>
    cases two with
    | str atB textB prefixB =>
      obtain ⟨parent, rfl⟩ := Lean.Name.str.inj same
      rw [ih prefixB parent, strToUTF8_inj textA textB] at atA
      exact tables.key_unique atA atB
    | root _ | num _ _ => cases same
  | @num a p x pre atA _ ih =>
    cases two with
    | @num b p' y pre' atB prefixB =>
      obtain ⟨parent, number⟩ := Lean.Name.num.inj same
      have value : x = y := num_bigint.biguint.BigUint.ext_iff.mpr number
      rw [ih prefixB parent, value] at atA
      exact tables.key_unique atA atB
    | root _ | str _ _ _ => cases same

/-- The canonical text of a quotient primitive, at its display slot. -/
def quotientDisplayText : Metalean.Export.QuotKind → String
  | .type => "Quot"
  | .ctor => "Quot.mk"
  | .lift => "Quot.lift"
  | .ind => "Quot.ind"

theorem quotient_display_denotes {ev : env.Environment} (valid : NameTablesOK ev)
    (kind : Metalean.Export.QuotKind) {display : U32}
    (text : arenaCell ev.names display.val = some (toStr (quotientDisplayText kind))) :
    NameKeyDenotes (arenaCell ev.name_keys) display (quotName kind) := by
  have plain : plainNameB (quotName kind) = true := by cases kind <;> decide
  obtain ⟨plain, nonempty⟩ := plainName_of plain
  have bytes : bv (toStr (quotientDisplayText kind)) = joinBytes (quotName kind) := by
    have reserved : quotientDisplayText kind ∈ constReservedStrings := by cases kind <;> decide
    rw [bv, toStr_ascii (lit_fits _ (constReserved_short _ reserved)) (constReserved_ascii _ reserved)]
    cases kind <;> rfl
  exact display_denotes valid plain nonempty text bytes

theorem quotient_display_slot_unique {ev : env.Environment} (valid : NameTablesOK ev)
    (kind : Metalean.Export.QuotKind) {one two : U32}
    (first : arenaCell ev.names one.val = some (toStr (quotientDisplayText kind)))
    (second : arenaCell ev.names two.val = some (toStr (quotientDisplayText kind))) : one = two :=
  valid.denotes_injective (quotient_display_denotes valid kind first)
    (quotient_display_denotes valid kind second) rfl

/-- The successful member guard excludes every matching row in the actual bucket,
including rows the active view does not select. -/
theorem check_quotient_member_excludes {inp : parse.Input} {quot display : U32} {kind : Str}
    (call : parse.views.Input.check_quotient_member inp quot kind display = Result.ok (.Ok ())) :
    storage.packed.OwnerMap.owner inp.views.owners quot = Result.ok inp.views.current ∧
    ∀ key, (copyBucket inp display = Result.ok none ∧ key = display ∨
      ∃ copies, copyBucket inp display = Result.ok (some copies) ∧ key ∈ copies.val) →
      ¬ QuotientMemberAt inp quot kind key := by
  classical
  obtain ⟨owner, noneFound⟩ := check_quotient_member_ok call
  obtain ⟨candidates, selected, scan⟩ := quotient_member_slice noneFound
  have noneInSlice := (quotient_member_among_first scan).symm
  refine ⟨owner, ?_⟩
  intro key inBucket isMember
  have inSlice : key ∈ candidates.val := by
    rcases selected with ⟨noBucket, single⟩ | ⟨copies, found, many⟩
    · rcases inBucket with ⟨_, rfl⟩ | ⟨_, other, _⟩
      · simp [single]
      · rw [noBucket] at other
        cases Result.ok_injective other
    · rcases inBucket with ⟨other, _⟩ | ⟨bucket, selected, mem⟩
      · rw [found] at other
        cases Result.ok_injective other
      · rw [found] at selected
        cases Option.some.inj (Result.ok_injective selected)
        rwa [many]
  have absent := List.find?_eq_none.mp noneInSlice key inSlice
  exact absent (by simpa using isMember)

end Layered.Check
