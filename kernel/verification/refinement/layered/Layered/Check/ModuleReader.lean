import Layered.Check.ModuleCodec

/-! # Operand lookup at the section reader -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_get_usize_spec)
open Leap.EndStatement.ModuleWire (reads readRawRow)

namespace Layered.Check.ModuleCodec

theorem imported_rows_index {ref : parse.artifact.wire.Row} {imports : Slice parse.artifact.InstalledRows}
    {found : parse.artifact.InstalledRows}
    (h : parse.artifact.arena.imported_rows ref imports = ok (.Ok found)) :
    imports.val[ref.slot.val]? = some found := by
  unfold parse.artifact.arena.imported_rows at h
  simp only [lift, bind_ok] at h
  obtain ⟨hit, hHit, h⟩ := bind_eq_ok h
  rw [slice_get_usize_spec] at hHit
  have slot : (UScalar.cast .Usize ref.slot).val = ref.slot.val := by scalar_tac
  rw [slot] at hHit
  simp only [core.option.OptionShared0T.copied, bind_ok] at h
  cases hit with
  | none =>
    simp only [core.option.Option.ok_or_else] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some entry =>
    have eq := core.result.Result.Ok.inj (Result.ok_injective h)
    subst entry
    exact Result.ok_injective hHit

/-- Resolving a qualified operand uses either the local table at that index or the installed table
at the exact sparse slot and row encoded by the operand. -/
theorem resolve_fields {ref : parse.artifact.wire.Row} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {table : parse.artifact.arena.Table} {key : U32}
    (h : parse.artifact.arena.resolve ref rows imports table = ok (.Ok key)) :
    (ref.slot = parse.artifact.wire.SELF_SLOT ∧ ∃ localRows,
      rows.table table = ok localRows ∧ localRows.val[ref.index.val]? = some key) ∨
    (ref.slot ≠ parse.artifact.wire.SELF_SLOT ∧ ∃ installed,
      imports.val[ref.slot.val]? = some installed ∧
        installed.get table (UScalar.cast .Usize ref.index) = ok (some key)) := by
  unfold parse.artifact.arena.resolve at h
  simp only [lift, bind_ok] at h
  split at h
  · rename_i hSelf
    obtain ⟨localRows, hTable, h⟩ := bind_eq_ok h
    obtain ⟨hit, hHit, h⟩ := bind_eq_ok h
    rw [slice_get_usize_spec] at hHit
    have index : (UScalar.cast .Usize ref.index).val = ref.index.val := by scalar_tac
    rw [index] at hHit
    simp only [core.option.OptionShared0T.copied, bind_ok] at h
    cases hit with
    | none =>
      simp only [core.option.Option.ok_or_else] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    | some found =>
      have eq := core.result.Result.Ok.inj (Result.ok_injective h)
      subst found
      exact .inl ⟨hSelf, localRows, hTable, Result.ok_injective hHit⟩
  · rename_i hSparse
    obtain ⟨dep, hDep, h⟩ := bind_eq_ok h
    cases dep with
    | Err _ => cases Result.ok_injective h
    | Ok installed =>
      obtain ⟨hit, hHit, h⟩ := bind_eq_ok h
      cases hit with
      | none =>
        simp only [core.option.Option.ok_or_else] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
      | some found =>
        have eq := core.result.Result.Ok.inj (Result.ok_injective h)
        subst found
        exact .inr ⟨hSparse, installed, imported_rows_index hDep, hHit⟩

/-- Only a self child contributes to this section's required blocks and literal flags. -/
theorem reader_child_fields {r r' : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {needs : Slice parse.artifact.arena.Needs}
    {before after : parse.artifact.arena.Needs} {key : U32}
    (h : parse.artifact.arena.read_child r rows imports needs before = ok (.Ok key, r', after)) :
    ∃ ref, reads readRawRow (remainingBytes r) (ref.slot.val, ref.index.val) (remainingBytes r') ∧
      parse.artifact.arena.resolve ref rows imports .Terms = ok (.Ok key) ∧
      (if ref.slot = parse.artifact.wire.SELF_SLOT then
        ∃ n, needs.val[ref.index.val]? = some n ∧ before.merge n = ok after
      else after = before) := by
  unfold parse.artifact.arena.read_child at h
  obtain ⟨⟨field, tail⟩, hRow, h⟩ := bind_eq_ok h
  cases field with
  | Err _ => cases Result.ok_injective h
  | Ok ref =>
    obtain ⟨resolved, hResolve, h⟩ := bind_eq_ok h
    cases resolved with
    | Err _ => cases Result.ok_injective h
    | Ok found =>
      by_cases hSelf : ref.slot = parse.artifact.wire.SELF_SLOT
      · simp only [ite_eq_left hSelf, lift, bind_ok] at h
        obtain ⟨need, hNeed, h⟩ := bind_eq_ok h
        obtain ⟨merged, hMerged, h⟩ := bind_eq_ok h
        obtain ⟨hKey, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using Result.ok_injective h
        cases core.result.Result.Ok.inj hKey
        have index : (UScalar.cast .Usize ref.index).val = ref.index.val := by scalar_tac
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, index] at hNeed
        cases specified : needs.val[ref.index.val]? with
        | none => simp [specified] at hNeed
        | some n =>
          simp only [specified, Result.ok.injEq] at hNeed
          subst need
          exact ⟨ref, reader_row_fields hRow, hResolve, by rw [ite_eq_left hSelf]; exact ⟨n, specified, hMerged⟩⟩
      · simp only [ite_eq_right hSelf] at h
        obtain ⟨hKey, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using Result.ok_injective h
        cases core.result.Result.Ok.inj hKey
        exact ⟨ref, reader_row_fields hRow, hResolve, by rw [ite_eq_right hSelf]⟩

/-- Universe operands carry the parameter bit from the same qualified table lookup. -/
theorem reader_level_fields {r r' : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {level : U32} {params : Bool}
    (h : parse.artifact.arena.read_level r rows imports = ok (.Ok (level, params), r')) :
    ∃ ref : parse.artifact.wire.Row, reads readRawRow (remainingBytes r) (ref.slot.val, ref.index.val) (remainingBytes r') ∧
      (if ref.slot = parse.artifact.wire.SELF_SLOT then
        rows.level (UScalar.cast .Usize ref.index) = ok (some (level, params))
      else ∃ installed : parse.artifact.InstalledRows, imports.val[ref.slot.val]? = some installed ∧
        installed.level (UScalar.cast .Usize ref.index) = ok (some (level, params))) := by
  unfold parse.artifact.arena.read_level at h
  obtain ⟨⟨field, tail⟩, hRow, h⟩ := bind_eq_ok h
  cases field with
  | Err _ => cases Result.ok_injective h
  | Ok ref =>
    simp only [lift, bind_ok] at h
    change (if ref.slot = parse.artifact.wire.SELF_SLOT then _ else _) = _ at h
    by_cases hSelf : ref.slot = parse.artifact.wire.SELF_SLOT
    · rw [ite_eq_left hSelf] at h
      obtain ⟨hit, hHit, h⟩ := bind_eq_ok h
      cases hit with
      | none =>
        simp only [core.option.Option.ok_or_else] at h
        obtain ⟨_, decoded, h⟩ := bind_eq_ok h
        obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
        cases (Prod.mk.inj (Result.ok_injective h)).1 ▸ Result.ok_injective decoded
      | some found =>
        simp only [core.option.Option.ok_or_else, bind_ok] at h
        obtain ⟨hValue, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        cases core.result.Result.Ok.inj hValue
        exact ⟨ref, reader_row_fields hRow, by simpa only [ite_eq_left hSelf] using hHit⟩
    · rw [ite_eq_right hSelf] at h
      obtain ⟨dep, hDep, h⟩ := bind_eq_ok h
      cases dep with
      | Err _ => cases Result.ok_injective h
      | Ok installed =>
        obtain ⟨hit, hHit, h⟩ := bind_eq_ok h
        cases hit with
        | none =>
          simp only [core.option.Option.ok_or_else] at h
          obtain ⟨_, decoded, h⟩ := bind_eq_ok h
          obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
          cases (Prod.mk.inj (Result.ok_injective h)).1 ▸ Result.ok_injective decoded
        | some found =>
          simp only [core.option.Option.ok_or_else, bind_ok] at h
          obtain ⟨hValue, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          cases core.result.Result.Ok.inj hValue
          exact ⟨ref, reader_row_fields hRow, by
            rw [ite_eq_right hSelf]
            exact ⟨installed, imported_rows_index hDep, hHit⟩⟩

end Layered.Check.ModuleCodec
