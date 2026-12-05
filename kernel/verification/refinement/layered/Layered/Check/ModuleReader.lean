import Layered.Check.ModuleCodec

/-! # Operand lookup at the section reader -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_get_usize_spec usize_wrapping_succ_val vec_push_val)
open Leap.EndStatement.ModuleWire (reads readRawRow readRow readCount readMany readVec WireRow)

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

def wireRow (row : parse.artifact.wire.Row) : WireRow :=
  ⟨UInt32.ofNat row.slot.val, UInt32.ofNat row.index.val⟩

theorem readRow_of_raw {bytes tail : Leap.EndStatement.ModuleWire.WireBytes}
    {row : parse.artifact.wire.Row}
    (read : reads readRawRow bytes (row.slot.val, row.index.val) tail) :
    readRow bytes = some (wireRow row, tail) := by
  simp only [reads] at read
  simp [readRow, wireRow, Bind.bind, StateT.bind, Pure.pure, StateT.pure, read]

/-- The selected universe operand includes the parameter bit in its source table. -/
def LevelRowAt (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows)
    (ref : parse.artifact.wire.Row) (level : U32) (params : Bool) : Prop :=
  if ref.slot = parse.artifact.wire.SELF_SLOT then
    rows.level (UScalar.cast .Usize ref.index) = ok (some (level, params))
  else ∃ installed : parse.artifact.InstalledRows, imports.val[ref.slot.val]? = some installed ∧
    installed.level (UScalar.cast .Usize ref.index) = ok (some (level, params))

/-- Universe operands carry the parameter bit from the same qualified table lookup. -/
theorem reader_level_fields {r r' : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {level : U32} {params : Bool}
    (h : parse.artifact.arena.read_level r rows imports = ok (.Ok (level, params), r')) :
    ∃ ref : parse.artifact.wire.Row, reads readRawRow (remainingBytes r) (ref.slot.val, ref.index.val) (remainingBytes r') ∧
      LevelRowAt rows imports ref level params := by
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
        exact ⟨ref, reader_row_fields hRow, by simpa only [LevelRowAt, ite_eq_left hSelf] using hHit⟩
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
            rw [LevelRowAt, ite_eq_right hSelf]
            exact ⟨installed, imported_rows_index hDep, hHit⟩⟩

abbrev LevelOperand := parse.artifact.wire.Row × U32 × Bool

private theorem read_arguments_loop_fields (imports : Slice parse.artifact.InstalledRows)
    (rows : parse.artifact.arena.Rows) (arity : Usize) :
    ∀ reader levels poly i output,
      parse.artifact.arena.read_arguments_loop imports reader rows arity levels poly i = ok output →
      match output with
      | .inl (.Ok _, _) => False
      | .inl (.Err _, _) => True
      | .inr (tail, final, finalPoly) =>
        ∃ operands : List LevelOperand,
          operands.length = arity.val - i.val ∧
          reads (readMany (arity.val - i.val) readRow) (remainingBytes reader)
            (operands.map (wireRow ∘ Prod.fst)) (remainingBytes tail) ∧
          (∀ op ∈ operands, LevelRowAt rows imports op.1 op.2.1 op.2.2) ∧
          final.val = levels.val ++ operands.map (·.2.1) ∧
          finalPoly = (poly || operands.any (·.2.2)) := by
  partial_induct parse.artifact.arena.read_arguments_loop
  intro rec ih reader levels poly i output call
  dsimp only at call
  split at call
  · rename_i more
    obtain ⟨⟨status, middle⟩, levelRead, call⟩ := bind_eq_ok call
    cases status with
    | Err error => cases Result.ok_injective call; trivial
    | Ok value =>
      rcases value with ⟨level, parameter⟩
      obtain ⟨nextLevels, pushed, call⟩ := bind_eq_ok call
      simp only [lift, bind_ok] at call
      let i' := i.wrapping_add 1#usize
      have within : i.val < arity.val := more
      have advance : i'.val = i.val + 1 := usize_wrapping_succ_val i within (by scalar_tac)
      have next := ih _ _ _ _ _ call
      cases output with
      | inl verdict =>
        rcases verdict with ⟨verdict, _⟩
        cases verdict <;> exact next
      | inr completed =>
        rcases completed with ⟨tail, final, finalPoly⟩
        obtain ⟨rest, len, readRest, lookupRest, written, polyWritten⟩ := next
        obtain ⟨ref, raw, lookup⟩ := reader_level_fields levelRead
        have readRef := readRow_of_raw raw
        have count : arity.val - i.val = (arity.val - i'.val) + 1 := by omega
        refine ⟨(ref, level, parameter) :: rest, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.length_cons, len, count]
        · simp only [reads] at readRest ⊢
          simp only [count, readMany, Bind.bind, StateT.bind, readRef, Option.bind_some,
            List.map_cons, Pure.pure, StateT.pure, i', readRest, Function.comp_apply]
        · intro op member
          rcases List.mem_cons.mp member with rfl | old
          · exact lookup
          · exact lookupRest op old
        · rw [written, vec_push_val pushed, List.map_cons, List.append_assoc, List.singleton_append]
        · simp only [polyWritten, List.any_cons, Bool.or_assoc]
  · rename_i done
    cases Result.ok_injective call
    have past : arity.val ≤ i.val := le_of_not_gt done
    exact ⟨[], by simp [Nat.sub_eq_zero_of_le past], by simp [Nat.sub_eq_zero_of_le past, readMany, reads,
      Pure.pure, StateT.pure], by simp, by simp, by simp⟩

/-- A constant's universe arguments decode in order with the arity checked by
the reader. Every decoded row resolves to the corresponding level handle. -/
theorem read_arguments_fields {imports : Slice parse.artifact.InstalledRows}
    {rows : parse.artifact.arena.Rows} {arity : Usize} {reader tail : parse.artifact.wire.Reader}
    {levels : alloc.vec.Vec U32} {poly : Bool}
    (call : parse.artifact.arena.read_arguments reader rows imports arity = ok (.Ok (levels, poly), tail)) :
    ∃ operands : List LevelOperand, operands.length = arity.val ∧
      reads (readVec 8 readRow) (remainingBytes reader) (operands.map (wireRow ∘ Prod.fst))
        (remainingBytes tail) ∧
      (∀ op ∈ operands, LevelRowAt rows imports op.1 op.2.1 op.2.2) ∧
      levels.val = operands.map (·.2.1) ∧ poly = operands.any (·.2.2) := by
  unfold parse.artifact.arena.read_arguments at call
  obtain ⟨⟨status, middle⟩, counted, call⟩ := bind_eq_ok call
  cases status with
  | Err error => cases Result.ok_injective call
  | Ok reported =>
    change (if reported != arity then _ else _) = _ at call
    by_cases same : reported = arity
    · subst reported
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at call
      obtain ⟨result, loop, call⟩ := bind_eq_ok call
      have fields := read_arguments_loop_fields imports rows arity _ _ _ _ _ loop
      cases result with
      | inl verdict =>
        cases Result.ok_injective call
        exact fields.elim
      | inr completed =>
        rcases completed with ⟨_, _, _⟩
        cases Result.ok_injective call
        obtain ⟨ops, len, read, lookup, handles, parameters⟩ := fields
        have countRead := reader_count_fields (by scalar_tac : 0 < (8#usize).val) counted
        change readCount 8 (remainingBytes reader) = some (arity.val, remainingBytes middle) at countRead
        simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero, alloc.vec.Vec.new,
          alloc.vec.Vec.from_val, List.nil_append, Bool.false_or] at len read handles parameters
        refine ⟨ops, len, ?_, lookup, handles, parameters⟩
        simpa only [reads, readVec, Bind.bind, StateT.bind, countRead, Option.bind_some] using read
    · have diff : (reported != arity) = true := bne_iff_ne.mpr same
      simp only [diff, ↓reduceIte] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call

end Layered.Check.ModuleCodec
