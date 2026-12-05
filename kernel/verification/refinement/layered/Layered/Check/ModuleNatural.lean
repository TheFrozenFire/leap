import Layered.Check.ModuleCodec
import LeapRefinement.Models.Host

/-! # Natural-number limbs in a section -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_index_val vec_push_val usize_wrapping_succ_val uscalar_wrapping_sub_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

private abbrev NatRead :=
  (core.result.Result num_bigint.biguint.BigUint (error_ast.Error error.Diagnostic) × parse.artifact.wire.Reader) ⊕
    (num_bigint.biguint.BigUint × parse.artifact.wire.Reader)

private theorem read_nat_loop_fields (count : Usize) :
    ∀ (start : parse.artifact.wire.Reader) (words : alloc.vec.Vec U32) (i : Usize) (out : NatRead),
      i.val ≤ count.val → words.val.length = i.val →
      parse.artifact.arena.read_nat_loop start count words i = ok out →
      match out with
      | .inl (verdict, _) => ∃ err, verdict = .Err err
      | .inr (value, tail) => ∃ (suffix : List U32) (complete : alloc.vec.Vec U32),
          reads (readMany (count.val - i.val) readU32) (remainingBytes start) (suffix.map UScalar.val)
            (remainingBytes tail) ∧
          complete.val = words.val ++ suffix ∧
          complete.val.getLast?.all (· != 0#u32) ∧ num_bigint.biguint.BigUint.new complete = ok value := by
  partial_induct parse.artifact.arena.read_nat_loop
  intro loop ih start words i out hi hLen call
  dsimp only at call
  obtain ⟨step, branch, finish⟩ := bind_eq_ok call
  by_cases more : i < count
  · rw [ite_eq_left more] at branch
    obtain ⟨⟨field, next⟩, hField, branch⟩ := bind_eq_ok branch
    cases field with
    | Err err =>
      cases Result.ok_injective branch
      cases Result.ok_injective finish
      exact ⟨err, rfl⟩
    | Ok word =>
      obtain ⟨words', pushed, branch⟩ := bind_eq_ok branch
      simp only [lift, bind_ok] at branch
      cases Result.ok_injective branch
      let j := i.wrapping_add 1#usize
      have valNext : j.val = i.val + 1 := usize_wrapping_succ_val i more (by scalar_tac)
      have hi' : j.val ≤ count.val := by rw [valNext]; scalar_tac
      have hLen' : words'.val.length = j.val := by simp [vec_push_val pushed, hLen, valNext]
      have nextStep := ih next words' j out hi' hLen' finish
      cases out with
      | inl verdict => exact nextStep
      | inr out =>
        obtain ⟨value, tail⟩ := out
        obtain ⟨suffix, complete, parsed, stored, canonical, constructed⟩ := nextStep
        refine ⟨word :: suffix, complete, ?_, ?_, canonical, constructed⟩
        · have delta : count.val - i.val = count.val - j.val + 1 := by rw [valNext]; scalar_tac
          have readWord := reader_u32_fields hField
          unfold reads at readWord parsed ⊢
          rw [delta]
          simp only [readMany, Bind.bind, StateT.bind, readWord, parsed, Option.bind_some,
            List.map_cons, Pure.pure, StateT.pure]
        · rw [stored, vec_push_val pushed, List.append_assoc]
          rfl
  · have done : i.val = count.val := by scalar_tac
    have noRest : count.val - i.val = 0 := by omega
    rw [ite_eq_right more] at branch
    obtain ⟨checked, check, make⟩ := bind_eq_ok branch
    have verified : match checked with
        | .inl _ => words.val.getLast?.all (· != 0#u32) = true
        | .inr (verdict, _) => ∃ err, verdict = .Err err := by
      by_cases zero : count = 0#usize
      · have falseTest : (count != 0#usize) = false := by simp [zero]
        rw [falseTest, ite_eq_right (by decide : ¬ false = true)] at check
        cases Result.ok_injective check
        have empty : words.val = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [hLen, done, zero]
          rfl
        simp [empty]
      · have trueTest : (count != 0#usize) = true := by simpa using zero
        rw [trueTest, ite_eq_left rfl] at check
        simp only [lift, bind_ok] at check
        obtain ⟨last, hLast, check⟩ := bind_eq_ok check
        by_cases lastZero : last = 0#u32
        · rw [ite_eq_left lastZero] at check
          obtain ⟨err, _, check⟩ := bind_eq_ok check
          cases Result.ok_injective check
          exact ⟨err, rfl⟩
        · rw [ite_eq_right lastZero] at check
          cases Result.ok_injective check
          obtain ⟨bound, hCell⟩ := vec_index_val hLast
          have indexVal : (count.wrapping_sub 1#usize).val = count.val - 1 := by
            apply uscalar_wrapping_sub_val
            scalar_tac
          have lastCell : words.val.getLast? = some last := by
            rw [List.getLast?_eq_getElem?, hLen, done, ← indexVal, List.getElem?_eq_getElem bound, hCell]
          simp [lastCell, lastZero]
    cases checked with
    | inl _ =>
      obtain ⟨value, constructed, make⟩ := bind_eq_ok make
      cases Result.ok_injective make
      cases Result.ok_injective finish
      exact ⟨[], words, by simp [noRest, reads, readMany, Pure.pure, StateT.pure],
        by simp, verified, constructed⟩
    | inr verdict =>
      cases Result.ok_injective make
      cases Result.ok_injective finish
      exact verified

/-- The natural reader reads the exact canonical limb list and constructs the
returned big integer from that list. -/
theorem reader_nat_fields {r r' : parse.artifact.wire.Reader} {value : num_bigint.biguint.BigUint}
    (h : parse.artifact.arena.read_nat r = ok (.Ok value, r')) :
    ∃ words : alloc.vec.Vec U32, reads readBig (remainingBytes r) (words.val.map UScalar.val) (remainingBytes r') ∧
      num_bigint.biguint.BigUint.new words = ok value := by
  unfold parse.artifact.arena.read_nat at h
  obtain ⟨⟨result, tail⟩, hCount, h⟩ := bind_eq_ok h
  cases result with
  | Err _ => cases Result.ok_injective h
  | Ok count =>
    obtain ⟨out, hLoop, h⟩ := bind_eq_ok h
    have parsedLoop := read_nat_loop_fields count tail (alloc.vec.Vec.new U32) 0#usize out
      (by scalar_tac) (by rfl) hLoop
    cases out with
    | inl out =>
      obtain ⟨err, errAt⟩ := parsedLoop
      rw [Result.ok_injective h] at errAt
      cases errAt
    | inr out =>
      obtain ⟨found, final⟩ := out
      obtain ⟨rfl, rfl⟩ := by simpa only [core.result.Result.Ok.injEq, Prod.mk.injEq] using Result.ok_injective h
      obtain ⟨words, complete, parsed, stored, lastWord, constructed⟩ := parsedLoop
      have limbs : complete.val = words := by simpa [alloc.vec.Vec.new] using stored
      have canonical : (complete.val.map UScalar.val).getLast?.all (· != 0) := by
        rw [List.getLast?_map]
        cases terminal : complete.val.getLast? with
        | none => rfl
        | some last =>
          have nonzero : last ≠ 0#u32 := by simpa [terminal] using lastWord
          simp only [Option.map_some, Option.all_some, bne_iff_ne]
          intro hZero
          exact nonzero (UScalar.eq_of_val_eq hZero)
      have countRead := reader_count_fields (by decide : 0 < (4#usize).val) hCount
      refine ⟨complete, ?_, constructed⟩
      have body : reads (readMany count.val readU32) (remainingBytes tail)
          (complete.val.map UScalar.val) (remainingBytes final) := by
        have zeroVal : (0#usize).val = 0 := rfl
        simpa only [zeroVal, Nat.sub_zero, limbs] using parsed
      change readCount 4 (remainingBytes r) = some (count.val, remainingBytes tail) at countRead
      unfold reads at body ⊢
      simp only [readBig, readVec, Bind.bind, StateT.bind, countRead, body, Option.bind_some,
        guard, canonical, ↓reduceIte, Pure.pure, StateT.pure]

end Layered.Check.ModuleCodec
