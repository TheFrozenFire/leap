import Layered.Check.Fingerprints

/-!
# The fingerprint fold against its independent specification

`declaration::identical` folds words into a 128-bit state with `absorb`, `absorb_wide`, `absorb_bytes` and
`absorb_nat`. Each equals the corresponding fold of the end statement's specification (`specFpAbsorb`,
`specFpAbsorbWide`, `specFpAbsorbBytes`, `specFpAbsorbNat`) on the state's value.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement (specFpMix specFpRotL29 specFpAbsorb specFpAbsorbWide specFpSeed)

namespace Layered.Check

/-! ### Words -/

theorem storage_mix_eq (h w : U64) : storage.mix h w = Result.ok ⟨(specFpMix ⟨h.bv⟩ ⟨w.bv⟩).toBitVec⟩ := by
  unfold storage.mix specFpMix
  simp only [lift, bind_ok]
  rfl

theorem cast_shr64 (h : U128) :
    (UScalar.cast .U64 (UScalar.wrapping_shr_IScalar h 64#i32)).bv = (UInt64.ofNat (h.val >>> 64)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [UScalar.cast, UScalar.wrapping_shr_IScalar, BitVec.toNat_setWidth]
  rfl

theorem cast_low64 (h : U128) : (UScalar.cast .U64 h).bv = (UInt64.ofNat (h.val % 2 ^ 64)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [UScalar.cast, BitVec.toNat_setWidth]
  simp [UScalarTy.numBits]

theorem specFpAbsorb_lt (h : Nat) (w : UInt64) : specFpAbsorb h w < 2 ^ 128 := by
  unfold specFpAbsorb
  dsimp only
  generalize specFpMix _ _ = a
  generalize specFpMix _ _ = b
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  apply Nat.or_lt_two_pow
  · rw [Nat.shiftLeft_eq]
    calc a.toNat * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ = 2 ^ 128 := by norm_num
  · omega

theorem absorb_eq (h : U128) (w : U64) :
    declaration.identical.absorb h w = Result.ok ⟨BitVec.ofNat 128 (specFpAbsorb h.val ⟨w.bv⟩)⟩ := by
  have e3 : (core.num.U64.rotate_left w 29#u32 ^^^ 11820040416388919760#u64).bv =
      ((({ toBitVec := w.bv } : UInt64) <<< 29 ||| ({ toBitVec := w.bv } : UInt64) >>> 35) ^^^
        11820040416388919760).toBitVec := by
    simp only [core.num.U64.rotate_left, UScalar.rotate_left, BitVec.rotateLeft_def]
    rfl
  have e4 : ∀ a b : UInt64, ((UScalar.cast .U128 (a.toBitVec#uscalar : U64)).wrapping_shl_IScalar 64#i32 |||
      UScalar.cast .U128 (b.toBitVec#uscalar : U64)) =
      ((BitVec.ofNat 128 (a.toNat <<< 64 ||| b.toNat))#uscalar : U128) := by
    intro a b
    apply UScalar.eq_of_val_eq
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    simp only [UScalar.val, UScalar.cast, UScalar.wrapping_shl_IScalar]
    simp [UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (show a.toNat < 340282366920938463463374607431768211456 by omega),
      Nat.mod_eq_of_lt (show b.toNat < 340282366920938463463374607431768211456 by omega)]
  unfold declaration.identical.absorb
  simp only [lift, bind_ok, storage_mix_eq]
  have q1 : ({ toBitVec := U64.bv (UScalar.cast UScalarTy.U64 (UScalar.wrapping_shr_IScalar h 64#i32)) } : UInt64) =
      UInt64.ofNat (h.val >>> 64) := UInt64.toBitVec_inj.mp (cast_shr64 h)
  have q2 : ({ toBitVec := U64.bv (UScalar.cast UScalarTy.U64 h) } : UInt64) = UInt64.ofNat (h.val % 2 ^ 64) :=
    UInt64.toBitVec_inj.mp (cast_low64 h)
  have q3 : ({ toBitVec := U64.bv (core.num.U64.rotate_left w 29#u32 ^^^ 11820040416388919760#u64) } : UInt64) =
      ((({ toBitVec := w.bv } : UInt64) <<< 29 ||| ({ toBitVec := w.bv } : UInt64) >>> 35) ^^^
        11820040416388919760) := UInt64.toBitVec_inj.mp e3
  rw [q1, q2, q3, e4]
  rfl

theorem ofNat128_val {x : Nat} (hx : x < 2 ^ 128) : (⟨BitVec.ofNat 128 x⟩ : U128).val = x := by
  change (BitVec.ofNat 128 x).toNat = x
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

/-- `absorb` folds a word into the state as `specFpAbsorb` does. -/
theorem absorb_val (h : U128) (w : U64) :
    ∃ r, declaration.identical.absorb h w = Result.ok r ∧ r.val = specFpAbsorb h.val ⟨w.bv⟩ :=
  ⟨_, absorb_eq h w, ofNat128_val (specFpAbsorb_lt _ _)⟩

/-- `absorb_wide` folds a 128-bit word into the state as `specFpAbsorbWide` does. -/
theorem absorb_wide_val (h word : U128) :
    ∃ r, declaration.identical.absorb_wide h word = Result.ok r ∧ r.val = specFpAbsorbWide h.val word.val := by
  unfold declaration.identical.absorb_wide
  simp only [lift, bind_ok, absorb_eq]
  refine ⟨_, rfl, ?_⟩
  rw [ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val (specFpAbsorb_lt _ _)]
  unfold specFpAbsorbWide
  rw [show ({ toBitVec := (UScalar.cast UScalarTy.U64 (UScalar.wrapping_shr_IScalar word 64#i32)).bv } : UInt64) =
      UInt64.ofNat (word.val >>> 64) from UInt64.toBitVec_inj.mp (cast_shr64 word),
    show ({ toBitVec := (UScalar.cast UScalarTy.U64 word).bv } : UInt64) = UInt64.ofNat (word.val % 2 ^ 64) from
      UInt64.toBitVec_inj.mp (cast_low64 word)]

theorem seed_val : declaration.identical.SEED.val = specFpSeed := by
  delta declaration.identical.SEED
  rfl

end Layered.Check
