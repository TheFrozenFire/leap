import Layered.Terms.MetaPush

/-!
# Inline Metadata Writes (`scope_backend.rs`: `Storage::try_push_inline`, `push_binary_inline`)

`try_push_inline` writes the common shapes without computing a `Meta`: it packs the metadata of a
leaf directly, and that of a binder, application, `Let` or `Proj` from its children's packed fields
(combining their inline masks and bounds, or their wide masks into a fresh slot). Each lemma here
shows the packed fields it writes encode exact metadata (`CellMetaOK`) for the node's term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

/-! ### Scalars of the inline writes -/

theorem u32_shl_one_val {i : U32} (hi : i.val < 32) : (U32.wrapping_shl 1#u32 i).val = 2 ^ i.val := by
  change (U32.wrapping_shl 1#u32 i).bv.toNat = _
  rw [U32.wrapping_shl_bv_eq, Nat.mod_eq_of_lt hi]
  change (((1#u32).bv) <<< i.val).toNat = 2 ^ i.val
  rw [BitVec.toNat_shiftLeft]
  have fit : 2 ^ i.val < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hi
  change (1 <<< i.val) % 2 ^ 32 = 2 ^ i.val
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt fit]

theorem u64_shl_one_val {i : U32} (hi : i.val < 64) : (U64.wrapping_shl 1#u64 i).val = 2 ^ i.val := by
  change (U64.wrapping_shl 1#u64 i).bv.toNat = _
  rw [U64.wrapping_shl_bv_eq, Nat.mod_eq_of_lt hi]
  change (((1#u64).bv) <<< i.val).toNat = 2 ^ i.val
  rw [BitVec.toNat_shiftLeft]
  have fit : 2 ^ i.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hi
  change (1 <<< i.val) % 2 ^ 64 = 2 ^ i.val
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt fit]

theorem u32_add_one_val {i : U32} (hi : i.val < 4294967295) : (U32.wrapping_add i 1#u32).val = i.val + 1 := by
  rw [U32.wrapping_add_val_eq]
  have : (1#u32 : U32).val = 1 := rfl
  rw [this, UScalar.size_def]
  exact Nat.mod_eq_of_lt (by change i.val + 1 < 2 ^ 32; omega)

theorem u32_to_u16_val {x : U32} (hx : x.val < 65536) : (UScalar.cast .U16 x).val = x.val := by
  change (BitVec.setWidth 16 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by change x.val < _; omega)

theorem u16_ne_max_of_lt {x : U16} (h : x.val < 65535) : x ≠ core.num.U16.MAX := fun he => by
  rw [he, u16max_val] at h; omega

theorem bits_two_pow (i : Nat) (hi : i < 64) :
    ∀ k, (k < 64 ∧ (2 ^ i).testBit k = true) ↔ i = k := fun k => by
  rw [Nat.testBit_two_pow]
  constructor
  · rintro ⟨-, h⟩; exact of_decide_eq_true h
  · rintro rfl; exact ⟨hi, decide_eq_true rfl⟩

/-- A cell whose flags are a polymorphism bit stores free bound zero inline. -/
theorem inlineFree_bool (a b u : U32) (kind : scope_backend.PackedKind) (rng : U16) (leaf : Bool) :
    inlineFree ⟨a, b, u, kind, core.convert.num.FromU8Bool.from leaf, rng⟩ < scope_backend.FREE_SAT ∧
      (inlineFree ⟨a, b, u, kind, core.convert.num.FromU8Bool.from leaf, rng⟩).val = 0 := by
  unfold inlineFree
  rw [free_shift_val, free_sat_val]
  show UScalar.wrapping_shr_UScalar (core.convert.num.FromU8Bool.from leaf) 1#u8 < 127#u8 ∧
    (UScalar.wrapping_shr_UScalar (core.convert.num.FromU8Bool.from leaf) 1#u8).val = 0
  cases leaf <;> decide

theorem inlineFree_zero (a b u : U32) (kind : scope_backend.PackedKind) (rng : U16) :
    inlineFree ⟨a, b, u, kind, 0#u8, rng⟩ < scope_backend.FREE_SAT ∧
      (inlineFree ⟨a, b, u, kind, 0#u8, rng⟩).val = 0 :=
  inlineFree_bool a b u kind rng false

theorem bool_flag_zero {leaf : Bool} (h : (core.convert.num.FromU8Bool.from leaf &&& 1#u8) = 0#u8) :
    leaf = false := by
  cases leaf
  · rfl
  · exact absurd h (by decide)

/-! ### Leaf cells -/

/-- A `Sort`, `Const`, `Nat` or `Str` cell written inline: no loose indices, free bound zero, and the
leaf flag as its polymorphism bit. -/
theorem leaf_cell {L : verified_arena.Arena level_ast.Univ} {S : scope_backend.Storage} {e a b : U32}
    {kind : scope_backend.PackedKind} {leaf : Bool} {raw : RawTerm} (hl : raw.looseBound = 0)
    (ho : ∀ i, ¬ raw.Occurs i) (hf : raw.freeBound = 0)
    (hpoly : leaf = false → raw.LevelsOK (LevelClosedA (arenaCell L))) :
    CellMetaOK L S e ⟨a, b, 0#u32, kind, core.convert.num.FromU8Bool.from leaf, 0#u16⟩ raw := by
  obtain ⟨hlt, hv⟩ := inlineFree_bool a b 0#u32 kind 0#u16 leaf
  exact cellMeta_closed hl ho (fun _ => by rw [hv, hf]) (fun hns => absurd hlt hns)
    (fun hz => hpoly (bool_flag_zero hz))

/-- A `Bound` cell below index 31, with the inline mask `1 << i`. -/
theorem bound_short_cell {L : verified_arena.Arena level_ast.Univ} {S : scope_backend.Storage} {e i : U32}
    (hi : i.val < 31) :
    CellMetaOK L S e ⟨i, 0#u32, U32.wrapping_shl 1#u32 i, .Bound, 0#u8,
      UScalar.cast .U16 (U32.wrapping_add i 1#u32)⟩ (.bound i.val) := by
  obtain ⟨hlt, hv⟩ := inlineFree_zero i 0#u32 (U32.wrapping_shl 1#u32 i) .Bound
    (UScalar.cast .U16 (U32.wrapping_add i 1#u32))
  have hr : (UScalar.cast .U16 (U32.wrapping_add i 1#u32)).val = i.val + 1 := by
    rw [u32_to_u16_val (by rw [u32_add_one_val (by omega)]; omega), u32_add_one_val (by omega)]
  have hne : UScalar.cast .U16 (U32.wrapping_add i 1#u32) ≠ core.num.U16.MAX :=
    u16_ne_max_of_lt (by rw [hr]; omega)
  have hu := u32_shl_one_val (i := i) (by omega)
  have hpow : (U32.wrapping_shl 1#u32 i).val < 2 ^ 31 := by
    rw [hu]; exact Nat.pow_lt_pow_right (by omega) hi
  refine ⟨fun _ => by rw [hv]; rfl, fun hns => absurd hlt hns, fun _ => by rw [hr]; rfl,
    fun hm => absurd hm hne, fun _ => .inr (.inl ⟨and_wide_zero hpow, fun _ k => ?_⟩),
    fun _ => trivial⟩
  rw [core.convert.num.FromU64U32.from_val_eq, hu, bits_two_pow i.val (by omega) k]
  rfl

/-- A `Bound` cell from index 64 on, with the mask `U_ALL`. -/
theorem bound_all_cell {L : verified_arena.Arena level_ast.Univ} {S : scope_backend.Storage} {e i : U32}
    (hi : i.val < 65534) :
    CellMetaOK L S e ⟨i, 0#u32, scope_backend.U_ALL, .Bound, 0#u8,
      UScalar.cast .U16 (U32.wrapping_add i 1#u32)⟩ (.bound i.val) := by
  obtain ⟨hlt, hv⟩ := inlineFree_zero i 0#u32 scope_backend.U_ALL .Bound
    (UScalar.cast .U16 (U32.wrapping_add i 1#u32))
  have hr : (UScalar.cast .U16 (U32.wrapping_add i 1#u32)).val = i.val + 1 := by
    rw [u32_to_u16_val (by rw [u32_add_one_val (by omega)]; omega), u32_add_one_val (by omega)]
  have hne : UScalar.cast .U16 (U32.wrapping_add i 1#u32) ≠ core.num.U16.MAX :=
    u16_ne_max_of_lt (by rw [hr]; omega)
  exact ⟨fun _ => by rw [hv]; rfl, fun hns => absurd hlt hns, fun _ => by rw [hr]; rfl,
    fun hm => absurd hm hne, fun _ => .inl rfl, fun _ => trivial⟩

/-- A `Bound` cell for an index in `31..64`, with its mask `1 << i` in a wide slot. -/
theorem bound_wide_cell {L : verified_arena.Arena level_ast.Univ} {S : scope_backend.Storage} {e i v : U32}
    (hi : 31 ≤ i.val) (hi64 : i.val < 64) (hv : v.val < 2 ^ 31 - 1)
    (hcell : arenaCell S.wide_masks v.val = some (U64.wrapping_shl 1#u64 i)) :
    CellMetaOK L S e ⟨i, 0#u32, 2147483648#u32 ||| v, .Bound, 0#u8,
      UScalar.cast .U16 (U32.wrapping_add i 1#u32)⟩ (.bound i.val) := by
  obtain ⟨hlt, hfv⟩ := inlineFree_zero i 0#u32 (2147483648#u32 ||| v) .Bound
    (UScalar.cast .U16 (U32.wrapping_add i 1#u32))
  have hr : (UScalar.cast .U16 (U32.wrapping_add i 1#u32)).val = i.val + 1 := by
    rw [u32_to_u16_val (by rw [u32_add_one_val (by omega)]; omega), u32_add_one_val (by omega)]
  have hne : UScalar.cast .U16 (U32.wrapping_add i 1#u32) ≠ core.num.U16.MAX :=
    u16_ne_max_of_lt (by rw [hr]; omega)
  obtain ⟨hw, hl, hna⟩ := wide_ref_spec hv
  have hsv := u64_shl_one_val (i := i) hi64
  have hnall : U64.wrapping_shl 1#u64 i ≠ scope_backend.ALL_VARIABLES := fun he => by
    have := congrArg UScalar.val he
    rw [hsv, all_val] at this
    have h1 : 2 ^ i.val < 2 ^ 64 - 1 := by
      have := Nat.pow_lt_pow_right (a := 2) (by omega) hi64
      have h2 : 2 ^ i.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  refine ⟨fun _ => by rw [hfv]; rfl, fun hns => absurd hlt hns, fun _ => by rw [hr]; rfl,
    fun hm => absurd hm hne, fun _ => .inr (.inr ⟨hw, hna, _, by rw [hl]; exact hcell, hnall,
      fun _ k => ?_⟩), fun _ => trivial⟩
  rw [hsv, bits_two_pow i.val hi64 k]
  rfl

/-! ### Combining children's fields -/

theorem lt_free_sat_iff (x : U8) : x < scope_backend.FREE_SAT ↔ x.val < 127 := by
  rw [free_sat_val, UScalar.lt_equiv]; rfl

theorem u8_max_val (x y : U8) : (core.cmp.impls.OrdU8.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU8.max
  split
  · rename_i h; have : y.val < x.val := h; omega
  · rename_i h; have : ¬ y.val < x.val := h; omega

theorem u32_max_val (x y : U32) : (core.cmp.impls.OrdU32.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU32.max
  split
  · rename_i h; have : y.val < x.val := h; omega
  · rename_i h; have : ¬ y.val < x.val := h; omega

theorem wide_zero_iff (x : U32) : (x &&& 2147483648#u32) = 0#u32 ↔ x.val < 2 ^ 31 := by
  refine ⟨fun h => ?_, and_wide_zero⟩
  have h2 := congrArg UScalar.val h
  rw [UScalar.val_and] at h2
  change x.val &&& 2 ^ 31 = 0 at h2
  have hx : x.val < 2 ^ 32 := by scalar_tac
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases hj31 : j = 31
  · subst hj31
    have := congrArg (fun n => Nat.testBit n 31) h2
    simp only [Nat.testBit_and, Nat.zero_testBit] at this
    by_contra hc
    have hc' : x.val.testBit 31 = true := by simpa using hc
    have h31 : Nat.testBit (2 ^ 31) 31 = true := by decide
    have h2147 : Nat.testBit 2147483648 31 = true := by decide
    simp [hc', h31, h2147] at this
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

theorem from64_or (x y : U32) :
    core.convert.num.FromU64U32.from (x ||| y) =
      core.convert.num.FromU64U32.from x ||| core.convert.num.FromU64U32.from y :=
  UScalar.eq_of_val_eq (by
    rw [UScalar.val_or, core.convert.num.FromU64U32.from_val_eq, core.convert.num.FromU64U32.from_val_eq,
      core.convert.num.FromU64U32.from_val_eq, UScalar.val_or])

theorem from64_ne_all (x : U32) : core.convert.num.FromU64U32.from x ≠ scope_backend.ALL_VARIABLES := fun h => by
  have := congrArg UScalar.val h
  rw [core.convert.num.FromU64U32.from_val_eq, all_val] at this
  have : x.val < 2 ^ 32 := by scalar_tac
  omega

/-- Two inline masks combine into an inline mask by `|`. -/
theorem inline_or {x y : U32} {P Q : Nat → Prop} (hx0 : (x &&& 2147483648#u32) = 0#u32)
    (hy0 : (y &&& 2147483648#u32) = 0#u32) (hx : MaskP (core.convert.num.FromU64U32.from x) P)
    (hy : MaskP (core.convert.num.FromU64U32.from y) Q) :
    ((x ||| y) &&& 2147483648#u32) = 0#u32 ∧
      MaskP (core.convert.num.FromU64U32.from (x ||| y)) (fun i => P i ∨ Q i) := by
  rw [wide_zero_iff] at hx0 hy0 ⊢
  refine ⟨by rw [UScalar.val_or]; exact Nat.or_lt_two_pow hx0 hy0, ?_⟩
  rw [from64_or]
  exact hx.or hy

/-- An inline mask shifted right by one (under a binder) stays an inline mask. -/
theorem inline_shr {y : U32} {Q : Nat → Prop} (hy0 : (y &&& 2147483648#u32) = 0#u32)
    (hy : MaskP (core.convert.num.FromU64U32.from y) Q) :
    (UScalar.wrapping_shr_IScalar y 1#i32 &&& 2147483648#u32) = 0#u32 ∧
      MaskP (core.convert.num.FromU64U32.from (UScalar.wrapping_shr_IScalar y 1#i32)) (fun i => Q (i + 1)) := by
  have hz : (UScalar.wrapping_shr_IScalar y 1#i32).val = y.val >>> 1 := by
    change (UScalar.wrapping_shr_IScalar y 1#i32).bv.toNat = y.bv.toNat >>> 1
    rw [UScalar.wrapping_shr_IScalar_bv_eq]
    have h1 : (1#i32 : I32).bv.toNat % UScalarTy.U32.numBits = 1 := by decide
    rw [h1]
    exact BitVec.toNat_ushiftRight _ _
  rw [wide_zero_iff] at hy0 ⊢
  refine ⟨by rw [hz, Nat.shiftRight_eq_div_pow]; omega, ?_⟩
  exact hy.shr (from64_ne_all y) (by
    rw [core.convert.num.FromU64U32.from_val_eq, core.convert.num.FromU64U32.from_val_eq, hz])

theorem wide_zero_of_or {x y : U32} (h : ((x ||| y) &&& 2147483648#u32) = 0#u32) :
    (x &&& 2147483648#u32) = 0#u32 ∧ (y &&& 2147483648#u32) = 0#u32 := by
  rw [wide_zero_iff, UScalar.val_or] at h
  rw [wide_zero_iff, wide_zero_iff]
  exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩

/-- An inline mask field of a cell whose encoding is exact: its loose bound is short and the mask
is exact. -/
theorem CellMetaOK.inline_mask {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm} (h : CellMetaOK L s e p raw)
    (hz : (p.u &&& 2147483648#u32) = 0#u32) :
    p.rng ≠ core.num.U16.MAX ∧ MaskP (core.convert.num.FromU64U32.from p.u) raw.Occurs := by
  have hr : p.rng ≠ core.num.U16.MAX := fun hm => (h.wideBound hm).1 hz
  refine ⟨hr, ?_⟩
  rcases h.mask hr with hu | ⟨-, hm⟩ | ⟨hnz, -⟩
  · rw [hu] at hz; exact absurd hz u_all_wide
  · exact hm
  · exact absurd hz hnz

private theorem u8_ext' {x y : U8} (h : x.bv = y.bv) : x = y := by
  cases x; cases y; cases h; rfl

private theorem flag_bits_inline (x f : BitVec 8) (hx : x < 127) :
    ((x.shiftLeft 1 ||| (f &&& 1#8)).ushiftRight 1 = x) ∧
      (((x.shiftLeft 1 ||| (f &&& 1#8)) &&& 1#8) = 0#8 → (f &&& 1#8) = 0#8) := by
  bv_decide

private theorem flag_bits_sat (f : BitVec 8) :
    (((127#8).shiftLeft 1 ||| (f &&& 1#8)).ushiftRight 1 = 127#8) ∧
      ((((127#8).shiftLeft 1 ||| (f &&& 1#8)) &&& 1#8) = 0#8 → (f &&& 1#8) = 0#8) := by
  bv_decide

private theorem or_low_bits (f1 f2 : BitVec 8) (h : ((f1 ||| f2) &&& 1#8) = 0#8) :
    (f1 &&& 1#8) = 0#8 ∧ (f2 &&& 1#8) = 0#8 := by
  bv_decide

theorem flags_inline {x f : U8} (hx : x.val < 127) :
    UScalar.wrapping_shr_UScalar (UScalar.wrapping_shl_UScalar x scope_backend.FREE_SHIFT ||| (f &&& 1#u8))
        scope_backend.FREE_SHIFT = x ∧
      ((UScalar.wrapping_shl_UScalar x scope_backend.FREE_SHIFT ||| (f &&& 1#u8)) &&& 1#u8 = 0#u8 →
        (f &&& 1#u8) = 0#u8) := by
  rw [free_shift_val]
  have h1 : (1#u8 : U8).bv.toNat % UScalarTy.U8.numBits = 1 := by decide
  have hone : (1#u8 : U8).bv = 1#8 := rfl
  have hzero : (0#u8 : U8).bv = 0#8 := rfl
  have hxb : x.bv < 127#8 := by rw [BitVec.lt_def]; exact hx
  obtain ⟨k1, k2⟩ := flag_bits_inline x.bv f.bv hxb
  refine ⟨u8_ext' ?_, fun h => u8_ext' ?_⟩
  · simp only [UScalar.wrapping_shr_UScalar_bv_eq, UScalar.bv_or, UScalar.bv_and,
      UScalar.wrapping_shl_UScalar_bv_eq, h1, hone]
    exact k1
  · have hb := congrArg UScalar.bv h
    simp only [UScalar.bv_and, UScalar.bv_or, UScalar.wrapping_shl_UScalar_bv_eq, h1, hone, hzero] at hb
    simp only [UScalar.bv_and, hone, hzero]
    exact k2 hb

theorem flags_sat (f : U8) :
    ¬ UScalar.wrapping_shr_UScalar
        (UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT scope_backend.FREE_SHIFT ||| (f &&& 1#u8))
        scope_backend.FREE_SHIFT < scope_backend.FREE_SAT ∧
      ((UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT scope_backend.FREE_SHIFT ||| (f &&& 1#u8)) &&&
        1#u8 = 0#u8 → (f &&& 1#u8) = 0#u8) := by
  rw [free_shift_val, free_sat_val]
  have h1 : (1#u8 : U8).bv.toNat % UScalarTy.U8.numBits = 1 := by decide
  have hone : (1#u8 : U8).bv = 1#8 := rfl
  have hzero : (0#u8 : U8).bv = 0#8 := rfl
  have h127 : (127#u8 : U8).bv = 127#8 := rfl
  obtain ⟨k1, k2⟩ := flag_bits_sat f.bv
  have hshr : UScalar.wrapping_shr_UScalar
      (UScalar.wrapping_shl_UScalar 127#u8 1#u8 ||| (f &&& 1#u8)) 1#u8 = 127#u8 := by
    apply u8_ext'
    simp only [UScalar.wrapping_shr_UScalar_bv_eq, UScalar.bv_or, UScalar.bv_and,
      UScalar.wrapping_shl_UScalar_bv_eq, h1, hone, h127]
    exact k1
  refine ⟨by rw [hshr]; decide, fun h => u8_ext' ?_⟩
  have hb := congrArg UScalar.bv h
  simp only [UScalar.bv_and, UScalar.bv_or, UScalar.wrapping_shl_UScalar_bv_eq, h1, hone, hzero, h127] at hb
  simp only [UScalar.bv_and, hone, hzero]
  exact k2 hb

theorem or_low_zero {f1 f2 : U8} (h : ((f1 ||| f2) &&& 1#u8) = 0#u8) :
    (f1 &&& 1#u8) = 0#u8 ∧ (f2 &&& 1#u8) = 0#u8 := by
  have hone : (1#u8 : U8).bv = 1#8 := rfl
  have hzero : (0#u8 : U8).bv = 0#8 := rfl
  have hb := congrArg UScalar.bv h
  simp only [UScalar.bv_and, UScalar.bv_or, hone, hzero] at hb
  obtain ⟨c1, c2⟩ := or_low_bits f1.bv f2.bv hb
  exact ⟨u8_ext' (by simp only [UScalar.bv_and, hone, hzero]; exact c1),
    u8_ext' (by simp only [UScalar.bv_and, hone, hzero]; exact c2)⟩

/-- The binary cell written from children `pa`, `pb` (both with short loose bounds): its loose bound
is the children's combined bound, its flags pack the combined free bound (inline, or saturated with
the bound recorded in the tail) and the children's polymorphism bits, and its mask field is exact. -/
theorem binary_cell_meta {L : verified_arena.Arena level_ast.Univ} {s S : scope_backend.Storage}
    {ea eb i a b u : U32} {kind : scope_backend.PackedKind} {binder : Bool}
    {pa pb : scope_backend.PackedNode} {flags : U8} {raw ra rb : RawTerm}
    (cma : CellMetaOK L s ea pa ra) (cmb : CellMetaOK L s eb pb rb)
    (hra : pa.rng ≠ core.num.U16.MAX) (hrb : pb.rng ≠ core.num.U16.MAX) (hmask : MaskEnc S u raw)
    (hl : raw.looseBound = max ra.looseBound (rb.looseBound - if binder then 1 else 0))
    (hf : raw.freeBound = max ra.freeBound rb.freeBound)
    (hp : ra.LevelsOK (LevelClosedA (arenaCell L)) → rb.LevelsOK (LevelClosedA (arenaCell L)) →
      raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hflags : (inlineFree pa < scope_backend.FREE_SAT ∧ inlineFree pb < scope_backend.FREE_SAT ∧
        flags = UScalar.wrapping_shl_UScalar (core.cmp.impls.OrdU8.max (inlineFree pa) (inlineFree pb))
          scope_backend.FREE_SHIFT ||| ((pa.flags ||| pb.flags) &&& 1#u8)) ∨
      ((¬ inlineFree pa < scope_backend.FREE_SAT ∨ ¬ inlineFree pb < scope_backend.FREE_SAT) ∧
        flags = UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT scope_backend.FREE_SHIFT |||
          ((pa.flags ||| pb.flags) &&& 1#u8) ∧
        ∃ free : U32, tailBound S i.val = some free ∧ free.val = max ra.freeBound rb.freeBound)) :
    CellMetaOK L S i ⟨a, b, u, kind, flags, core.cmp.impls.OrdU16.max pa.rng
      (core.num.U16.saturating_sub pb.rng (core.convert.num.FromU16Bool.from binder))⟩ raw := by
  have hpa : pa.rng.val < 65535 := by
    have : pa.rng.val ≠ 65535 := fun he => hra (UScalar.eq_of_val_eq (by rw [he, u16max_val]))
    have : pa.rng.val < 65536 := by scalar_tac
    omega
  have hpb : pb.rng.val < 65535 := by
    have : pb.rng.val ≠ 65535 := fun he => hrb (UScalar.eq_of_val_eq (by rw [he, u16max_val]))
    have : pb.rng.val < 65536 := by scalar_tac
    omega
  have hrng : (core.cmp.impls.OrdU16.max pa.rng (core.num.U16.saturating_sub pb.rng
      (core.convert.num.FromU16Bool.from binder))).val =
      max pa.rng.val (pb.rng.val - if binder then 1 else 0) := by
    rw [u16_max_val, u16_sat_sub_val]
    cases binder <;> rfl
  have hne : core.cmp.impls.OrdU16.max pa.rng (core.num.U16.saturating_sub pb.rng
      (core.convert.num.FromU16Bool.from binder)) ≠ core.num.U16.MAX :=
    u16_ne_max_of_lt (by rw [hrng]; omega)
  refine ⟨fun hlt => ?_, fun hns => ?_, fun _ => ?_, fun hm => absurd hm hne, fun _ => hmask, fun hz => ?_⟩
  · rcases hflags with ⟨hfa, hfb, rfl⟩ | ⟨-, rfl, -⟩
    · rw [lt_free_sat_iff] at hfa hfb
      obtain ⟨k1, -⟩ := flags_inline (f := pa.flags ||| pb.flags) (x := core.cmp.impls.OrdU8.max
        (inlineFree pa) (inlineFree pb)) (by rw [u8_max_val]; omega)
      change (UScalar.wrapping_shr_UScalar _ scope_backend.FREE_SHIFT).val = _
      rw [k1, u8_max_val, cma.freeInline ((lt_free_sat_iff _).mpr hfa),
        cmb.freeInline ((lt_free_sat_iff _).mpr hfb), hf]
    · exact absurd hlt (flags_sat _).1
  · rcases hflags with ⟨hfa, hfb, rfl⟩ | ⟨hsat, rfl, free, htb, hfv⟩
    · rw [lt_free_sat_iff] at hfa hfb
      obtain ⟨k1, -⟩ := flags_inline (f := pa.flags ||| pb.flags) (x := core.cmp.impls.OrdU8.max
        (inlineFree pa) (inlineFree pb)) (by rw [u8_max_val]; omega)
      refine absurd ?_ hns
      change UScalar.wrapping_shr_UScalar _ scope_backend.FREE_SHIFT < _
      rw [k1, lt_free_sat_iff, u8_max_val]
      omega
    · refine ⟨free, free_slow_of_tail htb, hfv.trans hf.symm, ?_⟩
      rcases hsat with h | h
      · obtain ⟨f, -, hfv', h127⟩ := cma.freeSat h; omega
      · obtain ⟨f, -, hfv', h127⟩ := cmb.freeSat h; omega
  · rw [hrng, cma.short hra, cmb.short hrb, hl]
  · rcases hflags with ⟨hfa, hfb, rfl⟩ | ⟨-, rfl, -⟩
    · rw [lt_free_sat_iff] at hfa hfb
      obtain ⟨-, k2⟩ := flags_inline (f := pa.flags ||| pb.flags) (x := core.cmp.impls.OrdU8.max
        (inlineFree pa) (inlineFree pb)) (by rw [u8_max_val]; omega)
      obtain ⟨c1, c2⟩ := or_low_zero (k2 hz)
      exact hp (cma.poly c1) (cmb.poly c2)
    · obtain ⟨c1, c2⟩ := or_low_zero ((flags_sat _).2 hz)
      exact hp (cma.poly c1) (cmb.poly c2)

end Layered.Terms
