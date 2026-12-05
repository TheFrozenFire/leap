import LeapRefinement.Models.Host

/-! # Length and append equations for base storage -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Layered.Check

/-- Well-formed length invariant on `storage.Base T`: `len` equals `values.len` (when `flat = none`)
or `sealed_len + tail.len` with empty `values` (when `flat = some f`). -/
def BaseLenWF {T : Type} (b : storage.Base T) : Prop :=
  match b.flat with
  | none => b.len.val = b.values.val.length
  | some f => b.values.val = [] ∧ b.len.val = f.sealed_len.val + f.tail.val.length

/-- Append-only extension relation on `storage.Base T`: `b` extends `b₀` by pushing elements,
so `storage.Base.truncate b b₀.len` restores `b₀` verbatim. -/
def BaseExtends {T : Type} (b₀ b : storage.Base T) : Prop :=
  BaseLenWF b₀ ∧ BaseLenWF b ∧ b₀.len.val ≤ b.len.val ∧
  match b₀.flat, b.flat with
  | none, none => b₀.values.val <+: b.values.val
  | some f₀, some f =>
    f.sealed_len = f₀.sealed_len ∧ f.prefix_len = f₀.prefix_len ∧
    f.pages = f₀.pages ∧ f.chunks = f₀.chunks ∧ f₀.tail.val <+: f.tail.val
  | _, _ => False

theorem BaseLenWF.default {T : Type} {b : storage.Base T}
    (h : storage.Base.Insts.CoreDefaultDefault.default T = Result.ok b) : BaseLenWF b := by
  unfold storage.Base.Insts.CoreDefaultDefault.default storage.Base.new at h
  cases Result.ok_injective h
  rfl

theorem BaseExtends.refl {T : Type} {b : storage.Base T} (hwf : BaseLenWF b) : BaseExtends b b := by
  refine ⟨hwf, hwf, Nat.le_refl _, ?_⟩
  cases b.flat with
  | none => exact List.prefix_refl _
  | some _ => exact ⟨rfl, rfl, rfl, rfl, List.prefix_refl _⟩

theorem BaseExtends.trans {T : Type} {a b c : storage.Base T}
    (h1 : BaseExtends a b) (h2 : BaseExtends b c) : BaseExtends a c := by
  obtain ⟨ha, hb, hle1, hm1⟩ := h1
  obtain ⟨_, hc, hle2, hm2⟩ := h2
  refine ⟨ha, hc, Nat.le_trans hle1 hle2, ?_⟩
  cases hfa : a.flat <;> cases hfb : b.flat <;> cases hfc : c.flat <;>
    simp only [hfa, hfb, hfc] at hm1 hm2 ⊢
  · exact hm1.trans hm2
  · exact ⟨hm2.1.trans hm1.1, hm2.2.1.trans hm1.2.1, hm2.2.2.1.trans hm1.2.2.1,
      hm2.2.2.2.1.trans hm1.2.2.2.1, hm1.2.2.2.2.trans hm2.2.2.2.2⟩

theorem base_push_extends_and_index {T : Type} {b b' : storage.Base T} {x : T}
    (hwf : BaseLenWF b) (hpush : storage.Base.push b x = Result.ok b') :
    BaseExtends b b' ∧
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index b' b.len = Result.ok x := by
  unfold storage.Base.push at hpush
  simp only [lift, bind_ok] at hpush
  obtain ⟨len1, hlen1, hpush⟩ := bind_eq_ok hpush
  cases hf : b.flat with
  | none =>
    rw [hf] at hpush
    obtain ⟨v1, hv1, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hv1Val := vec_push_val hv1
    have hlenVal : len1.val = b.len.val + 1 := uscalar_checked_add_expect_val hlen1
    have hwf0 : b.len.val = b.values.val.length := by simpa [BaseLenWF, hf] using hwf
    have hwf' : BaseLenWF { values := v1, len := len1, flat := none } := by
      simp [BaseLenWF, hlenVal, hv1Val, hwf0]
    refine ⟨⟨hwf, hwf', by dsimp only; omega, by simp [hf, hv1Val]⟩, ?_⟩
    unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index storage.Base.get
      core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    dsimp only [alloc.vec.Vec.deref]
    have hget : v1.val[b.len.val]? = some x := by rw [hv1Val, hwf0]; simp
    simp [hget, core.option.Option.expect]
  | some fl =>
    rw [hf] at hpush
    obtain ⟨v1, hv1, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hv1Val := vec_push_val hv1
    have hlenVal : len1.val = b.len.val + 1 := uscalar_checked_add_expect_val hlen1
    have hwf0 : b.values.val = [] ∧ b.len.val = fl.sealed_len.val + fl.tail.val.length := by
      simpa [BaseLenWF, hf] using hwf
    have hwf' : BaseLenWF { b with len := len1, flat := some { fl with tail := v1 } } := by
      simp [BaseLenWF, hwf0.1, hlenVal, hv1Val, hwf0.2, Nat.add_assoc]
    refine ⟨⟨hwf, hwf', by dsimp only; omega, by simp [hf, hv1Val]⟩, ?_⟩
    unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index storage.Base.get
    have hNilGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T)
        (alloc.vec.Vec.deref b.values) b.len = Result.ok none := by
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
      dsimp only [alloc.vec.Vec.deref]
      simp [hwf0.1]
    dsimp only
    rw [hNilGet]
    simp only [bind_ok, core.option.Option.is_none, Option.isNone,
      Bool.false_eq_true, ↓reduceIte]
    unfold storage.Base.get_packed core.option.Option.as_ref
    dsimp only
    have hge : b.len ≥ fl.sealed_len := by scalar_tac
    simp only [hge, ↓reduceIte, bind_ok]
    simp only [lift, bind_ok]
    have hidxVal : (b.len.wrapping_sub fl.sealed_len).val = b.len.val - fl.sealed_len.val :=
      uscalar_wrapping_sub_val b.len fl.sealed_len hge
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    dsimp only [alloc.vec.Vec.deref]
    have hget : v1.val[(b.len.wrapping_sub fl.sealed_len).val]? = some x := by
      rw [hidxVal, hwf0.2, Nat.add_sub_cancel_left, hv1Val]; simp
    simp only [bind_ok, Slice.getElem?_Usize_eq, Slice.from_val, hget, core.option.Option.expect, ofOption]

end Layered.Check
