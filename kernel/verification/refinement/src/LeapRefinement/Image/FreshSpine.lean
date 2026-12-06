module

public import LeapRefinement.Image.VisitWrite

/-!
# The section writers of the fresh encoder

Each section writer of `encode`'s fresh branch changes only its own sections of the writer's view
(`SecFrame`), and those that extend the pool extend it (`PoolExt`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

section frames
variable {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W} {abs : W → FileSink}

theorem u32s_frame (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {words : Slice U32} (h : Kernel.flat.writer.Writer.u32s wi si x id words = Result.ok (.Ok (), x')) :
    SecFrame abs (· = id.val - 1) x x' := by
  intro d0 c0 hx
  obtain ⟨hge, -, hx'⟩ := writer_u32s hs hx h
  exact ⟨_, _, hx', openAt_length_ge, fun j hj => by rw [secView_put hge, if_neg hj]⟩

theorem u64s_frame (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {words : Slice U64} (h : Kernel.flat.writer.Writer.u64s wi si x id words = Result.ok (.Ok (), x')) :
    SecFrame abs (· = id.val - 1) x x' := by
  intro d0 c0 hx
  obtain ⟨hge, -, hx'⟩ := writer_u64s hs hx h
  exact ⟨_, _, hx', openAt_length_ge, fun j hj => by rw [secView_put hge, if_neg hj]⟩

theorem SecFrame.same {S : Nat → Prop} {x y z : Kernel.flat.writer.Writer W}
    (h : SecFrame abs S x y) (h' : SecFrame abs S y z) : SecFrame abs S x z :=
  (h.trans h').mono fun _ h => h.elim id id

theorem levels_loop_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (lh : alloc.vec.Vec U32) out' lh',
      Kernel.snapshot.encode.write_levels_loop wi si iter out inp lh = Result.ok (Sum.inl (out', lh')) →
      SecFrame abs (· = Kernel.flat.LEVELS.val - 1) out out' := by
  partial_induct Kernel.snapshot.encode.write_levels_loop
  intro f ih iter out lh out' lh' h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hh := Result.ok_injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, -⟩ := hh
    exact SecFrame.refl _ _
  | some i1 =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Err e => exact absurd (Result.ok_injective h) (by simp)
    | Ok u =>
      simp only at h
      obtain ⟨i2, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨y, bk⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases u
      exact (u32s_frame hs hw).same (ih _ _ _ _ _ h)

end frames

end Leap.Image
