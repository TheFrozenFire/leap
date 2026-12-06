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
  exact ⟨_, _, hx', openAt_length_ge, fun j hj => by rw [secView_put hge, ite_eq_right hj]⟩

theorem u64s_frame (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {words : Slice U64} (h : Kernel.flat.writer.Writer.u64s wi si x id words = Result.ok (.Ok (), x')) :
    SecFrame abs (· = id.val - 1) x x' := by
  intro d0 c0 hx
  obtain ⟨hge, -, hx'⟩ := writer_u64s hs hx h
  exact ⟨_, _, hx', openAt_length_ge, fun j hj => by rw [secView_put hge, ite_eq_right hj]⟩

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

/-- `write_meta`'s loop over a fresh image writes only the metadata sections. -/
theorem meta_loop_frame (hs : SinkFollows wi si abs) {inp : Kernel.parse.Input} :
    ∀ (out : Kernel.flat.writer.Writer W) (ms : Usize) (mec : U32) (me : alloc.vec.Vec U64)
      (st : Kernel.scope_backend.Storage) (iter : core.ops.range.Range Usize) out',
      Kernel.snapshot.encode.write_meta_loop wi si out inp none ms mec me st iter =
        Result.ok (Sum.inr (.Ok (), out')) →
      SecFrame abs (fun j => j = Kernel.flat.META.val - 1 ∨ j = Kernel.flat.META_ESC.val - 1) out out' := by
  partial_induct Kernel.snapshot.encode.write_meta_loop
  intro f ih out ms mec me st iter out' h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    simp only [Std.bind_ok] at hs1
    obtain ⟨⟨r, out2⟩, hw, hs1⟩ := bind_eq_ok hs1
    simp only [uncurry_apply_pair] at hs1
    cases Result.ok_injective hs1
    simp only at h
    have hh := Result.ok_injective h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact (u64s_frame hs hw).mono fun j hj => Or.inr hj
  | some i1 =>
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨m, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨loose, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨mask, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨s3, hs3, hs1⟩ := bind_eq_ok hs1
    obtain ⟨s4, hs4, hs1⟩ := bind_eq_ok hs1
    obtain ⟨s5, hs5, hs1⟩ := bind_eq_ok hs1
    -- the fast path writes one `META` word and continues, or falls back to the escape
    have h3 : (∃ out1 x, s3 = Sum.inr (Sum.inl (out1, x)) ∧
        SecFrame abs (fun j => j = Kernel.flat.META.val - 1) out out1) ∨
        (∃ it, s3 = Sum.inl it) ∨ (∃ r out1, s3 = Sum.inr (Sum.inr (r, out1)) ∧ r ≠ .Ok ()) := by
      split at hs3
      · obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        split at hs3
        · obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          split at hs3
          · obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
            obtain ⟨⟨r, out1⟩, hw, hs3⟩ := bind_eq_ok hs3
            simp only [uncurry_apply_pair] at hs3
            cases r with
            | Ok u =>
              cases u
              exact Or.inl ⟨out1, _, (Result.ok_injective hs3).symm, u32s_frame hs hw⟩
            | Err e => exact Or.inr (Or.inr ⟨_, _, (Result.ok_injective hs3).symm, by simp⟩)
          · exact Or.inr (Or.inl ⟨_, (Result.ok_injective hs3).symm⟩)
        · exact Or.inr (Or.inl ⟨_, (Result.ok_injective hs3).symm⟩)
      · exact Or.inr (Or.inl ⟨_, (Result.ok_injective hs3).symm⟩)
    have h4 : (∃ out1 rest, s4 = Sum.inl (out1, rest) ∧
        SecFrame abs (fun j => j = Kernel.flat.META.val - 1) out out1) ∨
        (∃ r out1, s4 = Sum.inr (r, out1) ∧ r ≠ .Ok ()) := by
      rcases h3 with ⟨out1, x, rfl, hf⟩ | ⟨it, rfl⟩ | ⟨r, out1, rfl, hr⟩
      · simp only at hs4
        exact Or.inl ⟨out1, _, (Result.ok_injective hs4).symm, hf⟩
      · simp only at hs4
        obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
        obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
        obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
        obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
        obtain ⟨⟨r1, out1⟩, hw, hs4⟩ := bind_eq_ok hs4
        simp only [uncurry_apply_pair] at hs4
        cases r1 with
        | Ok u =>
          simp only at hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
          cases u
          exact Or.inl ⟨out1, _, (Result.ok_injective hs4).symm, u32s_frame hs hw⟩
        | Err e =>
          simp only at hs4
          exact Or.inr ⟨_, _, (Result.ok_injective hs4).symm, by simp⟩
      · simp only at hs4
        exact Or.inr ⟨r, out1, (Result.ok_injective hs4).symm, hr⟩
    rcases h4 with ⟨out1, rest, rfl, hf⟩ | ⟨r, out1, rfl, hr⟩
    · simp only [uncurry_apply_pair] at hs5
      cases Result.ok_injective hs5
      simp only at hs1
      cases Result.ok_injective hs1
      simp only [uncurry_apply_pair] at h
      exact (hf.mono fun j hj => Or.inl hj).same (ih _ _ _ _ _ _ _ h)
    · simp only at hs5
      cases Result.ok_injective hs5
      simp only at hs1
      cases Result.ok_injective hs1
      simp only at h
      exact absurd (Result.ok_injective h) (by simp)

theorem words_ext {p p' : Kernel.snapshot.encode.Pools} {s : Slice U32} {r : U32 × U32}
    (h : Kernel.snapshot.encode.Pools.impl.words p s = Result.ok (r, p')) : PoolExt p p' := by
  obtain ⟨st, n⟩ := r
  obtain ⟨-, -, hb, hbb, hby, hw, -⟩ := pools_words h
  exact ⟨hb, hbb, by rw [hw]; exact List.prefix_append _ _, by rw [hby]⟩

theorem bytes_ext {p p' : Kernel.snapshot.encode.Pools} {s : Slice U8} {a : Std.Array U32 3#usize}
    (h : Kernel.snapshot.encode.Pools.impl.bytes p s = Result.ok (a, p')) : PoolExt p p' := by
  obtain ⟨-, -, -, -, -, -, hb, hbb, hw, hby⟩ := pools_bytes h
  exact ⟨hb, hbb, by rw [hw], by rw [hby]; exact List.prefix_append _ _⟩

/-- The display closure of `write_names` only extends the pool. -/
theorem names_inner_pool {c : Kernel.snapshot.encode.write_names.closure.closure W} {t : alloc.sync.Arc Str}
    {r} (h : Kernel.snapshot.encode.write_names.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ArcStrTupleArrayU328U32U32.call_once
      wi si c t = Result.ok r) : PoolExt c.2 r.2.2 := by
  obtain ⟨nk, p⟩ := c
  unfold Kernel.snapshot.encode.write_names.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ArcStrTupleArrayU328U32U32.call_once at h
  cases nk with
  | Root =>
    simp only [lift, Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p1⟩, hb, h⟩ := bind_eq_ok h
    iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact bytes_ext hb
  | Str pre s =>
    simp only [lift, Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p2⟩, hb2, h⟩ := bind_eq_ok h
    iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (bytes_ext hb).trans (bytes_ext hb2)
  | Num pre n =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p1⟩, hb, h⟩ := bind_eq_ok h
    simp only [lift, Std.bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, p2⟩, hb2, h⟩ := bind_eq_ok h
    iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (bytes_ext hb).trans (bytes_ext hb2)

/-- The name closure of `write_names` only extends the pool, for a names arena whose cache is in a
given family. -/
theorem names_outer_pool (hlaw : UncachedReadLaw) {D : Type} {dec : Kernel.storage.Decoder D (alloc.sync.Arc Str)}
    {image : alloc.sync.Arc Kernel.flat.Image} {len : Usize}
    {c : Kernel.snapshot.encode.write_names.closure W} {k : Kernel.env.NameKey} {r}
    (hprov : ProvAt dec image len c.1.env.names.base)
    (h : Kernel.snapshot.encode.write_names.closure.Insts.CoreOpsFunctionFnOnceTupleShared3NameKeyTupleArrayU328U32U32.call_once
      wi si c k = Result.ok r) : PoolExt c.2.2 r.2.2.2 := by
  obtain ⟨inp, i1, p⟩ := c
  unfold Kernel.snapshot.encode.write_names.closure.Insts.CoreOpsFunctionFnOnceTupleShared3NameKeyTupleArrayU328U32U32.call_once at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  cases Result.ok_injective ha
  obtain ⟨⟨t, c1⟩, hu, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases Result.ok_injective h
  obtain ⟨v, r', -, hcall, -, hr2⟩ := hlaw.2.2.2 dec image len wi si _ _ _ _ hprov hu
  have := names_inner_pool hcall
  simp only at hr2 this ⊢
  rw [hr2]
  exact this

theorem names_loop_frame (hs : SinkFollows wi si abs) (hlaw : UncachedReadLaw) {inp : Kernel.parse.Input}
    {KD : Type} {keyDec : Kernel.storage.Decoder KD Kernel.env.NameKey} {keyImage : alloc.sync.Arc Kernel.flat.Image}
    {keyLen : Usize} (hK : ProvAt keyDec keyImage keyLen inp.env.name_keys.base)
    {SD : Type} {nameDec : Kernel.storage.Decoder SD (alloc.sync.Arc Str)} {nameImage : alloc.sync.Arc Kernel.flat.Image}
    {nameLen : Usize} (hN : ProvAt nameDec nameImage nameLen inp.env.names.base) :
    ∀ (iter : core.ops.range.Range Usize) (out : Kernel.flat.writer.Writer W) (pool : Kernel.snapshot.encode.Pools)
      (nh dh : alloc.vec.Vec U32) out' pool' nh' dh',
      Kernel.snapshot.encode.write_names_loop wi si iter out inp pool nh dh =
        Result.ok (Sum.inl (out', pool', nh', dh')) →
      SecFrame abs (· = Kernel.flat.NAMES.val - 1) out out' ∧ PoolExt pool pool' := by
  partial_induct Kernel.snapshot.encode.write_names_loop
  intro f ih iter out pool nh dh out' pool' nh' dh' h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    have hh := Result.ok_injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, -⟩ := hh
    exact ⟨SecFrame.refl _ _, PoolExt.refl _⟩
  | some i =>
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    cases Result.ok_injective ha
    obtain ⟨⟨⟨rec, nhash, dhash⟩, c⟩, hu, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, out1⟩, hw, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Err e => simp only at h; exact absurd (Result.ok_injective h) (by simp)
    | Ok u =>
      simp only at h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      cases u
      obtain ⟨hf, hp⟩ := ih _ _ _ _ _ _ _ _ _ h
      obtain ⟨v, r', -, hcall, -, hr2⟩ := hlaw.2.2.1 keyDec keyImage keyLen wi si _ _ _ _ hK hu
      have hpool := names_outer_pool hlaw (c := (inp, i, pool)) hN hcall
      simp only at hr2 hpool
      refine ⟨(u32s_frame hs hw).same hf, ?_⟩
      rw [← hr2] at hpool
      exact hpool.trans hp

end frames

end Leap.Image
