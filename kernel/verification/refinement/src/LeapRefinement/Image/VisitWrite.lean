module

public import LeapRefinement.Image.StreamRead
public import LeapRefinement.Image.WriterHost

/-!
# The declaration visit of the fresh encoder

Running the callback of `write_decls` over a list of entries (`visitFold`) to a success appends one
eight-word record per entry to the `DECLS` section and nothing else (`visitFold_writes`). Each
record reads back, over any image holding the returned pool, as its entry's declaration at its key
(`RecReads`). The pool only grows, the record counter counts the entries, and the declaration index
is the input's with each entry's key slot set to its one-based record number (`idxAfter`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

/-- A record reads back, over an image holding the pool `q`, as declaration `d` at key `k`. -/
def RecReads (q : Kernel.snapshot.encode.Pools) (k : U32) (d : Kernel.env.Decl) (rec : List U32) : Prop :=
  ∀ b dir Wd Bd i, PoolReads b dir Wd Bd → PoolIn Wd Bd q → record b dir DECLS 8 i = some (wordsN rec) →
    ∃ row, decodeDecl b dir i = some (k.val, row) ∧ declK row = some { d with «name» := k }

theorem RecReads.mono {q q' : Kernel.snapshot.encode.Pools} {k : U32} {d : Kernel.env.Decl} {rec : List U32}
    (h : RecReads q k d rec) (hx : PoolExt q q') : RecReads q' k d rec :=
  fun b dir Wd Bd i hr hin hrec => h b dir Wd Bd i hr (hin.of_ext hx) hrec

/-- The declaration index after the visit: each entry's key slot holds its one-based record number. -/
def idxAfter {α : Type} (l : List Nat) (w : Nat) : List (U32 × α) → List Nat
  | [] => l
  | e :: es => idxAfter (l.set e.1.val (w + 1)) (w + 1) es

theorem u32s_view {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) {x x' : Kernel.flat.writer.Writer W} {id : Usize}
    {words : Slice U32} {done : List (List U8)} {cur : List U8} (hx : WriterAt abs x done cur)
    (h : Kernel.flat.writer.Writer.u32s wi si x id words = Result.ok (.Ok (), x')) :
    ∃ done' cur', WriterAt abs x' done' cur' ∧ done.length ≤ done'.length ∧ done'.length + 1 = id.val ∧
      ∀ j, secView done' cur' j =
        if j = id.val - 1 then secView done cur j ++ leBytes32 words.val else secView done cur j := by
  obtain ⟨hge, -, hx'⟩ := writer_u32s hs hx h
  exact ⟨_, _, hx', openAt_length_ge, openAt_length hge, fun j => secView_put hge j⟩

theorem vec_index_mut_spec {T : Type} {v : alloc.vec.Vec T} {i : Usize} {x : T} {back : T → alloc.vec.Vec T}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = Result.ok (x, back)) :
    i.val < v.val.length ∧ ∀ y, (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut at h
  obtain ⟨⟨o, bk⟩, ho, h⟩ := bind_eq_ok h
  simp only [core.slice.index.Usize.index_mut,
    Slice.index_mut_usize] at ho
  obtain ⟨y0, hy0, ho⟩ := bind_eq_ok ho
  rw [index_usize_eq] at hy0
  have hvs : v.val = v.slice.val := rfl
  have hlt : i.val < v.val.length := by
    rw [hvs]
    by_contra hc
    rw [dite_eq_right hc] at hy0
    exact absurd hy0 (by simp)
  cases Result.ok_injective ho
  cases Result.ok_injective h
  refine ⟨hlt, fun y => ?_⟩
  change (v.slice.set i y).val = v.val.set i.val y
  rw [Slice.set_val_eq, hvs]


theorem wordsN_set (l : List U32) (n : Nat) (y : U32) : wordsN (l.set n y) = (wordsN l).set n y.val := by
  simp [wordsN, List.map_set]

/-- The callback of `write_decls` over entries in order, to a success: one decodable record per
entry appended to `DECLS`, the pool extended, the counter advanced and the index slots set. -/
theorem visitFold_writes {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W}
    {abs : W → FileSink} (hs : SinkFollows wi si abs) :
    ∀ (es : List (U32 × alloc.sync.Arc Kernel.env.Decl)) (c : Kernel.snapshot.encode.write_decls.closure W)
      (done : List (List U8)) (cur : List U8) (cf : Kernel.snapshot.encode.write_decls.closure W),
      WriterAt abs c.2.2.2 done cur → c.2.1.val + es.length < 2 ^ 32 →
      visitFold wi si es c = Result.ok (.Ok (), cf) →
      ∃ recs : List (List U32),
        List.Forall₂ (fun rec e => rec.length = 8 ∧ RecReads cf.1 e.1 e.2 rec) recs es ∧
        PoolExt c.1 cf.1 ∧ cf.2.1.val = c.2.1.val + es.length ∧
        wordsN cf.2.2.1.val = idxAfter (wordsN c.2.2.1.val) c.2.1.val es ∧
        (∀ e ∈ es, e.1.val < c.2.2.1.val.length) ∧
        ∃ done' cur', WriterAt abs cf.2.2.2 done' cur' ∧ done.length ≤ done'.length ∧
          ∀ j, secView done' cur' j = if j = Kernel.flat.DECLS.val - 1 then
            secView done cur j ++ leBytes32 recs.flatten else secView done cur j
  | [], c, done, cur, cf, hx, _, h => by
    rw [visitFold.eq_def] at h
    dsimp only at h
    cases Result.ok_injective h
    refine ⟨[], .nil, PoolExt.refl _, by simp, rfl, by simp, done, cur, hx, Nat.le_refl _, fun j => ?_⟩
    split <;> simp [leBytes32]
  | e :: es, c, done, cur, cf, hx, hfit, h => by
    rw [visitFold.eq_def] at h
    dsimp only at h
    obtain ⟨⟨r, c', rest⟩, hc, h⟩ := bind_eq_ok h
    cases r with
    | Err err => exact absurd (Result.ok_injective h) (by simp)
    | Ok u =>
    obtain ⟨k, d⟩ := e
    obtain ⟨pool, written, idx, x⟩ := c
    unfold Kernel.snapshot.encode.write_decls.closure.Insts.CoreOpsFunctionFnMutPairShared4U32Shared5ArcDeclResultTupleError.call_mut at hc
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hc
    obtain ⟨⟨rec, p1⟩, hrec, hc⟩ := bind_eq_ok hc
    obtain ⟨i2, hi2, hc⟩ := bind_eq_ok hc
    obtain ⟨⟨y0, back⟩, hix, hc⟩ := bind_eq_ok hc
    obtain ⟨⟨r1, w1⟩, hw1, hc⟩ := bind_eq_ok hc
    have hh := Result.ok_injective hc
    have hr1 := congrArg Prod.fst hh
    have hc' := congrArg (fun t => t.2.1) hh
    simp only at hr1 hc'
    subst hr1 hc'
    simp only at hx hfit ⊢
    have hlen1 : written.val + 1 < 2 ^ 32 := by simp at hfit; omega
    have hwv : (Usize.wrapping_add written 1#usize).val = written.val + 1 := wadd_one rfl hlen1
    have hi2v : i2.val = written.val + 1 := by rw [narrow_val hi2, hwv]
    have hkv : (UScalar.cast UScalarTy.Usize k).val = k.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le k.bv.isLt (Nat.pow_le_pow_right (by decide) (by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
    obtain ⟨hkl, hback⟩ := vec_index_mut_spec hix
    rw [hkv] at hkl hback
    obtain ⟨hext1, hreads⟩ := decl_record_reads hrec
    obtain ⟨done1, cur1, hx1, hl1, -, hv1⟩ := u32s_view hs hx hw1
    obtain ⟨recs, hF, hext2, hwr, hidx, hkeys, done', cur', hx', hl', hv'⟩ :=
      visitFold_writes hs es (p1, Usize.wrapping_add written 1#usize, back i2, w1) done1 cur1 cf hx1
        (by simp only; rw [hwv]; simp at hfit; omega) h
    have hsv : (Std.Array.to_slice rec).val = rec.val := by simp [Std.Array.to_slice, Slice.from_val]
    refine ⟨rec.val :: recs, .cons ⟨by simp, RecReads.mono (fun b dir Wd Bd i hr hin hrd => hreads b dir Wd Bd i hr hin hrd)
      hext2⟩ hF, hext1.trans hext2, ?_, ?_, ?_, done', cur', hx', hl1.trans hl', fun j => ?_⟩
    · simp only at hwr; rw [hwr, hwv]; simp; omega
    · simp only at hidx
      rw [hidx, hback, wordsN_set, hi2v, hwv]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hkl
      · have := hkeys e he
        simp only at this
        rw [hback] at this
        simpa using this
    · rw [hv', hv1]
      split
      · simp [hsv, leBytes32_append, List.append_assoc]
      · rfl


/-- A successful visit indexes every entry's key within the declaration index. -/
theorem visitFold_keys {W : Type} {wi : Kernel.core.io.write.Write W} {si : Kernel.core.io.seek.Seek W} :
    ∀ (es : List (U32 × alloc.sync.Arc Kernel.env.Decl)) (c cf : Kernel.snapshot.encode.write_decls.closure W),
      visitFold wi si es c = Result.ok (.Ok (), cf) → ∀ e ∈ es, e.1.val < c.2.2.1.val.length
  | [], _, _, _ => by simp
  | e :: es, c, cf, h => by
    rw [visitFold.eq_def] at h
    dsimp only at h
    obtain ⟨⟨r, c', rest⟩, hc, h⟩ := bind_eq_ok h
    cases r with
    | Err err => exact absurd (Result.ok_injective h) (by simp)
    | Ok u =>
    obtain ⟨k, d⟩ := e
    obtain ⟨pool, written, idx, x⟩ := c
    unfold Kernel.snapshot.encode.write_decls.closure.Insts.CoreOpsFunctionFnMutPairShared4U32Shared5ArcDeclResultTupleError.call_mut at hc
    simp only [lift, alloc.sync.Arc.deref, Std.bind_ok] at hc
    obtain ⟨⟨rec, p1⟩, -, hc⟩ := bind_eq_ok hc
    obtain ⟨i2, -, hc⟩ := bind_eq_ok hc
    obtain ⟨⟨y0, back⟩, hix, hc⟩ := bind_eq_ok hc
    obtain ⟨⟨r1, w1⟩, -, hc⟩ := bind_eq_ok hc
    have hh := Result.ok_injective hc
    have hc' := congrArg (fun t => t.2.1) hh
    simp only at hc'
    subst hc'
    have hkv : (UScalar.cast UScalarTy.Usize k).val = k.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le k.bv.isLt (Nat.pow_le_pow_right (by decide) (by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
    obtain ⟨hkl, hback⟩ := vec_index_mut_spec hix
    rw [hkv] at hkl hback
    have ih := visitFold_keys es _ cf h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hkl
    · have := ih e he
      simp only at this
      rw [hback] at this
      simpa using this

/-- A strictly ascending list of naturals below `n` has at most `n` entries. -/
theorem ascending_length_le : ∀ (l : List Nat) (n : Nat), l.Pairwise (· < ·) → (∀ x ∈ l, x < n) → l.length ≤ n
  | [], _, _, _ => Nat.zero_le _
  | x :: l, n, hp, hb => by
    rw [List.pairwise_cons] at hp
    have hx := hb x (by simp)
    have := ascending_length_le l n hp.2 (fun y hy => hb y (by simp [hy]))
    have hl : ∀ y ∈ l, x < y := hp.1
    -- the tail lies in (x, n), so it has at most n - x - 1 entries
    have key : ∀ (l : List Nat) (m : Nat), m < n → l.Pairwise (· < ·) → (∀ y ∈ l, m < y ∧ y < n) →
        l.length + m + 1 ≤ n := by
      intro l
      induction l with
      | nil => intro m hm _ _; simp; omega
      | cons y l ih =>
        intro m hm hp h
        rw [List.pairwise_cons] at hp
        have hy := h y (by simp)
        have := ih y hy.2 hp.2 (fun z hz => ⟨hp.1 z hz, (h z (by simp [hz])).2⟩)
        simp; omega
    have := key l x hx hp.2 (fun y hy => ⟨hl y hy, hb y (by simp [hy])⟩)
    simp; omega

end Leap.Image
