import Proof.Nbe.CongruentSpines

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Reversing a nonempty iterator tail exposes its last element first. -/
theorem reverse_drop_last {α} (xs : List α) (i : Nat) (hi : i < xs.length) :
    (xs.drop i).reverse = xs[xs.length - 1] :: ((xs.take (xs.length - 1)).drop i).reverse := by
  have hb : xs.length - 1 < xs.length := by omega
  have ht : xs.drop (xs.length - 1) = [xs[xs.length - 1]] := by
    have h := List.drop_eq_getElem_cons hb
    simpa only [show xs.length - 1 + 1 = xs.length by omega, List.drop_length] using h
  have hs : xs = xs.take (xs.length - 1) ++ [xs[xs.length - 1]] := by
    simpa only [ht] using (List.take_append_drop (xs.length - 1) xs).symm
  conv_lhs => rw [hs, List.drop_append]
  have hl : (xs.take (xs.length - 1)).length = xs.length - 1 := by simp
  simp only [hl, Nat.sub_eq_zero_of_le (show i ≤ xs.length - 1 by omega)]
  simp only [List.drop_zero, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]

/-- A reverse-slice iterator step exposes the next remaining comparison pair. -/
theorem reverse_next_remaining {α} {iter iter' : core.iter.adapters.rev.Rev (core.slice.iter.Iter α)}
    {o : Option α}
    (h : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT α) iter = ok (o, iter')) :
    match o with
    | none => (iter.iter.slice.val.drop iter.iter.i).reverse = []
    | some p => (iter.iter.slice.val.drop iter.iter.i).reverse =
        p :: (iter'.iter.slice.val.drop iter'.iter.i).reverse := by
  change (do
    let (o, it) ← core.slice.iter.IteratorSliceIter.next_back iter.iter
    ok (o, ⟨it⟩)) = ok (o, iter') at h
  obtain ⟨⟨o1, it1⟩, hnext, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold core.slice.iter.IteratorSliceIter.next_back at hnext
  split at hnext
  · rename_i hi
    cases Result.ok_injective hnext
    convert reverse_drop_last iter.iter.slice.val iter.iter.i hi using 1 <;>
      simp [Slice.getElem_Nat_eq, Slice.from_val]
    exact Slice.getElem_Nat_eq _ _ (by omega)
  · rename_i hi
    cases Result.ok_injective hnext
    rw [List.drop_eq_nil_iff.mpr (by omega)]
    rfl

/-- Elimination-pair readings retain their bounds and origins after a call. -/
theorem ElimPairsIn.grow {R R' G G' key o pairs codes}
    (h : ElimPairsIn R G key o pairs codes) (hs : StoreExtends R R') (hg : GhostExtends G G' R) :
    ElimPairsIn R' G' key o pairs codes := by
  apply List.Forall₂.imp ?_ h
  intro p c ⟨hx, hy, hbx, hby, hux, huy⟩
  obtain ⟨cx, cy⟩ := c
  refine ⟨hx.mono hs, hy.mono hs, hbx, hby, ?_, ?_⟩
  · intro v heq
    have hx' := hx
    rw [heq] at hx'
    cases hx' with
    | app hv =>
      obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hv)
      rw [hg.vals v slot hslot]
      exact hux v heq
  · intro v heq
    have hy' := hy
    rw [heq] at hy'
    cases hy' with
    | app hv =>
      obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (Reads.isSome hv)
      rw [hg.vals v slot hslot]
      exact huy v heq

/-- Spine conversion compares every collected pair from the reverse iterator. -/
theorem conv_spines_loop1_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.conv_spines_loop1 W names (Proof.Core.body fs) := by
  intro iter self x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 out h G Δ codes key o hi hk ho hpairs
  dsimp only [Proof.Core.conv_spines_loop1, Proof.Core.body] at h
  obtain ⟨⟨next, iter'⟩, hnext, h⟩ := bind_eq_ok h
  have hremaining := reverse_next_remaining hnext
  cases next with
  | none =>
    rw [hremaining] at hpairs
    cases hpairs
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
      fun _ hr _ => by cases hr; exact fun _ _ _ _ _ => trivial⟩
  | some p =>
    rw [hremaining] at hpairs
    cases hpairs with
    | @cons p code ps tail hp htail =>
      obtain ⟨pos, ex, ey⟩ := p
      obtain ⟨cx, cy⟩ := code
      obtain ⟨hcx, hcy, hbcx, hbcy, hux, huy⟩ := hp
      have recurse : ∀ en G1 Δ1,
          GhostExtends G G1 (Rd.ofEngine names self) → FrameGrows Δ Δ1 → Inv W G1 Δ1 names en →
          EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en) →
          (∀ Δ', Δ'.Current G1.locals → o.Allows Δ' → ElimPairD W Δ' (cx, cy)) →
          Proof.Core.conv_spines_loop1 fs iter' en x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 = ok out →
          EnginePost W names G Δ self
            (match out with | .inl en => (.Ok true, en) | .inr p => p)
            (fun Δ' G' _ result => result = true → AtOrigin G' o Δ' fun Δ'' =>
              ElimPairsD W Δ'' ((cx, cy) :: tail)) := by
        intro en G1 Δ1 hg1 hf1 hi1 hs1 hhead hloop
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
          ih.conv_spines_loop1 iter' en x y sx sy ignored pairs sx1 sy1 slice env nodes metadata env1 out hloop
            G1 Δ1 _ key o hi1 (by rw [hf1.depth]; exact hk) (hf1.allows ho) (ElimPairsIn.grow htail hs1 hg1)
        refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, ?_⟩
        intro verdict hr ht Δ' hc hoa hp hs
        have htail' := hq2 verdict hr ht Δ' hc hoa hp hs
        have hhead' : ElimPairD W Δ' (cx, cy) := by
          have hlocal := hhead (Δ'.restrictTo G1.locals) rfl (by cases o <;> exact hoa)
          cases cx <;> cases cy <;> simp only [ElimPairD] at hlocal ⊢
          · exact hlocal.imp (fun h => h.unscoped trivial (by intro i l hl; rw [hc]; exact hg2.locals _ _ _ hl))
              (fun h => h.unscoped trivial (by intro i l hl; rw [hc]; exact hg2.locals _ _ _ hl))
          · exact hlocal
        exact ⟨hhead', htail'⟩
      cases ex with
      | App ax =>
        cases hcx with
        | app ha =>
          cases ey with
          | Proj n i =>
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            cases Result.ok_injective h
            exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
              fun _ hr ht => by cases hr; cases ht⟩
          | App ay =>
            cases hcy with
            | app hb =>
              repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
              obtain ⟨⟨result, en1⟩, hconv, h⟩ := bind_eq_ok h
              obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
                ih.conv self ax ay _ hconv G Δ _ _ hi ha hb (hbcx _ hk).1 (hbcy _ hk).1
                  (hux ax rfl _ ho) (huy ay rfl _ ho)
              cases result with
              | Err err =>
                repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                cases Result.ok_injective h
                exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
              | Ok same =>
                repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                split at h
                · rename_i hsame
                  repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                  exact recurse en1 G1 Δ1 hg1 hf1 hi1 hs1
                    (((hq1 same rfl hsame).conversionEvidence).restrict (LocalOrigin.Refines.join (hux ax rfl) (huy ay rfl))) h
                · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                  cases Result.ok_injective h
                  exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr ht => by cases hr; contradiction⟩
      | Proj n i =>
        cases hcx
        cases ey with
        | App ay =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
            fun _ hr ht => by cases hr; cases ht⟩
        | Proj m j =>
          cases hcy
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨same, heq, h⟩ := bind_eq_ok h
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          split at h
          · rename_i hsame
            have hequal := projection_eq_true (by simpa only [hsame] using heq)
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            exact recurse self G Δ (GhostExtends.refl G _) (FrameGrows.refl Δ) hi (EngineExtends.refl _)
              (fun _ _ _ => ⟨hequal.1, congrArg UScalar.val hequal.2⟩) h
          · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            cases Result.ok_injective h
            exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
              fun _ hr ht => by cases hr; contradiction⟩

end Kernel.Proof.Nbe
