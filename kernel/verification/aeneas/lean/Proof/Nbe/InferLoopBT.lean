import Proof.Nbe.InferLoopSupportBT
import Proof.Nbe.BinderMaskBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The reverse iterator consumes the last remaining syntactic argument. -/
theorem infer_nextBT {α : Type} {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter α)}
    {a it} (h : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT α)
      iter = ok (a, it)) :
    match a with
    | none => (iter.iter.slice.val.drop iter.iter.i).reverse = []
    | some a => (iter.iter.slice.val.drop iter.iter.i).reverse =
        a :: (it.iter.slice.val.drop it.iter.i).reverse := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next at h
  change (do
    let (o, it) ← core.slice.iter.IteratorSliceIter.next_back iter.iter
    ok (o, ⟨it⟩)) = ok (a, it) at h
  unfold core.slice.iter.IteratorSliceIter.next_back at h
  split at h
  · rename_i hlt
    simp only [Aeneas.Std.uncurry, bind_ok] at h
    cases Result.ok_injective h
    have hlast : iter.iter.slice.val = iter.iter.slice.val.take (iter.iter.slice.val.length - 1) ++
        [iter.iter.slice.val[iter.iter.slice.val.length - 1]] := by
      have htake := List.take_succ_eq_append_getElem (l := iter.iter.slice.val)
        (i := iter.iter.slice.val.length - 1) (by omega)
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ iter.iter.slice.val.length)] using htake
    have hd := congrArg (fun xs : List α => (xs.drop iter.iter.i).reverse) hlast
    rw [List.drop_append_of_le_length (by simp; omega), List.reverse_append] at hd
    dsimp only
    rw [Slice.getElem_Nat_eq _ _ (by omega)]
    simpa only [Slice.from_val, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] using hd
  · rename_i hge
    simp only [Aeneas.Std.uncurry, bind_ok] at h
    cases Result.ok_injective h
    simp [List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt hge)]

/-- Application traversal checks arguments at full grade, evaluates only used
arguments, and retains suspended instantiation across recursive iterations. -/
theorem infer_compound_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hunused : UnusedValueBT W names) :
    Contract.infer_compound_loop W names (Proof.Core.body fs) := by
  intro iter self check env e head args ty prior out h G Δ σ key o tc hi he hscE hoe hk hu ht hterms hscArgs
  dsimp only [Proof.Core.infer_compound_loop, Proof.Core.body] at h
  obtain ⟨⟨next, iter1⟩, hn, h⟩ := bind_eq_ok h
  have hnext := infer_nextBT hn
  cases next with
  | none =>
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ty_value_stateBT ih hc1 hi ht hk hu
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t hr => ?_⟩
    obtain ⟨T, hT, hscT, hot, hatT⟩ := hq1 t hr
    exact ⟨T, hT, hscT, hot, hatT.mono fun Δ'' hm => hnext ▸ InferAppsBT.done hm⟩
  | some a =>
    have hoa := hterms a (by rw [hnext]; simp)
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ty_pi_stateBT ih hc1 hi ht hk hu
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    cases r1 with
    | Err err =>
      cases Result.ok_injective hr
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok p =>
      obtain ⟨P, hP, hscP, hop, hatP, hcap, hscTerms⟩ := hq1 p rfl
      obtain ⟨checked, hcheck, hr⟩ := bind_eq_ok hr
      change inferArgCheckBT fs en1 p e env a check iter1 = ok checked at hcheck
      have hoe1 : (G1.handles.env env).Refines o := by rw [hg1.envBT he]; exact hoe
      have hoa1 : (termOrigin W Δ1 a).Refines o := by rw [termOrigin_frameBT hf1]; exact hoa
      have hchecked := inferArgCheck_specBT ih hcheck hi1 hP hscP hop hcap hscTerms (he.mono hs1) hscE hoe1 hoa1
        (by rw [hf1.termLocals]; exact hscArgs a (by rw [hnext]; simp))
        (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1)
      cases checked with
      | inr errOut =>
        cases Result.ok_injective hr
        cases Result.ok_injective h
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hchecked
        exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun d hd => False.elim (hq2 d hd)⟩
      | inl checked =>
        rcases checked with ⟨en2, it⟩
        obtain ⟨hit, G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hchecked
        subst it
        obtain ⟨⟨uses, en3⟩, hc3, hr⟩ := bind_eq_ok hr
        have hg02 := hg1.trans hg2 hs1
        have hf02 := hf1.trans hf2
        have hs02 := hs1.trans hs2
        obtain ⟨hen3, hyes, hno⟩ := piUsesBinder_of_invBT W names en2 p uses en3 G2 Δ2 P hc3 hi2 (hP.monoBT hs2)
        subst en3
        obtain ⟨selected, hselect, hr⟩ := bind_eq_ok hr
        change inferArgEvalBT fs en2 env a uses = ok selected at hselect
        have hoe2 : (G2.handles.env env).Refines o := by rw [hg02.envBT he]; exact hoe
        have hoa2 : (termOrigin W Δ2 a).Refines o := by rw [termOrigin_frameBT hf02]; exact hoa
        have hselected := inferArgEval_specBT ih hunused hselect hi2 (he.mono hs02) hscE hoe2 hoa2
          (hf02.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf02) (by rw [hf02.termLocals]; exact hscArgs a (by rw [hnext]; simp))
        obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
        cases selected with
        | inr errOut =>
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          cases Result.ok_injective h
          obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := hselected
          exact ⟨G3, Δ3, hg02.trans hg3 hs02, hf02.trans hf3, hi3, hs02.trans hs3, fun d hd => False.elim (hq3 d hd)⟩
        | inl selected =>
          rcases selected with ⟨en3, av⟩
          obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := hselected
          obtain ⟨A, hA, hscA, hoA, hatA⟩ := hq3 av rfl
          have hg03 := hg02.trans hg3 hs02
          have hf03 := hf02.trans hf3
          have hs03 := hs02.trans hs3
          obtain ⟨⟨r4, en4⟩, hc4, hr'⟩ := bind_eq_ok hr'
          have hop3 : (piOriginBT G3 p).Refines o := by rw [hP.originBT (hg2.trans hg3 hs2)]; exact hop
          obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := pi_apply_stateBT ih hc4 hi3 (hP.monoBT (hs2.trans hs3)) hscP hop3 hcap (hscTerms.frameBT (hf2.trans hf3))
            hA hscA hoA (hf03.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf03)
          have hg04 := hg03.trans hg4 hs03
          have hf04 := hf03.trans hf4
          have hs04 := hs03.trans hs4
          cases r4 with
          | Err err =>
            cases Result.ok_injective hr'
            cases Result.ok_injective hr
            cases Result.ok_injective h
            exact ⟨G4, Δ4, hg04, hf04, hi4, hs04, fun _ h => by cases h⟩
          | Ok ty' =>
            cases Result.ok_injective hr'
            cases Result.ok_injective hr
            obtain ⟨tc', ht', hatInst⟩ := hq4 ty' rfl
            obtain ⟨G5, Δ5, hg5, hf5, hi5, hs5, hq5⟩ := ih.infer_compound_loop iter1 en4 check env e head args ty' prior out h
              G4 Δ4 σ key o tc' hi4 (he.mono hs04) hscE (by rw [hg04.envBT he]; exact hoe)
              (hf04.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf04) ht'
              (fun a ha => by rw [termOrigin_frameBT hf04]; exact hterms a (by rw [hnext]; simp [ha]))
              (fun a ha => by rw [hf04.termLocals]; exact hscArgs a (by rw [hnext]; simp [ha]))
            have hpi := (hatP.growPredBT (hg2.trans ((hg3.trans hg4 hs3).trans hg5 (hs3.trans hs4)) hs2).locals
              (fun _ _ hf h => by obtain ⟨T, hm, hw⟩ := h; exact ⟨T, hm.locals_mono hf, hw.locals_mono hf⟩)).frameBT (((hf2.trans hf3).trans hf4).trans hf5)
            have hchecks := ((hq2 () rfl).growPredBT ((hg3.trans hg4 hs3).trans hg5 (hs3.trans hs4)).locals
              (fun _ _ hf h hc => by obtain ⟨D, ta, hd, ht, hv⟩ := h hc; exact ⟨D, ta, hd.locals_mono hf, ht.locals_mono hf, hv.imp (·.locals_mono hf) (·.locals_mono hf)⟩)).frameBT ((hf3.trans hf4).trans hf5)
            have harg := (hatA.growPredBT (hg4.trans hg5 hs4).locals (fun _ _ hf h => by
              cases uses with
              | false => exact h
              | true => exact h.locals_mono hf)).frameBT (hf4.trans hf5)
            have hinst := (hatInst.growPredBT hg5.locals (fun _ _ hf h => h.locals_mono hf)).frameBT hf5
            refine ⟨G5, Δ5, hg04.trans hg5 hs04, hf04.trans hf5, hi5, hs04.trans hs5, fun t ht => ?_⟩
            obtain ⟨T, hT, hscT, hot, hatT⟩ := hq5 t ht
            refine ⟨T, hT, hscT, hot, fun Δ'' hc ho hp hs => ?_⟩
            obtain ⟨U, hm, hw⟩ := hpi Δ'' hc ho hp hs
            have hchecks := hchecks Δ'' hc ho hp hs
            have harg := harg Δ'' hc ho hp hs
            have hinst := hinst Δ'' hc ho hp hs
            have hrest := hatT Δ'' hc ho hp hs
            rw [hnext]
            cases check with
            | false =>
              cases uses with
              | false => subst A; exact @InferAppsBT.avoids W Δ'' .io σ tc a _ U P .unused .unused tc' T hm hw hP.isPiBT (hno rfl) (fun he => by cases he) hinst hrest
              | true => exact @InferAppsBT.uses W Δ'' .io σ tc a _ U P .unused .unused A tc' T hm hw hP.isPiBT (hyes rfl) (fun he => by cases he) harg hinst hrest
            | true =>
              obtain ⟨D, ta, hd, ht, hv⟩ := hchecks rfl
              cases uses with
              | false => subst A; exact .avoids hm hw hP.isPiBT (hno rfl) (fun _ => ⟨hd, ht, hv⟩) hinst hrest
              | true => exact .uses hm hw hP.isPiBT (hyes rfl) (fun _ => ⟨hd, ht, hv⟩) harg hinst hrest

end Kernel.Proof.Nbe
