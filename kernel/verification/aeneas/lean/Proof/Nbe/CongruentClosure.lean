import Proof.Nbe.ConversionEffects

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The congruence continuation compares applications or instantiated bodies
and preserves the invariant on success and error. -/
theorem congruent_step_closure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.congruent_step_closure_call_once W names (Proof.Core.body fs) := by
  intro useApply p q budget self x out h G Δ P Q a hi hp hq hx hbP hbQ hba hup huq hux
  dsimp only [Proof.Core.congruent_step.closure.Insts.CoreOpsFunctionFnOncePairMut6EngineVResultBoolError.call_once,
    Proof.Core.body] at h
  let action := if useApply then Proof.Core.apply fs else Proof.Core.instantiate fs
  have haction : Val2Contract W names
      (fun Δ P a B => Derives W Δ (if useApply then .apply P a B else .inst P a B)) action := by
    cases useApply
    · exact ih.instantiate
    · exact ih.apply
  have hrun : (do
      let (r, en) ← action self p x
      match r with
      | .Ok b =>
        let (r1, en1) ← action en q x
        match r1 with
        | .Ok c =>
          let (r2, en2, budget2) ← Proof.Core.congruent fs en1 b c budget
          ok (r2, en2, (useApply, p, q, budget2))
        | .Err err => ok (.Err err, en1, (useApply, p, q, budget))
      | .Err err => ok (.Err err, en, (useApply, p, q, budget))) = ok out := by
    cases useApply <;> simp only [action, Bool.false_eq_true, ite_false, ite_true]
    all_goals (convert h using 1; congr 2)
  clear h
  have hleft : (G.pairOrigin p x).Refines ((G.pairOrigin p q).join (G.handles.val x)) :=
    LocalOrigin.Refines.join
      ((LocalOrigin.Refines.join_left _ _).trans (LocalOrigin.Refines.join_left _ _))
      (LocalOrigin.Refines.join_right (LocalOrigin.join_allows hup huq) hux)
  have hright : (G.pairOrigin q x).Refines ((G.pairOrigin p q).join (G.handles.val x)) :=
    LocalOrigin.Refines.join
      ((LocalOrigin.Refines.join_right hup huq).trans (LocalOrigin.Refines.join_left _ _))
      (LocalOrigin.Refines.join_right (LocalOrigin.join_allows hup huq) hux)
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok hrun
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    haction self p x _ hc1 G Δ P a hi hp hx hbP hba hup hux
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok b =>
    obtain ⟨B, hb, hscB, huB, hatB⟩ := hq1 b rfl
    obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
      haction en1 q x _ hc2 G1 Δ1 Q a hi1 (hq.mono hs1) (hx.mono hs1)
        (by rw [hf1.depth]; exact hbQ) (by rw [hf1.depth]; exact hba)
        (hg1.usableVal hf1 hq huq) (hg1.usableVal hf1 hx hux)
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r2 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
    | Ok c =>
      obtain ⟨C, hc, hscC, huC, hatC⟩ := hq2 c rfl
      obtain ⟨qv, hqv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hq)
      obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hx)
      obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hb)
      simp only [Ghost.pairOrigin, hg1.vals q qv hqv, hg1.vals x xv hxv] at huC hatC
      have huB2 : UsableBy ((G.pairOrigin p q).join (G.handles.val x)) (G2.handles.val b) := by
        rw [hg2.vals b bv hbv]
        exact huB.trans hleft
      have huC2 := huC.trans hright
      obtain ⟨⟨r3, en3, budget3⟩, hcompare, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ :=
        ih.congruent en2 b c budget _ hcompare G2 Δ2 B C hi2 (hb.mono hs2) hc
          (by rw [hf02.depth]; exact hscB Δ.depth ⟨hbP, hba⟩)
          (by rw [hf02.depth]; exact hscC Δ.depth ⟨hbQ, hba⟩)
          (huB2 Δ2 (hf02.allows _ (LocalOrigin.join_allows (LocalOrigin.join_allows hup huq) hux)))
          (huC2 Δ2 (hf02.allows _ (LocalOrigin.join_allows (LocalOrigin.join_allows hup huq) hux)))
      refine ⟨G3, Δ3, hg02.trans hg3 hs02, hf02.trans hf3, hi3, hs02.trans hs3, ?_⟩
      intro verdict hr hv
      have hconv := (hq3 verdict hr hv).restrict (LocalOrigin.Refines.join huB2 huC2)
      have hbInst := (((hatB.evidence (by cases useApply <;> trivial)).grow hg2.locals).grow hg3.locals).restrict hleft
      have hcInst := ((hatC.evidence (by cases useApply <;> trivial)).grow hg3.locals).restrict hright
      intro Δ'' hcur ho hps hscope
      exact ⟨B, C, hbInst Δ'' hcur ho, hcInst Δ'' hcur ho, hconv Δ'' hcur ho hps hscope⟩

end Kernel.Proof.Nbe
