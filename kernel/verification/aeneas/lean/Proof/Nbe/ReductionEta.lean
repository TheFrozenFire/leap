import Proof.Nbe.ReductionMajor

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The range iterator either exhausts its interval or advances by exactly one. -/
theorem usize_range_next {iter iter' : core.ops.range.Range Std.Usize} {o : Option Std.Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter')) :
    match o with
    | none => iter.end.val ≤ iter.start.val
    | some f => f = iter.start ∧ iter.start.val < iter.end.val ∧
        iter'.start.val = iter.start.val + 1 ∧ iter'.end = iter.end := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize, core.clone.CloneUsize,
    core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone, bind_ok] at h
  by_cases hlt : iter.start.val < iter.end.val
  · simp only [hlt, decide_true, ite_true] at h
    simp only [core.iter.range.UScalarStep.forward_checked] at h
    have hmax : iter.start.val + (1#usize : Std.Usize).val ≤ UScalar.max .Usize := by
      have hb : iter.end.val ≤ UScalar.max .Usize := by scalar_tac
      change iter.start.val + 1 ≤ UScalar.max .Usize
      omega
    simp only [hmax, _root_.dite_true, bind_ok] at h
    cases Result.ok_injective h
    exact ⟨rfl, hlt, rfl, rfl⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at h
    cases Result.ok_injective h
    exact Nat.le_of_not_lt hlt

/-- The structure-eta loop derives each field projection and constructor application. -/
theorem structure_eta_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.structure_eta_loop W names (Proof.Core.body fs) := by
  intro iter self induct major ty ty1 i ls sp params ctors i1 v i2 params1 i3 b reflexive nested v1 b1 b2 identity
    ctor fields type_args c r e s s1 e1 s2 s3 e2 s4 s5 e3 s6 s7 e4 s8 s9 e5 out h
    G Δ m acc key o hinv hm ha hbm hba hum hua hk hu hle hbound hnm
  dsimp only [Proof.Core.structure_eta_loop, Proof.Core.body] at h
  obtain ⟨⟨arg, iter'⟩, hi, h⟩ := bind_eq_ok h
  have hit := usize_range_next hi
  cases arg with
  | none =>
    have heq : iter.start.val = iter.end.val := by omega
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun _ hv => by cases hv; exact ⟨acc, ha, hba, hua,
        fun _ _ _ _ _ => heq ▸ Derives.etaFieldsDone⟩⟩
  | some f =>
    obtain ⟨rfl, hlt, hstart, hend⟩ := hit
    dsimp! at h
    obtain ⟨field, hf, h⟩ := bind_eq_ok h
    have hfield : field.val = iter.start.val := by
      simp only [lift] at hf
      cases Result.ok_injective hf
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      have hh := iter.start.hBounds
      have hmax : iter.start.val < 2 ^ 32 := by
        have hMax : U32.max = 2 ^ 32 - 1 := by scalar_tac
        rw [hMax] at hbound
        omega
      simpa [Nat.mod_eq_of_lt hmax]
    obtain ⟨⟨rp, en1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
      ih.project self major induct field _ hp G Δ m hinv hm (hbm _ hk) (hum _ hu) hnm
    cases rp with
    | Err err =>
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
    | Ok p =>
      obtain ⟨P, hP, hscP, huP, hatP⟩ := hq1 p rfl
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨⟨ra, en2⟩, happ, h⟩ := bind_eq_ok h
      obtain ⟨x, hs⟩ : ∃ x, (Rd.ofEngine names self).slotVal r = some x := by
        cases ha <;> exact ⟨_, by assumption⟩
      have hua' : UsableBy o (G1.handles.val r) := by rw [hg1.vals r x hs]; exact hua
      obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
        ih.apply en1 r p _ happ G1 Δ1 acc P hinv1 (ha.mono hx1) hP
          (by rw [hfg1.depth]; exact hba _ hk)
          (by rw [hfg1.depth]; exact hscP _ (hbm _ hk))
          (hua' _ (hfg1.usable hu)) (huP _ (hfg1.usable (hum _ hu)))
      cases ra with
      | Err err =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2,
          fun _ hv => by cases hv⟩
      | Ok next =>
        obtain ⟨A, hA, hscA, huA, hatA⟩ := hq2 next rfl
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        have hj : (G1.pairOrigin r p).Refines o :=
          LocalOrigin.Refines.join hua' (huP.trans hum)
        have hbm' : ScopedBy key A := fun k hk => hscA _ ⟨hba _ hk, hscP _ (hbm _ hk)⟩
        have hum' : UsableBy o (G2.handles.val major) := by
          obtain ⟨x, hs⟩ : ∃ x, (Rd.ofEngine names self).slotVal major = some x := by
            cases hm <;> exact ⟨_, by assumption⟩
          rw [(hg1.trans hg2 hx1).vals major x hs]
          exact hum
        obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
          ih.structure_eta_loop iter' en2 induct major ty ty1 i ls sp params ctors i1 v i2
            params1 i3 b reflexive nested v1 b1 b2 identity ctor fields type_args c next e s s1 e1 s2 s3 e2 s4 s5 e3
            s6 s7 e4 s8 s9 e5 out h G2 Δ2 m A key o hinv2 ((hm.mono hx1.toStoreExtends).mono hx2) hA
            hbm hbm' hum' (huA.trans hj) (by rw [hfg2.depth, hfg1.depth]; exact hk)
            (hfg2.usable (hfg1.usable hu)) (by rw [hstart, hend]; omega) (by rw [hend]; exact hbound) (hnm.imp fun _ h => (hx1.trans hx2).cname h)
        have hatP' := ((hatP.restrict hum).grow (hg2.trans hg3 hx2).locals).frameGrows
          (hfg2.trans hfg3)
        have hatA' := ((hatA.restrict hj).grow hg3.locals).frameGrows hfg3
        refine ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hx2) hx1, hfg1.trans (hfg2.trans hfg3),
          hinv3, hx1.trans (hx2.trans hx3), fun result hv => ?_⟩
        obtain ⟨R, hR, hscR, huR, hatR⟩ := hq3 result hv
        refine ⟨R, hR, hscR, huR, fun d hd ho hps hss => ?_⟩
        apply Derives.etaFieldsNext hlt
        · simpa only [hfield] using hatP' d hd ho hps hss
        · exact hatA' d hd ho hps hss
        · simpa only [hstart, hend] using hatR d hd ho hps hss

end Kernel.Proof.Nbe
