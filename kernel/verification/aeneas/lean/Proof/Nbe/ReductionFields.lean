import Proof.Nbe.ReductionMajor

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The fields closure derives instantiation and the proof-only remainder. -/
theorem fields_are_proofs_closure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.fields_are_proofs_closure_call_once W names (Proof.Core.body fs) := by
  intro P self x out h G Δ a b hinv ha hb hba hbb hua hub
  dsimp only [Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolError.call_once, Proof.Core.body] at h
  obtain ⟨⟨r, en⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
    ih.instantiate self P x _ hi G Δ a b hinv ha hb hba hbb hua hub
  cases r with
  | Err e =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
  | Ok val =>
    obtain ⟨B, hB, hscB, huB, hatB⟩ := hq1 val rfl
    dsimp! at h
    obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
      ih.fields_are_proofs en val out h G1 Δ1 B hinv1 hB
        (by rw [hfg1.depth]; exact hscB _ ⟨hba, hbb⟩)
        (huB _ (hfg1.usable (LocalOrigin.join_allows hua hub)))
    have hatB' := (hatB.grow hg2.locals).frameGrows hfg2
    refine ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2,
      fun v hv ht d hd ho hps hss => ?_⟩
    exact ⟨B, hatB' d hd ho hps hss, hq2 v hv ht d hd (huB _ ho) hps hss⟩

/-- The proof-only structure loop derives every parameter instantiation before testing fields. -/
theorem proof_only_structure_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.proof_only_structure_loop W names (Proof.Core.body fs) := by
  intro iter self induct ls sp params ctors i v i1 params1 i2 b v1 b1 b2 ty type_args s
    s1 s2 e e1 s3 s4 e2 out h G Δ T args key o hinv hr hb hus hk hu hargs
  dsimp only [Proof.Core.proof_only_structure_loop, Proof.Core.body] at h
  obtain ⟨⟨arg, iter'⟩, hi, h⟩ := bind_eq_ok h
  have hit := slice_next_remaining hi
  cases arg with
  | none =>
    rw [hit] at hargs
    cases hargs
    dsimp! at h
    obtain ⟨⟨r, en⟩, hf, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
      ih.fields_are_proofs self ty _ hf G Δ T hinv hr (hb _ hk) (hus _ hu)
    refine ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun v hv ht d hd ho hps hss => ?_⟩
    exact ⟨T, .instNil, hq1 v hv ht d hd (hus _ ho) hps hss⟩
  | some arg =>
    rw [hit] at hargs
    cases hargs with
    | @cons _ ca _ rest har hars =>
      obtain ⟨har, hbar, huar⟩ := har
      dsimp! at h
      obtain ⟨⟨r, en⟩, hw, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
        ih.whnf self ty _ hw G Δ T hinv hr (hb _ hk) (hus _ hu)
      cases r with
      | Err err =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
      | Ok val =>
        obtain ⟨P, hp, hsc, hup, hatp⟩ := hq1 val rfl
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨view, hv, h⟩ := bind_eq_ok h
        cases Result.ok_injective hv
        obtain ⟨pi, hpi, h⟩ := bind_eq_ok h
        split at h
        · rename_i htrue
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨⟨r2, en2⟩, hinst, h⟩ := bind_eq_ok h
          obtain ⟨x, hs⟩ : ∃ x, (Rd.ofEngine names self).slotVal arg = some x := by
            cases har <;> exact ⟨_, by assumption⟩
          have huar' : UsableBy o (G1.handles.val arg) := by rw [hg1.vals arg x hs]; exact huar
          obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
            ih.instantiate en val arg _ hinst G1 Δ1 P ca hinv1 hp (har.mono hx1)
              (by rw [hfg1.depth]; exact hsc _ (hb _ hk))
              (by rw [hfg1.depth]; exact hbar _ hk)
              (hup _ (hfg1.usable (hus _ hu))) (huar' _ (hfg1.usable hu))
          cases r2 with
          | Err err =>
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            cases Result.ok_injective h
            exact ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2,
              fun _ hv => by cases hv⟩
          | Ok next =>
            obtain ⟨B, hB, hscB, huB, hatB⟩ := hq2 next rfl
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            have hj : (G1.pairOrigin val arg).Refines o :=
              LocalOrigin.Refines.join (hup.trans hus) huar'
            have hscB' : ScopedBy key B := fun k hk => hscB _ ⟨hsc _ (hb _ hk), hbar _ hk⟩
            obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
              ih.proof_only_structure_loop iter' en2 induct ls sp params ctors i v i1 params1 i2
                b v1 b1 b2 next type_args s s1 s2 e e1 s3 s4 e2 out h G2 Δ2 B rest key o
                hinv2 hB hscB' (huB.trans hj) (by rw [hfg2.depth, hfg1.depth]; exact hk)
                (hfg2.usable (hfg1.usable hu)) ((ArgsIn.grow hars hx1 hg1).grow hx2 hg2)
            have hatp' := ((hatp.restrict hus).grow (hg2.trans hg3 hx2).locals).frameGrows
              (hfg2.trans hfg3)
            have hatB' := ((hatB.restrict hj).grow hg3.locals).frameGrows hfg3
            refine ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hx2) hx1, hfg1.trans (hfg2.trans hfg3),
              hinv3, hx1.trans (hx2.trans hx3), fun verdict hv ht d hd ho hps hss => ?_⟩
            obtain ⟨R, hm, hf⟩ := hq3 verdict hv ht d hd ho hps hss
            exact ⟨R, .instCons (hatp' d hd ho hps hss) ((is_pi_spec hp hpi).mp htrue)
              (hatB' d hd ho hps hss) hm, hf⟩
        · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun v hv ht => by cases hv; cases ht⟩

end Kernel.Proof.Nbe
