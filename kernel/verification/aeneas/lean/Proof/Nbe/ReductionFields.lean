import Proof.Nbe.ReductionMajor
import Proof.Nbe.NeedsBR
import Proof.Nbe.UnderBool

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The fields closure derives instantiation and the proof-only remainder. -/
theorem fields_are_proofs_closure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.fields_are_proofs_closure_call_once W names (Proof.Core.body fs) := by
  intro P self x out h G Δ a b hinv ha hb hba hbb hua hub
  dsimp only [Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once, Proof.Core.body] at h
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
  intro iter self induct ls sp params ctors i v i1 params1 i2 b reflexive nested v1 b1 b2 identity ty type_args s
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
                b reflexive nested v1 b1 b2 identity next type_args s s1 s2 e e1 s3 s4 e2 out h G2 Δ2 B rest key o
                hinv2 hB hscB' (huB.trans hj) (by rw [hfg2.depth, hfg1.depth]; exact hk)
                (hfg2.usable (hfg1.usable hu)) ((ArgsIn.grow hars hx1 hg1).grow hx2.toStoreExtends hg2)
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

/-- A stored value keeps its origin when the ghost and store grow. -/
theorem GhostExtends.val_read {G G' R v a} (h : GhostExtends G G' R) (hr : ReadsVal R v a) :
    G'.handles.val v = G.handles.val v := by
  cases hr <;> exact h.vals _ _ (by assumption)

/-- The fields test checks each domain is a proposition before traversing its binder. -/
theorem fields_are_proofs_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.fields_are_proofs W names (Proof.Core.body fs) := by
  intro self ty out h G Δ T hinv hT hb hu
  dsimp only [Proof.Core.fields_are_proofs, Proof.Core.body] at h
  obtain ⟨⟨r, en1⟩, hw, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
    ih.whnf self ty _ hw G Δ T hinv hT hb hu
  cases r with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
  | Ok P =>
    obtain ⟨a, ha, hsca, hua, hata⟩ := hq1 P rfl
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    obtain ⟨view, hv, h⟩ := bind_eq_ok h
    cases Result.ok_injective hv
    obtain ⟨pi, hpi, h⟩ := bind_eq_ok h
    split at h
    · rename_i htrue
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨⟨rd, en2⟩, hd, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
        ih.lam_domain en1 P _ hd G1 Δ1 a hinv1 ha
          (by rw [hfg1.depth]; exact hsca _ hb) (hua _ (hfg1.usable hu))
      cases rd with
      | Err err =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2,
          fun _ hv => by cases hv⟩
      | Ok dom =>
        obtain ⟨D, hD, hscD, huD, hatD⟩ := hq2 dom rfl
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨⟨rp, en3⟩, hp, h⟩ := bind_eq_ok h
        obtain ⟨G3, Δ3, hg3, hfg3, hinv3, hx3, hq3⟩ :=
          ih.is_prop_type en2 dom _ hp G2 Δ2 D hinv2 hD
            (by rw [hfg2.depth, hfg1.depth]; exact hscD _ (hsca _ hb))
            (huD _ (hfg2.usable (hua _ (hfg1.usable hu))))
        cases rp with
        | Err err =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hx2) hx1, hfg1.trans (hfg2.trans hfg3),
            hinv3, hx1.trans (hx2.trans hx3), fun _ hv => by cases hv⟩
        | Ok prop =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          split at h
          · rename_i hprop
            have hua3 : UsableBy (G.handles.val ty) (G3.handles.val P) := by
              rw [(hg2.trans hg3 hx2).val_read ha]; exact hua
            have huD3 : UsableBy (G.handles.val ty) (G3.handles.val dom) := by
              rw [hg3.val_read hD]; exact huD.trans hua
            have hu3 := (hfg1.trans (hfg2.trans hfg3)).usable hu
            obtain ⟨G4, Δ4, hg4, hfg4, hinv4, hx4, hq4⟩ :=
              under_bool_spec W names { call_once := Proof.Core.fields_are_proofs.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs }
                (fun d a b => ∃ B, InstD W d a b B ∧ Derives W d (.fieldsProofs B))
                ih.fields_are_proofs_closure_call_once en3 dom P out h G3 Δ3 a D hinv3
                ((ha.mono hx2.toStoreExtends).mono hx3) (hD.mono hx3)
                (by rw [hfg3.depth, hfg2.depth, hfg1.depth]; exact hsca _ hb)
                (by rw [hfg3.depth, hfg2.depth, hfg1.depth]; exact hscD _ (hsca _ hb))
                (hua3 _ hu3) (huD3 _ hu3)
            have hga := hg2.trans (hg3.trans hg4 hx3) hx2
            have hfa := hfg2.trans (hfg3.trans hfg4)
            have hata' := (hata.grow hga.locals).frameGrows hfa
            have hatD' := ((hatD.restrict hua).grow (hg3.trans hg4 hx3).locals).frameGrows
              (hfg3.trans hfg4)
            have hatp' := (((hq3 prop rfl).restrict (huD.trans hua)).grow hg4.locals).frameGrows hfg4
            have href := LocalOrigin.Refines.join hua3 huD3
            refine ⟨G4, Δ4, hg1.trans hga hx1, hfg1.trans hfa, hinv4,
              hx1.trans (hx2.trans (hx3.trans hx4)), fun verdict hv ht d hc ho hps hss => ?_⟩
            obtain ⟨k, hak, hDk, B, hi, hf⟩ := hq4 verdict hv ht d hc (href d ho) hps hss
            exact .fieldsNext (hata' d hc ho hps hss) ((is_pi_spec ha hpi).mp htrue)
              (hatD' d hc ho hps hss) (by simpa [hprop] using hatp' d hc ho hps hss) hak hDk hi hf
          · rename_i hfalse
            repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
            cases Result.ok_injective h
            exact ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hx2) hx1, hfg1.trans (hfg2.trans hfg3),
              hinv3, hx1.trans (hx2.trans hx3), fun verdict hv ht => by
                cases hv; exact False.elim (hfalse ht)⟩
    · rename_i hfalse
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      cases Result.ok_injective h
      refine ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun verdict hv ht d hc ho hps hss => ?_⟩
      exact .fieldsEnd (hata d hc ho hps hss) (fun hp => hfalse ((is_pi_spec ha hpi).mpr hp))

end Kernel.Proof.Nbe
