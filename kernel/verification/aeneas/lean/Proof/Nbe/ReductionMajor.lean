import Proof.Nbe.Reduction

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Argument readings and their origins persist under engine growth. -/
theorem ArgsIn.grow {R R' G G' key o vs codes}
    (h : ArgsIn R G key o vs codes) (hx : StoreExtends R R') (hg : GhostExtends G G' R) :
    ArgsIn R' G' key o vs codes := by
  apply List.Forall₂.imp ?_ h
  intro v a ⟨hr, hb, hu⟩
  obtain ⟨x, hs⟩ : ∃ x, R.slotVal v = some x := by cases hr <;> exact ⟨_, by assumption⟩
  exact ⟨hr.mono hx, hb, by rw [hg.vals v x hs]; exact hu⟩

/-- The generated binder test recognizes precisely the two binder-type codes. -/
theorem is_pi_spec {view : nbe.View} {names v a b}
    (hr : ReadsVal ⟨names, view.s, view.env⟩ v a) (h : nbe.View.is_pi view v = ok b) :
    b = true ↔ IsPi a := by
  unfold nbe.View.is_pi at h
  cases hr <;> rename_i hv
  all_goals
    obtain ⟨slot, hs, he⟩ := Option.map_eq_some_iff.mp (by assumption)
    have hv := view_val_of_slot view v slot hs
    rw [he] at hv
    simp only [hv, bind_ok] at h
    cases Result.ok_injective h
    simp [IsPi]

/-- One iterator step exposes the head of its remaining list. -/
theorem slice_next_remaining {iter iter' : core.slice.iter.Iter nbe.V} {o : Option nbe.V}
    (h : core.slice.iter.IteratorSliceIter.next iter = ok (o, iter')) :
    match o with
    | none => iter.slice.val.drop iter.i = []
    | some v => iter.slice.val.drop iter.i = v :: iter'.slice.val.drop iter'.i := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · rename_i hi
    cases Result.ok_injective h
    exact List.drop_eq_getElem_cons hi
  · rename_i hi
    cases Result.ok_injective h
    exact List.drop_eq_nil_iff.mpr (by simpa [Slice.len] using Nat.le_of_not_lt hi)

/-- The major-premise loop derives telescope instantiation and its final binder domain. -/
theorem major_premise_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.major_premise_loop W names (Proof.Core.body fs) := by
  intro iter self n levels ty out h G Δ T args key o hinv hr hb hus hk hu hargs
  dsimp only [Proof.Core.major_premise_loop, Proof.Core.body] at h
  obtain ⟨⟨arg, iter'⟩, hi, h⟩ := bind_eq_ok h
  have hit := slice_next_remaining hi
  cases arg with
  | none =>
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    obtain ⟨⟨r, en⟩, hw, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
      ih.whnf self ty _ hw G Δ T hinv hr (hb _ hk) (hus _ hu)
    have herror (e : nbe.Failure) (he : out = .inl (.Err e, en)) :
        EnginePost W names G Δ self (match out with | .inl p | .inr p => p)
          (fun d g => ValOut key o (fun d' D => MajorTailD W d' T args D) d g) := by
      subst out
      exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ ho => by cases ho⟩
    rw [hit] at hargs
    cases hargs
    cases r with
    | Err e =>
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      exact herror e (Result.ok_injective h).symm
    | Ok val =>
      obtain ⟨P, hp, hsc, hup, hatp⟩ := hq1 val rfl
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨view, hv, h⟩ := bind_eq_ok h
      cases Result.ok_injective hv
      obtain ⟨b, hpi, h⟩ := bind_eq_ok h
      split at h
      · rename_i htrue
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨⟨r2, en2⟩, hd, h⟩ := bind_eq_ok h
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
          ih.lam_domain en val _ hd G1 Δ1 P hinv1 hp
            (by rw [hfg1.depth]; exact hsc _ (hb _ hk))
            (hup _ (hfg1.usable (hus _ hu)))
        refine ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2, fun v hv => ?_⟩
        obtain ⟨D, hd, hscd, hud, hatd⟩ := hq2 v hv
        have hatp' := ((hatp.restrict hus).grow hg2.locals).frameGrows hfg2
        refine ⟨D, hd, fun k hk => hscd _ (hsc _ (hb _ hk)), hud.trans (hup.trans hus), ?_⟩
        intro d hc ho hps hss
        exact ⟨T, P, .instNil, hatp' d hc ho hps hss,
          (is_pi_spec hp hpi).mp htrue, hatd d hc ((hup.trans hus) _ ho) hps hss⟩
      · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨e, -, h⟩ := bind_eq_ok h
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        exact herror e (Result.ok_injective h).symm
  | some arg =>
    repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
    obtain ⟨⟨r, en⟩, hw, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
      ih.whnf self ty _ hw G Δ T hinv hr (hb _ hk) (hus _ hu)
    have herror (e : nbe.Failure) (he : out = .inl (.Err e, en)) :
        EnginePost W names G Δ self (match out with | .inl p | .inr p => p)
          (fun d g => ValOut key o (fun d' D => MajorTailD W d' T args D) d g) := by
      subst out
      exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ ho => by cases ho⟩
    rw [hit] at hargs
    cases hargs with
    | @cons _ ca _ rest har hars =>
      obtain ⟨har, hbar, huar⟩ := har
      cases r with
      | Err e =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        exact herror e (Result.ok_injective h).symm
      | Ok val =>
        obtain ⟨P, hp, hsc, hup, hatp⟩ := hq1 val rfl
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨view, hv, h⟩ := bind_eq_ok h
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective hv
        obtain ⟨b, hpi, h⟩ := bind_eq_ok h
        split at h
        · rename_i htrue
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨⟨r2, en2⟩, hinst, h⟩ := bind_eq_ok h
          have har' := har.mono hx1.toStoreExtends
          obtain ⟨x, hs⟩ : ∃ x, (Rd.ofEngine names self).slotVal arg = some x := by
            cases har <;> exact ⟨_, by assumption⟩
          have huar' : UsableBy o (G1.handles.val arg) := by rw [hg1.vals arg x hs]; exact huar
          obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
            ih.instantiate en val arg _ hinst G1 Δ1 P ca hinv1 hp har'
              (by rw [hfg1.depth]; exact hsc _ (hb _ hk))
              (by rw [hfg1.depth]; exact hbar _ hk)
              (hup _ (hfg1.usable (hus _ hu))) (huar' _ (hfg1.usable hu))
          cases r2 with
          | Err e =>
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
              ih.major_premise_loop iter' en2 n levels next out h G2 Δ2 B rest key o
                hinv2 hB hscB' (huB.trans hj) (by rw [hfg2.depth, hfg1.depth]; exact hk)
                (hfg2.usable (hfg1.usable hu)) ((ArgsIn.grow hars hx1 hg1).grow hx2 hg2)
            refine ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hx2) hx1, hfg1.trans (hfg2.trans hfg3),
              hinv3, hx1.trans (hx2.trans hx3), fun v hv => ?_⟩
            obtain ⟨D, hD, hscD, huD, hatD⟩ := hq3 v hv
            have hatp' := ((hatp.restrict hus).grow (hg2.trans hg3 hx2).locals).frameGrows
              (hfg2.trans hfg3)
            have hatB' := ((hatB.restrict hj).grow hg3.locals).frameGrows hfg3
            refine ⟨D, hD, hscD, huD, ?_⟩
            intro d hc ho hps hss
            obtain ⟨R, Q, hmany, hwQ, hQpi, hdom⟩ := hatD d hc ho hps hss
            exact ⟨R, Q, .instCons (hatp' d hc ho hps hss) ((is_pi_spec hp hpi).mp htrue)
              (hatB' d hc ho hps hss) hmany, hwQ, hQpi, hdom⟩
        · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          obtain ⟨e, -, h⟩ := bind_eq_ok h
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          exact herror e (Result.ok_injective h).symm

/-- A constant's telescope yields the type expected for its major premise. -/
theorem major_premise_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.major_premise W names (Proof.Core.body fs) := by
  intro self n levels pre out h G Δ us args key o hinv hl hk hu hargs
  dsimp only [Proof.Core.major_premise, Proof.Core.body] at h
  obtain ⟨⟨r, en⟩, ht, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
    ih.const_type self n levels _ ht G Δ us hinv hl
  cases r with
  | Err e =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
  | Ok val =>
    obtain ⟨T, hT, hbT, huT, hatT⟩ := hq1 val rfl
    dsimp! at h
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      core.slice.Slice.iter, bind_ok] at h
    obtain ⟨tail, htail, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
      ih.major_premise_loop ⟨pre, 0⟩ en n levels val tail htail G1 Δ1 T args key o
        hinv1 hT (fun k _ => hbT k trivial)
        (huT.trans (LocalOrigin.Refines.independent o))
        (by rw [hfg1.depth]; exact hk) (hfg1.usable hu) (hargs.grow hx1 hg1)
    cases tail <;> dsimp! at h <;> cases Result.ok_injective h
    all_goals
      refine ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2, fun v hv => ?_⟩
      obtain ⟨D, hD, hbD, huD, hatD⟩ := hq2 v hv
      have hatT' := ((hatT.restrict (LocalOrigin.Refines.independent o)).grow hg2.locals).frameGrows hfg2
      refine ⟨D, hD, hbD, huD, ?_⟩
      intro d hc ho hps hss
      obtain ⟨R, P, hm, hw, hp, hd⟩ := hatD d hc ho hps hss
      exact .majorPremise (hatT' d hc ho hps hss) hm hw hp hd

end Kernel.Proof.Nbe
