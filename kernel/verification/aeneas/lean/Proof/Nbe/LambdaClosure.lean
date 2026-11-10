import Proof.Nbe.ConversionEffects

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The runtime lambda constructor agrees with a value's code. -/
theorem isLam_runtime {names} {view : nbe.View} {p P val}
    (hr : ReadsVal ⟨names, view.s, view.env⟩ p P) (hv : nbe.View.val view p = ok val) :
    IsLam P ↔ (match val with | .Lam .. => true | _ => false) = true := by
  cases hr with
  | neutral hs | lam hs | pi hs | lamType hs | sort hs | nat hs | str hs | unused hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv' := view_val_of_slot view p slot hslot
    rw [hval] at hv'
    cases Result.ok_injective (hv'.symm.trans hv)
    simp [IsLam]

/-- A lambda code exposes its captured domain, environment and body. -/
theorem isLam_iff (P : CVal) : IsLam P ↔ ∃ d σ b, P = .lam d σ b := by
  cases P <;> simp [IsLam]

/-- Lambda continuations apply both functions and compare full body types
 whenever either applied body is not itself a lambda. -/
theorem conv_lambdas_closure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.conv_lambdas_closure_call_once W names (Proof.Core.body fs) := by
  intro p q self x out h G Δ P Q a hi hp hq hx hbP hbQ hba hup huq hux hlP hlQ
  obtain ⟨dP, σP, bP, rfl⟩ := (isLam_iff P).mp hlP
  obtain ⟨dQ, σQ, bQ, rfl⟩ := (isLam_iff Q).mp hlQ
  dsimp only [Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once,
    Proof.Core.body] at h
  let o := (G.pairOrigin p q).join (G.handles.val x)
  have ho : o.Allows Δ := LocalOrigin.join_allows (LocalOrigin.join_allows hup huq) hux
  have hleft : (G.pairOrigin p x).Refines o :=
    LocalOrigin.Refines.join
      ((LocalOrigin.Refines.join_left _ _).trans (LocalOrigin.Refines.join_left _ _))
      (LocalOrigin.Refines.join_right (LocalOrigin.join_allows hup huq) hux)
  have hright : (G.pairOrigin q x).Refines o :=
    LocalOrigin.Refines.join
      ((LocalOrigin.Refines.join_right hup huq).trans (LocalOrigin.Refines.join_left _ _))
      (LocalOrigin.Refines.join_right (LocalOrigin.join_allows hup huq) hux)
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.apply self p x _ hc1 G Δ _ a hi hp hx hbP hba hup hux
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok b =>
    obtain ⟨B, hb, hscB, huB, hatB⟩ := hq1 b rfl
    obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
      ih.apply en1 q x _ hc2 G1 Δ1 _ a hi1 (hq.mono hs1) (hx.mono hs1)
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
      have huB2 : UsableBy o (G2.handles.val b) := by
        rw [hg2.vals b bv hbv]; exact huB.trans hleft
      have huC2 := huC.trans hright
      obtain ⟨view, hv, h⟩ := bind_eq_ok h
      cases Result.ok_injective hv
      obtain ⟨valB, hvB, h⟩ := bind_eq_ok h
      obtain ⟨valC, hvC, h⟩ := bind_eq_ok h
      obtain ⟨bothLam, hBoth, h⟩ := bind_eq_ok h
      cases bothLam with
      | true =>
        have hBLam : IsLam B := (isLam_runtime (hb.mono hs2.toStoreExtends) hvB).mpr (by
          cases valB <;> cases valC <;>
            simp only [Result.ok.injEq] at hBoth <;> cases hBoth
          all_goals rfl)
        have hCLam : IsLam C := (isLam_runtime hc hvC).mpr (by
          cases valB <;> cases valC <;>
            simp only [Result.ok.injEq] at hBoth <;> cases hBoth
          all_goals rfl)
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.conv en2 b c out h G2 Δ2 B C hi2
          (hb.mono hs2.toStoreExtends) hc
          (by rw [hf02.depth]; exact hscB Δ.depth ⟨hbP, hba⟩)
          (by rw [hf02.depth]; exact hscC Δ.depth ⟨hbQ, hba⟩)
          (huB2 Δ2 (hf02.allows ho)) (huC2 Δ2 (hf02.allows ho))
        refine ⟨G3, Δ3, hg02.trans hg3 hs02, hf02.trans hf3, hi3, hs02.trans hs3, ?_⟩
        intro verdict hr ht
        have hconv := (hq3 verdict hr ht).restrict (LocalOrigin.Refines.join huB2 huC2)
        have hAppB := (((hatB.evidence trivial).grow hg2.locals).grow hg3.locals).restrict hleft
        have hAppC := ((hatC.evidence trivial).grow hg3.locals).restrict hright
        intro Δ'' hcur ho hps hscope
        exact ⟨B, C, hAppB Δ'' hcur ho, hAppC Δ'' hcur ho, .bodiesLam hBLam hCLam,
          hconv Δ'' hcur ho hps hscope⟩
      | false =>
        obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.body_type en2 p x _ hc3 G2 Δ2 _ a hi2
          (hp.mono hs02) (hx.mono hs02)
          (by rw [hf02.depth]; exact hbP) (by rw [hf02.depth]; exact hba)
          (hg02.usableVal hf02 hp hup) (hg02.usableVal hf02 hx hux)
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r3 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ hr => by cases hr⟩
        | Ok tb =>
          obtain ⟨TB, htb, hscTB, huTB, hatTB⟩ := hq3 tb rfl
          obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hp)
          simp only [Ghost.pairOrigin, hg02.vals p pv hpv, hg02.vals x xv hxv] at huTB hatTB
          obtain ⟨⟨r4, en4⟩, hc4, h⟩ := bind_eq_ok h
          obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := ih.body_type en3 q x _ hc4 G3 Δ3 _ a hi3
            (hq.mono hs03) (hx.mono hs03)
            (by rw [hf03.depth]; exact hbQ) (by rw [hf03.depth]; exact hba)
            (hg03.usableVal hf03 hq huq) (hg03.usableVal hf03 hx hux)
          have hg04 := hg03.trans hg4 hs03
          have hf04 := hf03.trans hf4
          have hs04 := hs03.trans hs4
          cases r4 with
          | Err err =>
            cases Result.ok_injective h
            exact ⟨G4, Δ4, hg04, hf04, hi4, hs04, fun _ hr => by cases hr⟩
          | Ok tc =>
            obtain ⟨TC, htc, hscTC, huTC, hatTC⟩ := hq4 tc rfl
            simp only [Ghost.pairOrigin, hg03.vals q qv hqv, hg03.vals x xv hxv] at huTC hatTC
            obtain ⟨tbv, htbv⟩ := Option.isSome_iff_exists.mp (Reads.isSome htb)
            have huTB4 : UsableBy o (G4.handles.val tb) := by
              rw [hg4.vals tb tbv htbv]; exact huTB.trans hleft
            have huTC4 := huTC.trans hright
            obtain ⟨⟨r5, en5⟩, hc5, h⟩ := bind_eq_ok h
            obtain ⟨G5, Δ5, hg5, hf5, hi5, hs5, hq5⟩ := ih.conv_types en4 tb tc _ hc5 G4 Δ4 TB TC hi4
              (htb.mono hs4) htc
              (by rw [hf04.depth]; exact hscTB Δ.depth ⟨hbP, hba⟩)
              (by rw [hf04.depth]; exact hscTC Δ.depth ⟨hbQ, hba⟩)
              (huTB4 Δ4 (hf04.allows ho)) (huTC4 Δ4 (hf04.allows ho))
            have hg05 := hg04.trans hg5 hs04
            have hf05 := hf04.trans hf5
            have hs05 := hs04.trans hs5
            cases r5 with
            | Err err =>
              cases Result.ok_injective h
              exact ⟨G5, Δ5, hg05, hf05, hi5, hs05, fun _ hr => by cases hr⟩
            | Ok equal =>
              cases equal with
              | false =>
                cases Result.ok_injective h
                exact ⟨G5, Δ5, hg05, hf05, hi5, hs05, fun _ hr ht => by cases hr; cases ht⟩
              | true =>
                have hs25 := hs3.trans (hs4.trans hs5)
                have hg25 := hg3.trans (hg4.trans hg5 hs4) hs3
                have hf25 := hf3.trans (hf4.trans hf5)
                obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hc)
                have huB5 : UsableBy o (G5.handles.val b) := by
                  rw [hg25.vals b bv (hs2.vals b bv hbv)]; exact huB2
                have huC5 : UsableBy o (G5.handles.val c) := by
                  rw [hg25.vals c cv hcv]; exact huC2
                obtain ⟨G6, Δ6, hg6, hf6, hi6, hs6, hq6⟩ := ih.conv en5 b c out h G5 Δ5 B C hi5
                  ((hb.mono hs2.toStoreExtends).mono hs25) (hc.mono hs25)
                  (by rw [hf05.depth]; exact hscB Δ.depth ⟨hbP, hba⟩)
                  (by rw [hf05.depth]; exact hscC Δ.depth ⟨hbQ, hba⟩)
                  (huB5 Δ5 (hf05.allows ho)) (huC5 Δ5 (hf05.allows ho))
                refine ⟨G6, Δ6, hg05.trans hg6 hs05, hf05.trans hf6, hi6, hs05.trans hs6, ?_⟩
                intro verdict hr hv
                have hconv := (hq6 verdict hr hv).restrict (LocalOrigin.Refines.join huB5 huC5)
                have hAppB := ((((hatB.evidence trivial).grow hg2.locals).grow hg25.locals).grow hg6.locals).restrict hleft
                have hAppC := (((hatC.evidence trivial).grow hg25.locals).grow hg6.locals).restrict hright
                have hTB := (((hatTB.grow hg4.locals).grow hg5.locals).grow hg6.locals).restrict hleft
                have hTC := ((hatTC.grow hg5.locals).grow hg6.locals).restrict hright
                have htypes := (((hq5 true rfl rfl).conversionEvidence).grow hg6.locals).restrict
                  (LocalOrigin.Refines.join huTB4 huTC4)
                intro Δ'' hcur ho hps hscope
                have hTB' := hTB (Δ''.rescope Δ3.params Δ3.scope) hcur
                  (by simpa only [LocalOrigin.allows_rescope] using ho) rfl rfl
                have hTC' := hTC (Δ''.rescope Δ3.params Δ3.scope) hcur
                  (by simpa only [LocalOrigin.allows_rescope] using ho) hf4.extends_.params.symm hf4.scope.symm
                obtain ⟨dir, htForward, htReverse⟩ := ConvD.oriented (htypes Δ'' hcur ho)
                exact ⟨B, C, hAppB Δ'' hcur ho, hAppC Δ'' hcur ho,
                  .bodiesTyped (dir := dir) hTB' hTC' htForward htReverse, hconv Δ'' hcur ho hps hscope⟩

end Kernel.Proof.Nbe
