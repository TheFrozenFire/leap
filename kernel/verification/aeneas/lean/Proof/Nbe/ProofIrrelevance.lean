import Proof.Nbe.ConversionEffects

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The proof-irrelevance branch compares the inferred types and checks that
 the first is a proposition; static hints only refuse the branch. -/
theorem proof_irrelevant_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.proof_irrelevant W names (Proof.Core.body fs) := by
  intro self x y out h G Δ a b hinv ha hb hba hbb hux huy
  obtain ⟨av, hav⟩ := Option.isSome_iff_exists.mp (Reads.isSome ha)
  obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hb)
  dsimp only [Proof.Core.proof_irrelevant, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective hv
  obtain ⟨isX, hx, h⟩ := bind_eq_ok h
  cases isX with
  | true =>
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun _ hr ht => by cases hr; cases ht⟩
  | false =>
    have hna := not_typeOrLit ha hx
    obtain ⟨isY, hy, h⟩ := bind_eq_ok h
    cases isY with
    | true =>
      cases Result.ok_injective h
      exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
        fun _ hr ht => by cases hr; cases ht⟩
    | false =>
      have hnb := not_typeOrLit hb hy
      obtain ⟨⟨hintX, en1⟩, hc1, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, -⟩ := ih.static_proof self x _ hc1 G Δ hinv
      obtain ⟨refuseX, -, h⟩ := bind_eq_ok h
      cases refuseX with
      | true =>
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr ht => by cases hr; cases ht⟩
      | false =>
        obtain ⟨⟨hintY, en2⟩, hc2, h⟩ := bind_eq_ok h
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, -⟩ := ih.static_proof en1 y _ hc2 G1 Δ1 hi1
        have hg02 := hg1.trans hg2 hs1
        have hf02 := hf1.trans hf2
        have hs02 := hs1.trans hs2
        obtain ⟨refuseY, -, h⟩ := bind_eq_ok h
        cases refuseY with
        | true =>
          cases Result.ok_injective h
          exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr ht => by cases hr; cases ht⟩
        | false =>
          obtain ⟨⟨rx, en3⟩, hc3, h⟩ := bind_eq_ok h
          obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := (ih.value_type.exact) en2 x _ hc3 G2 Δ2 a hi2
            (ha.mono hs02) (by simpa only [hf02.depth] using hba)
            (hg02.usableVal hf02 ha hux)
          have hg03 := hg02.trans hg3 hs02
          have hf03 := hf02.trans hf3
          have hs03 := hs02.trans hs3
          cases rx with
          | Err err =>
            cases Result.ok_injective h
            exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ hr => by cases hr⟩
          | Ok tx =>
            obtain ⟨τx, htx, hscx, husex, hatx⟩ := hq3 tx rfl
            rw [hg02.vals x av hav] at husex hatx
            obtain ⟨⟨rp, en4⟩, hc4, h⟩ := bind_eq_ok h
            obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := ih.is_prop_type en3 tx _ hc4 G3 Δ3 τx hi3
              htx (by rw [hf03.depth]; exact hscx Δ.depth hba)
              (husex Δ3 (hf03.allows hux))
            have hg04 := hg03.trans hg4 hs03
            have hf04 := hf03.trans hf4
            have hs04 := hs03.trans hs4
            cases rp with
            | Err err =>
              cases Result.ok_injective h
              exact ⟨G4, Δ4, hg04, hf04, hi4, hs04, fun _ hr => by cases hr⟩
            | Ok isProp =>
              cases isProp with
              | false =>
                cases Result.ok_injective h
                exact ⟨G4, Δ4, hg04, hf04, hi4, hs04,
                  fun _ hr ht => by cases hr; cases ht⟩
              | true =>
                have hatp := (hq4 true rfl).restrict husex
                obtain ⟨⟨ry, en5⟩, hc5, h⟩ := bind_eq_ok h
                obtain ⟨G5, Δ5, hg5, hf5, hi5, hs5, hq5⟩ := (ih.value_type.exact) en4 y _ hc5 G4 Δ4 b hi4
                  (hb.mono hs04) (by simpa only [hf04.depth] using hbb)
                  (hg04.usableVal hf04 hb huy)
                have hg05 := hg04.trans hg5 hs04
                have hf05 := hf04.trans hf5
                have hs05 := hs04.trans hs5
                cases ry with
                | Err err =>
                  cases Result.ok_injective h
                  exact ⟨G5, Δ5, hg05, hf05, hi5, hs05, fun _ hr => by cases hr⟩
                | Ok ty =>
                  obtain ⟨τy, hty, hscy, husey, haty⟩ := hq5 ty rfl
                  rw [hg04.vals y bv hbv] at husey haty
                  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (Reads.isSome htx)
                  have hg35 := hg4.trans hg5 hs4
                  have husex5 : UsableBy (G.handles.val x) (G5.handles.val tx) := by
                    rw [hg35.vals tx tv htv]; exact husex
                  obtain ⟨⟨rc, en6⟩, hc6, h⟩ := bind_eq_ok h
                  obtain ⟨G6, Δ6, hg6, hf6, hi6, hs6, hq6⟩ :=
                    ih.conv_types en5 tx ty _ hc6 G5 Δ5 τx τy hi5 (htx.mono (hs4.trans hs5)) hty
                      (by rw [hf05.depth]; exact hscx Δ.depth hba)
                      (by rw [hf05.depth]; exact hscy Δ.depth hbb)
                      (husex5 Δ5 (hf05.allows hux)) (husey Δ5 (hf05.allows huy))
                  have hg06 := hg05.trans hg6 hs05
                  have hf06 := hf05.trans hf6
                  have hs06 := hs05.trans hs6
                  cases rc with
                  | Err err =>
                    change (do
                      let mapped ← core.result.Result.map
                        (core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption Bool) (.Err err) ()
                      ok (mapped, en6)) = ok out at h
                    simp only [core.result.Result.map, bind_ok] at h
                    cases Result.ok_injective h
                    exact ⟨G6, Δ6, hg06, hf06, hi6, hs06, fun _ hr => by cases hr⟩
                  | Ok equal =>
                    change (do
                      let mapped ← core.result.Result.map
                        (core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption Bool) (.Ok equal) ()
                      ok (mapped, en6)) = ok out at h
                    simp only [core.result.Result.map,
                      core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once,
                      bind_ok] at h
                    cases Result.ok_injective h
                    refine ⟨G6, Δ6, hg06, hf06, hi6, hs06, ?_⟩
                    intro verdict hr ht
                    cases hr
                    have heq : equal = true := Option.some.inj ht
                    subst equal
                    have hol := LocalOrigin.Refines.join_left (G.handles.val x) (G.handles.val y)
                    have hor := LocalOrigin.Refines.join_right hux huy
                    have hoc : (G5.pairOrigin tx ty).Refines (G.pairOrigin x y) :=
                      LocalOrigin.Refines.join (husex5.trans hol) (husey.trans hor)
                    have hxc := ((((hatx.grow hg4.locals).grow hg5.locals).grow hg6.locals).reframe
                      (hf4.trans (hf5.trans hf6))).restrict hol
                    have hpc := (((hatp.grow hg5.locals).grow hg6.locals).reframe
                      (hf5.trans hf6)).restrict hol
                    have hyc := ((haty.grow hg6.locals).reframe hf6).restrict hor
                    have hcc := (hq6 true rfl rfl).restrict hoc
                    intro Δ'' hc ho hp hs
                    obtain ⟨dir, hf, hr⟩ := ConvD.oriented (hcc Δ'' hc ho hp hs)
                    exact .convProof (dir := dir) hna hnb (hxc Δ'' hc ho hp hs) (hpc Δ'' hc ho hp hs)
                      (hyc Δ'' hc ho hp hs) hf hr

end Kernel.Proof.Nbe
