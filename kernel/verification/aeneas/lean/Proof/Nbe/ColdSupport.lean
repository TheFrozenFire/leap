import Proof.Nbe.ConvLoop
import Proof.Nbe.CongruentStep

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- A continuation's engine postcondition composes with preceding store growth. -/
theorem EnginePost.prepend {W names G Δ self en G1 Δ1} {α : Type}
    {out : core.result.Result α nbe.Failure × nbe.Engine}
    {Q : Ctx → Ghost → Rd → α → Prop}
    (hg : GhostExtends G G1 (Rd.ofEngine names self)) (hf : FrameGrows Δ Δ1)
    (hs : EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en))
    (hp : EnginePost W names G1 Δ1 en out Q) : EnginePost W names G Δ self out Q := by
  obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hp
  exact ⟨G2, Δ2, hg.trans hg2 hs, hf.trans hf2, hi2, hs.trans hs2, hq2⟩

/-- A continuation contract for the same values retains its original key and origin. -/
theorem convStep_prepend {W names G Δ self en G1 Δ1 x y a b out}
    (hx : ReadsVal (Rd.ofEngine names self) x a) (hy : ReadsVal (Rd.ofEngine names self) y b)
    (hg : GhostExtends G G1 (Rd.ofEngine names self)) (hf : FrameGrows Δ Δ1)
    (hs : EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en))
    (hp : EnginePost W names G1 Δ1 en out
      (ConvStepOut W (fun d => a.Below d ∧ b.Below d) (G1.pairOrigin x y) a b)) :
    EnginePost W names G Δ self out
      (ConvStepOut W (fun d => a.Below d ∧ b.Below d) (G.pairOrigin x y) a b) := by
  rw [hg.pairOrigin hx hy] at hp
  exact hp.prepend hg hf hs

/-- A Boolean verdict maps directly to a final conversion transition. -/
theorem convDone_map {W names G Δ self out a b o key}
    (hp : EnginePost W names G Δ self out (fun Δ' G' _ r =>
      r = true → AtOrigin G' o Δ' fun Δ'' => ConvD W Δ'' a b ∨ ConvD W Δ'' b a)) :
    EnginePost W names G Δ self
      ((match out.1 with | .Ok b => .Ok (.Done b) | .Err e => .Err e), out.2)
      (ConvStepOut W key o a b) := by
  obtain ⟨G1, Δ1, hg, hf, hi, hs, hq⟩ := hp
  refine ⟨G1, Δ1, hg, hf, hi, hs, ?_⟩
  intro step heq
  cases hres : out.1 with
  | Err e => simp [hres] at heq
  | Ok b =>
    simp only [hres, core.result.Result.Ok.injEq] at heq
    cases heq
    exact hq b hres

/-- Swapping two currently usable inputs refines their comparison origin. -/
theorem Ghost.reversePair_refines {G : Ghost} {Δ : Ctx} {x y : nbe.V}
    (hx : G.UsableVal Δ x) (hy : G.UsableVal Δ y) :
    (G.pairOrigin y x).Refines (G.pairOrigin x y) :=
  LocalOrigin.Refines.join (LocalOrigin.Refines.join_right hx hy)
    (LocalOrigin.Refines.join_left _ _)

/-- The final cold-conversion phase tries structure eta in each direction and unit types. -/
noncomputable def coldFallback (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine) := do
  let (r1, self2) ← Proof.Core.conv_structure_eta fs self x y
  match r1 with
  | .Ok val1 =>
    if val1 then ok (.Ok (.Done true), self2)
    else
      let (r2, self3) ← Proof.Core.conv_structure_eta fs self2 y x
      match r2 with
      | .Ok val2 =>
        if val2 then ok (.Ok (.Done true), self3)
        else
          let (r3, self4) ← Proof.Core.conv_unit fs self3 x y
          let r4 ← core.result.Result.map nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep r3 ()
          ok (r4, self4)
      | .Err e => ok (.Err e, self3)
  | .Err e => ok (.Err e, self2)

/-- Cold fallback derives conversion from either eta orientation or the unit test. -/
theorem coldFallback_spec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    ConvStepContract W names (coldFallback fs) := by
  intro self x y out h G Δ a b hi hx hy hba hbb hux huy
  unfold coldFallback at h
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
    ih.conv_structure_eta self x y _ hc1 G Δ a b hi hx hy hba hbb hux huy
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
  | Ok same =>
    cases same with
    | true =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by
        cases hr
        exact fun ht Δ' hc ho hp hs => .inl (.convStructEta (hq1 true rfl rfl Δ' hc ho hp hs))⟩
    | false =>
      obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
        ih.conv_structure_eta en1 y x _ hc2 G1 Δ1 b a hi1 (hy.mono hs1) (hx.mono hs1)
          (by rw [hf1.depth]; exact hbb) (by rw [hf1.depth]; exact hba)
          (hg1.usableVal hf1 hy huy) (hg1.usableVal hf1 hx hux)
      have hg02 := hg1.trans hg2 hs1
      have hf02 := hf1.trans hf2
      have hs02 := hs1.trans hs2
      cases r2 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
      | Ok same =>
        cases same with
        | true =>
          cases Result.ok_injective h
          have he := hq2 true rfl rfl
          rw [hg1.pairOrigin hy hx] at he
          have he' := he.restrict (G.reversePair_refines hux huy)
          exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by
            cases hr
            exact fun ht Δ' hc ho hp hs => .inl (.convStructEtaR (he' Δ' hc ho hp hs))⟩
        | false =>
          obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
          obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ :=
            ih.conv_unit en2 x y _ hc3 G2 Δ2 a b hi2 (hx.mono hs02) (hy.mono hs02)
              (by rw [hf02.depth]; exact hba) (by rw [hf02.depth]; exact hbb)
              (hg02.usableVal hf02 hx hux) (hg02.usableVal hf02 hy huy)
          cases r3
          all_goals
            repeat' (first | dsimp! at h | simp only [core.result.Result.map, bind_ok,
              nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep.call_once,
              nbe.Step.Done.constructor] at h)
            cases Result.ok_injective h
          · exact ⟨G3, Δ3, hg02.trans hg3 hs02, hf02.trans hf3, hi3, hs02.trans hs3, fun _ hr => by
              cases hr
              intro ht
              have he := hq3 _ rfl ht
              rw [hg02.pairOrigin hx hy] at he
              exact he⟩
          · exact ⟨G3, Δ3, hg02.trans hg3 hs02, hf02.trans hf3, hi3, hs02.trans hs3, fun _ hr => by cases hr⟩

end Kernel.Proof.Nbe
