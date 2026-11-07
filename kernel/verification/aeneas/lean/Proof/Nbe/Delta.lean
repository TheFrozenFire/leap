import Proof.Nbe.DeltaDefinitions

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- The delta tail tries cheap probes, proof irrelevance, eliminators and definitions before cold conversion. -/
noncomputable def deltaTail (fs : Proof.Core.Functions) (same : Bool) (rank : U8) :
    nbe.Engine → nbe.V → nbe.V → Result (core.result.Result nbe.Step error_ast.Error × nbe.Engine) :=
  afterAction
    (if same then if rank > 0#u8 then
      andAction (boolAction (congruentBool fs nbe.PROBE_BUDGET)) (spineAction fs same true)
    else passAction else passAction)
    (afterAction (proofAction fs)
      (afterAction (testAction (valueTest nbe.View.is_eliminator true) (reduceAction fs true))
        (afterAction (testAction (valueTest nbe.View.is_eliminator false) (reduceAction fs false))
          (afterAction (definitionAction fs)
            (afterAction (spineAction fs same false) (Proof.Core.conv_cold fs))))))

/-- The saved head certificate remains valid throughout the delta tail. -/
theorem deltaTail_spec {W names fs} (ih : CoreSpec W names fs)
    (hSame : NeedsBC.SameHeadGeneralSpec W names) (same : Bool) (rank : U8) :
    ConvFor W names (fun a b => same = true → MatchingHeads a b) (deltaTail fs same rank) := by
  unfold deltaTail
  apply afterAction_for_spec
  · cases same with
    | false => exact .of_contract (passAction_spec W names)
    | true =>
      simp only [Bool.true_eq, ite_true]
      split
      · simpa using andAction_for_spec (.of_contract (boolAction_spec (congruentBool_spec ih nbe.PROBE_BUDGET)))
          (spineAction_spec ih true true)
      · exact .of_contract (passAction_spec W names)
  · apply afterAction_for_spec (.of_contract (proofAction_spec ih))
    apply afterAction_for_spec (.of_contract (testAction_spec (reduceAction_spec ih true)))
    apply afterAction_for_spec (.of_contract (testAction_spec (reduceAction_spec ih false)))
    apply afterAction_for_spec (.of_contract (definitionAction_spec ih hSame))
    exact afterAction_for_spec (spineAction_spec ih same false) (.of_contract ih.conv_cold)

/-- Head identity and rank are read once before the delta tail. -/
noncomputable def deltaHead (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) := do
  let (same, en) ← nbe.Engine.same_head self x y
  let view ← nbe.Engine.view en
  let (rank, _) ← nbe.View.delta_rank view x
  deltaTail fs same rank en x y

theorem deltaHead_spec {W names fs} (ih : CoreSpec W names fs)
    (hSame : NeedsBC.SameHeadGeneralSpec W names) :
    ConvStepContract W names (deltaHead fs) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold deltaHead at hc
  obtain ⟨⟨same, en⟩, hcall, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hSame self x y same en hcall G Δ a b hi hx hy hux huy
  obtain ⟨view, _, hc⟩ := bind_eq_ok hc
  obtain ⟨⟨rank, index⟩, _, hc⟩ := bind_eq_ok hc
  exact convStep_prepend hx hy hg1 hf1 hs1
    (deltaTail_spec ih hSame same rank en x y out hc G1 Δ1 a b hi1 (hx.mono hs1) (hy.mono hs1)
      (by rw [hf1.depth]; exact hba) (by rw [hf1.depth]; exact hbb)
      (hg1.usableVal hf1 hx hux) (hg1.usableVal hf1 hy huy) (hq1 same rfl))

/-- The delta dispatcher first attempts each eager reduction heuristic. -/
noncomputable def deltaEntry (fs : Proof.Core.Functions) :=
  afterAction (testAction (valueTest nbe.View.reduces_first true) (reduceAction fs true))
    (afterAction (testAction (valueTest nbe.View.reduces_first false) (reduceAction fs false))
      (deltaHead fs))

theorem deltaEntry_spec {W names fs} (ih : CoreSpec W names fs)
    (hSame : NeedsBC.SameHeadGeneralSpec W names) : ConvStepContract W names (deltaEntry fs) :=
  afterAction_spec (testAction_spec (reduceAction_spec ih true))
    (afterAction_spec (testAction_spec (reduceAction_spec ih false)) (deltaHead_spec ih hSame))

/-- The action phases are the generated delta-conversion body. -/
theorem conv_delta_body_eq (fs : Proof.Core.Functions) (self : nbe.Engine) (x y : nbe.V) :
    Proof.Core.conv_delta (Proof.Core.body fs) self x y = deltaEntry fs self x y := by
  dsimp only [Proof.Core.conv_delta, Proof.Core.body]
  delta deltaEntry deltaHead deltaTail afterAction testAction valueTest passAction
    reduceAction proofAction definitionAction andAction reduceBothAction spineAction
    boolAction congruentBool
  dsimp only [Proof.Core.step, Proof.Core.congruent, Proof.Core.proof_irrelevant,
    Proof.Core.probe_spines, Proof.Core.conv_spines, Proof.Core.conv_cold]
  abstract_dispatch_callbacks [Proof.Core.step fs, Proof.Core.congruent fs, Proof.Core.proof_irrelevant fs,
    Proof.Core.probe_spines fs, Proof.Core.conv_spines fs, Proof.Core.conv_cold fs,
    nbe.Engine.same_head, nbe.View.reduces_first, nbe.View.delta_rank,
    nbe.View.is_eliminator, nbe.View.is_definition]
  dsimp only [Bind.bind, instMonadResult, Aeneas.Std.uncurry]
  simp only [nbe.Engine.view, bind_ok, Aeneas.Std.bind_assoc, ite_true, ite_false,
    Bool.false_eq_true]
  repeat' (subst_vars; first
    | with_reducible rfl
    | contradiction
    | dispatch_head_step
    | with_reducible dispatch_bind_congr
    | simp only [core.option.Option.is_some, core.option.Option.unwrap_or, Option.getD, lift]
    | split)

/-- Delta conversion certifies each reduction continuation and every positive probe. -/
theorem conv_delta_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hSame : NeedsBC.SameHeadGeneralSpec W names) :
    Contract.conv_delta W names (Proof.Core.body fs) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  rw [conv_delta_body_eq] at hc
  exact deltaEntry_spec ih hSame self x y out hc G Δ a b hi hx hy hba hbb hux huy

end Kernel.Proof.Nbe
