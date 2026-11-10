import Proof.Nbe.ConvActionFootprint
import Proof.Nbe.Delta
import Proof.Nbe.StepDispatch

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Head comparison changes only universe-comparison storage. -/
theorem same_head_local_footprint {W names G Δ self en x y answer a b}
    (inv : Inv W G Δ names self) (ha : ReadsVal (Rd.ofEngine names self) x a)
    (hb : ReadsVal (Rd.ofEngine names self) y b)
    (call : nbe.Engine.same_head self x y = ok (answer, en)) (n : Nat) : LocalFootprint n self en := by
  obtain ⟨sx, hsx⟩ := Option.isSome_iff_exists.mp ha.isSome
  obtain ⟨sy, hsy⟩ := Option.isSome_iff_exists.mp hb.isSome
  obtain ⟨view, hv, hx⟩ := engine_view_val hsx
  cases Result.ok_injective hv
  obtain ⟨view, hv, hy⟩ := engine_view_val hsy
  cases Result.ok_injective hv
  unfold nbe.Engine.same_head at call
  simp only [nbe.Engine.view, bind_ok, hx, hy] at call
  clear inv ha hb hsx hsy hx hy
  cases sx <;> simp only at call
  all_goals try (cases Result.ok_injective call; exact .refl _ _)
  rename_i rhx spx
  cases sy <;> simp only at call
  all_goals try (cases Result.ok_injective call; exact .refl _ _)
  rename_i rhy spy
  cases rhx <;> cases rhy <;> simp only at call
  all_goals first
    | (obtain ⟨_, _, call⟩ := bind_eq_ok call
       cases Result.ok_injective call; exact .refl _ _)
    | (split at call
       · exact .of_eq (congrArg (fun tab => tab.contents) (levels_eq_prefix_state call).1)
       · cases Result.ok_injective call; exact .refl _ _)

/-- A read-only head comparison precedes a bounded spine comparison. -/
theorem headSpineAction_footprint {W names fs} (ih : CoreSpec W names fs)
    (spines : Scalar2FootprintContract W names (Proof.Core.conv_spines fs)) :
    ActionFootprintContract W names (headSpineAction fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold headSpineAction at call
  obtain ⟨⟨same, en⟩, compared, call⟩ := bind_eq_ok call
  have foot := same_head_local_footprint inv hx hy compared n
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ :=
    NeedsBC.sameHeadGeneral_spec W names self x y same en compared G Δ a b inv hx hy ux uy
  unfold spineAction at call
  cases same
  · cases Result.ok_injective call
    exact ⟨foot, inv1.prefixes, fun _ _ h => by cases h⟩
  · obtain ⟨foot2, prefixes2, bounded⟩ := boolAction_footprint spines en x y out call G1 Δ1 a b inv1
      (hx.mono growth1.toStoreExtends) (hy.mono growth1.toStoreExtends) (frame1.depth ▸ ba) (frame1.depth ▸ bb)
      (ghost1.usableVal frame1 hx ux) (ghost1.usableVal frame1 hy uy) n inv1.prefixes withinA withinB
    exact ⟨foot.trans foot2, prefixes2, bounded⟩

/-- Neutral dispatch's tests preserve the input store and select bounded spine conversion. -/
theorem neutralFastAction_footprint {W names fs} (ih : CoreSpec W names fs)
    (spines : Scalar2FootprintContract W names (Proof.Core.conv_spines fs)) :
    ActionFootprintContract W names (neutralFastAction fs) := by
  unfold neutralFastAction
  apply testAction_footprint
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨reducible, _, call⟩ := bind_eq_ok call
  cases reducible
  · exact headSpineAction_footprint ih spines self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  · exact passAction_footprint W names self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB

/-- The final reducibility tests select a bounded delta or cold transition. -/
theorem chooseDeltaCold_footprint {W names fs}
    (delta : ConvStepFootprintContract W names (Proof.Core.conv_delta fs))
    (cold : ConvStepFootprintContract W names (Proof.Core.conv_cold fs)) :
    ConvStepFootprintContract W names (chooseDeltaCold fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold chooseDeltaCold at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨dx, _, call⟩ := bind_eq_ok call
  cases dx
  · obtain ⟨dy, _, call⟩ := bind_eq_ok call
    cases dy
    · exact cold self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    · exact delta self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  · exact delta self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB

/-- Each phase of generated conversion dispatch preserves the common operand prefix. -/
theorem conv_step_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (lambdas : Scalar2FootprintContract W names (Proof.Core.conv_lambdas fs))
    (pis : Scalar2FootprintContract W names (Proof.Core.conv_pis fs))
    (spines : Scalar2FootprintContract W names (Proof.Core.conv_spines fs))
    (delta : ConvStepFootprintContract W names (Proof.Core.conv_delta fs))
    (cold : ConvStepFootprintContract W names (Proof.Core.conv_cold fs)) :
    ConvStepFootprintContract W names (Proof.Core.conv_step (Proof.Core.body fs)) := by
  intro self x y out call
  rw [conv_step_body_eq] at call
  exact afterAction_footprint (shapeAction_spec ih) (shapeAction_footprint ih lambdas)
    (afterAction_footprint (piAction_spec ih) (piAction_footprint pis)
      (afterAction_footprint (predecessorAction_spec (NeedsBC.natPredecessor_spec W names))
        (predecessorAction_footprint W names)
        (afterAction_footprint (zeroAction_spec W names) (zeroAction_footprint W names)
          (afterAction_footprint (neutralFastAction_spec ih) (neutralFastAction_footprint ih spines)
            (chooseDeltaCold_footprint delta cold))))) self x y out call

/-- Congruence bounds its state independently of its remaining recursion budget. -/
def CongruentFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → U32 →
      Result (core.result.Result Bool nbe.Failure × nbe.Engine × U32)) : Prop :=
  ∀ self x y budget out, f self x y budget = ok out → ∀ G Δ a b,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
    ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
    G.UsableVal Δ x → G.UsableVal Δ y → ∀ n,
    StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → b.LocalPrefix W n →
    LocalFootprint n self out.2.1 ∧ StorePrefixInv W (Rd.ofEngine names out.2.1)

/-- Dropping the congruence budget retains its state footprint. -/
theorem congruentBool_footprint {W names fs}
    (safe : CongruentFootprintContract W names (Proof.Core.congruent fs)) (budget : U32) :
    Scalar2FootprintContract W names (congruentBool fs budget) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold congruentBool at call
  obtain ⟨⟨r, en, remaining⟩, compared, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact safe self x y budget _ compared G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB

/-- A saved head verdict selects bounded ordinary or probing spine comparison. -/
theorem spineAction_footprint {W names fs}
    (spines : Scalar2FootprintContract W names (Proof.Core.conv_spines fs))
    (probe : Scalar2FootprintContract W names (Proof.Core.probe_spines fs)) (same probing : Bool) :
    ActionFootprintContract W names (spineAction fs same probing) := by
  unfold spineAction
  cases same
  · exact passAction_footprint W names
  · simp only [Bool.true_eq, ite_true]
    apply boolAction_footprint
    cases probing
    · exact spines
    · exact probe

/-- Definition rank heuristics select bounded one-sided or double reductions. -/
theorem definitionAction_footprint {W names fs} (ih : CoreSpec W names fs)
    (step : StepFootprintContract W names (Proof.Core.step fs)) :
    ActionFootprintContract W names (definitionAction fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold definitionAction at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨dx, _, call⟩ := bind_eq_ok call
  obtain ⟨dy, _, call⟩ := bind_eq_ok call
  have left := reduceAction_footprint ih step true
  have right := reduceAction_footprint ih step false
  have both := reduceBothAction_footprint ih step
  cases dx
  · cases dy
    · exact passAction_footprint W names self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    · exact right self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  · cases dy
    · exact left self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨same, en⟩, compared, call⟩ := bind_eq_ok call
      have foot := same_head_local_footprint inv hx hy compared n
      obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ :=
        NeedsBC.sameHeadGeneral_spec W names self x y same en compared G Δ a b inv hx hy ux uy
      have finish : ∀ action, ActionFootprintContract W names action → action en x y = ok out →
          ConvStepFootprintPost W names n self (actionOut out) := by
        intro action safe call
        obtain ⟨foot2, prefixes2, bounded2⟩ := safe en x y out call G1 Δ1 a b inv1
          (hx.mono growth1.toStoreExtends) (hy.mono growth1.toStoreExtends) (frame1.depth ▸ ba) (frame1.depth ▸ bb)
          (ghost1.usableVal frame1 hx ux) (ghost1.usableVal frame1 hy uy) n inv1.prefixes withinA withinB
        exact ⟨foot.trans foot2, prefixes2, bounded2⟩
      dsimp! at call
      split at call
      · exact finish _ (andAction_footprint (reduceBothAction_spec ih) both both) call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        split at call
        · exact finish _ (andAction_footprint (reduceBothAction_spec ih) both both) call
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          split at call
          · exact finish _ (andAction_footprint (reduceAction_spec ih true) left both) call
          · exact finish _ (andAction_footprint (reduceAction_spec ih false) right both) call

/-- A dispatcher retains the shape certificate read before its action phases. -/
def ConvForFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (P : CVal → CVal → Prop)
    (f : nbe.Engine → nbe.V → nbe.V → Result (core.result.Result nbe.Step nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self x y out, f self x y = ok out → ∀ G Δ a b,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
    ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
    G.UsableVal Δ x → G.UsableVal Δ y → P a b → ∀ n,
    StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → b.LocalPrefix W n →
    ConvStepFootprintPost W names n self out

/-- A dispatcher with no shape premise works under any saved certificate. -/
theorem ConvForFootprintContract.of_contract {W names P f}
    (safe : ConvStepFootprintContract W names f) : ConvForFootprintContract W names P f := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy _
  exact safe self x y out call G Δ a b inv hx hy ba bb ux uy

/-- Action sequencing preserves the saved certificate and the operands' prefix. -/
theorem afterAction_for_footprint {W names P f next} (semantic : ActionFor W names P f)
    (first : ActionFootprintContract W names f) (rest : ConvForFootprintContract W names P next) :
    ConvForFootprintContract W names P (afterAction f next) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy saved n prefixes withinA withinB
  unfold afterAction at call
  obtain ⟨result, called, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bounded1⟩ := first self x y result called G Δ a b inv hx hy ba bb ux uy
    n prefixes withinA withinB
  cases result with
  | inr result =>
    cases Result.ok_injective call
    exact ⟨foot1, prefixes1, bounded1⟩
  | inl en =>
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ :=
      semantic self x y _ called G Δ a b inv hx hy ba bb ux uy saved
    obtain ⟨foot2, prefixes2, bounded2⟩ := rest en x y out call G1 Δ1 a b inv1
      (hx.mono growth1.toStoreExtends) (hy.mono growth1.toStoreExtends) (frame1.depth ▸ ba) (frame1.depth ▸ bb)
      (ghost1.usableVal frame1 hx ux) (ghost1.usableVal frame1 hy uy) saved
      n prefixes1 withinA withinB
    exact ⟨foot1.trans foot2, prefixes2, bounded2⟩

/-- Delta conversion retains its saved head certificate through every bounded action. -/
theorem deltaTail_footprint {W names fs} (ih : CoreSpec W names fs)
    (step : StepFootprintContract W names (Proof.Core.step fs))
    (congruent : CongruentFootprintContract W names (Proof.Core.congruent fs))
    (spines : Scalar2FootprintContract W names (Proof.Core.conv_spines fs))
    (probe : Scalar2FootprintContract W names (Proof.Core.probe_spines fs))
    (proof : Scalar2FootprintContract W names (Proof.Core.proof_irrelevant fs))
    (cold : ConvStepFootprintContract W names (Proof.Core.conv_cold fs)) (same : Bool) (rank : U8) :
    ConvForFootprintContract W names (fun a b => same = true → MatchingHeads a b) (deltaTail fs same rank) := by
  unfold deltaTail
  apply afterAction_for_footprint
  · cases same
    · exact .of_contract (passAction_spec W names)
    · simp only [Bool.true_eq, ite_true]
      split
      · exact andAction_for_spec (.of_contract (boolAction_spec (congruentBool_spec ih nbe.PROBE_BUDGET)))
          (by simpa only [Bool.true_eq] using spineAction_spec ih true true)
      · exact .of_contract (passAction_spec W names)
  · cases same
    · exact passAction_footprint W names
    · simp only [Bool.true_eq, ite_true]
      split
      · exact andAction_footprint (boolAction_spec (congruentBool_spec ih nbe.PROBE_BUDGET))
          (boolAction_footprint (congruentBool_footprint congruent nbe.PROBE_BUDGET))
          (spineAction_footprint spines probe true true)
      · exact passAction_footprint W names
  · exact afterAction_for_footprint (.of_contract (proofAction_spec ih)) (proofAction_footprint proof)
      (afterAction_for_footprint (.of_contract (testAction_spec (reduceAction_spec ih true)))
        (testAction_footprint (reduceAction_footprint ih step true))
        (afterAction_for_footprint (.of_contract (testAction_spec (reduceAction_spec ih false)))
          (testAction_footprint (reduceAction_footprint ih step false))
          (afterAction_for_footprint (.of_contract (definitionAction_spec ih)) (definitionAction_footprint ih step)
            (afterAction_for_footprint (spineAction_spec ih same false)
              (spineAction_footprint spines probe same false) (.of_contract cold)))))

/-- Delta dispatch bounds head comparison and all eager, rank-selected and fallback reductions. -/
theorem conv_delta_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (step : StepFootprintContract W names (Proof.Core.step fs))
    (congruent : CongruentFootprintContract W names (Proof.Core.congruent fs))
    (spines : Scalar2FootprintContract W names (Proof.Core.conv_spines fs))
    (probe : Scalar2FootprintContract W names (Proof.Core.probe_spines fs))
    (proof : Scalar2FootprintContract W names (Proof.Core.proof_irrelevant fs))
    (cold : ConvStepFootprintContract W names (Proof.Core.conv_cold fs)) :
    ConvStepFootprintContract W names (Proof.Core.conv_delta (Proof.Core.body fs)) := by
  have head : ConvStepFootprintContract W names (deltaHead fs) := by
    intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    unfold deltaHead at call
    obtain ⟨⟨same, en⟩, compared, call⟩ := bind_eq_ok call
    have foot := same_head_local_footprint inv hx hy compared n
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ :=
      NeedsBC.sameHeadGeneral_spec W names self x y same en compared G Δ a b inv hx hy ux uy
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨rank, _⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨foot2, prefixes2, bounded2⟩ := deltaTail_footprint ih step congruent spines probe proof cold same rank
      en x y out call G1 Δ1 a b inv1 (hx.mono growth1.toStoreExtends) (hy.mono growth1.toStoreExtends)
      (frame1.depth ▸ ba) (frame1.depth ▸ bb) (ghost1.usableVal frame1 hx ux) (ghost1.usableVal frame1 hy uy)
      (result1 same rfl) n inv1.prefixes withinA withinB
    exact ⟨foot.trans foot2, prefixes2, bounded2⟩
  intro self x y out call
  rw [conv_delta_body_eq] at call
  exact afterAction_footprint (testAction_spec (reduceAction_spec ih true))
    (testAction_footprint (reduceAction_footprint ih step true))
    (afterAction_footprint (testAction_spec (reduceAction_spec ih false))
      (testAction_footprint (reduceAction_footprint ih step false)) head) self x y out call

end Kernel.Proof.Nbe
