import Proof.Nbe.ConvTraversalFootprint
import Proof.Nbe.ConversionActions
import Proof.Nbe.DeltaActions
import Proof.Nbe.StepShapes
import Proof.Nbe.LevelListFootprint
import Proof.Nbe.NatPredecessorBC
import Proof.Nbe.LocalStepFootprint
import Proof.Nbe.FootprintNeedsBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A reduction step bounds its state and optional result by its input's prefix. -/
def StepFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
    a.Below Δ.depth → G.UsableVal Δ v →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n →
      StepFootprintPost W names n self out

/-- A conversion action bounds its state and any successor pair by its operands' common prefix. -/
def ActionFootprintContract (W : World) (names : verified_arena.Arena env.NameKey) (f : ConvAction) : Prop :=
  ∀ self x y out, f self x y = ok out → ∀ G Δ a b,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
    ReadsVal (Rd.ofEngine names self) y b → a.Below Δ.depth → b.Below Δ.depth →
    G.UsableVal Δ x → G.UsableVal Δ y →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n → b.LocalPrefix W n →
      ConvStepFootprintPost W names n self (actionOut out)

/-- Prefix-preserving actions compose with a remaining conversion dispatcher. -/
theorem afterAction_footprint {W names f next} (semantic : ActionContract W names f)
    (first : ActionFootprintContract W names f) (rest : ConvStepFootprintContract W names next) :
    ConvStepFootprintContract W names (afterAction f next) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold afterAction at call
  obtain ⟨result, called, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bounded1⟩ := first self x y result called G Δ a b inv hx hy ba bb ux uy
    n prefixes withinA withinB
  cases result with
  | inr result =>
    cases Result.ok_injective call
    exact ⟨foot1, prefixes1, bounded1⟩
  | inl en =>
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ := semantic self x y _ called G Δ a b inv hx hy ba bb ux uy
    obtain ⟨foot2, prefixes2, bounded2⟩ := rest en x y out call G1 Δ1 a b inv1 (hx.mono growth1.toStoreExtends) (hy.mono growth1.toStoreExtends)
      (frame1.depth ▸ ba) (frame1.depth ▸ bb) (ghost1.usableVal frame1 hx ux) (ghost1.usableVal frame1 hy uy)
      n prefixes1 withinA withinB
    exact ⟨foot1.trans foot2, prefixes2, bounded2⟩

/-- Passing to the next action leaves the local store unchanged. -/
theorem passAction_footprint (W names) : ActionFootprintContract W names passAction := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  cases Result.ok_injective call
  exact ⟨.refl _ _, prefixes, fun _ _ h => by cases h⟩

/-- A Boolean action retains the called comparison's state footprint. -/
theorem boolAction_footprint {W names f} (safe : Scalar2FootprintContract W names f) :
    ActionFootprintContract W names (boolAction f) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold boolAction at call
  obtain ⟨⟨r, en⟩, compared, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes⟩ := safe self x y _ compared G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes, fun _ _ h => by cases h⟩
  | Ok verdict =>
    cases verdict <;> cases Result.ok_injective call
    all_goals exact ⟨foot, prefixes, fun _ _ h => by cases h⟩

/-- A read-only condition selects a prefix-preserving action. -/
theorem testAction_footprint {W names test f} (safe : ActionFootprintContract W names f) :
    ActionFootprintContract W names (testAction test f) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold testAction at call
  obtain ⟨yes, _, call⟩ := bind_eq_ok call
  cases yes
  · exact passAction_footprint W names self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  · exact safe self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB

/-- Proof irrelevance's optional verdict creates no successor comparison. -/
theorem proofAction_footprint {W names fs}
    (safe : Scalar2FootprintContract W names (Proof.Core.proof_irrelevant fs)) :
    ActionFootprintContract W names (proofAction fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold proofAction at call
  obtain ⟨⟨r, en⟩, compared, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes⟩ := safe self x y _ compared G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes, fun _ _ h => by cases h⟩
  | Ok verdict =>
    cases verdict <;> cases Result.ok_injective call
    all_goals exact ⟨foot, prefixes, fun _ _ h => by cases h⟩

/-- One-sided reduction bounds the replacement operand and retains the other operand's prefix. -/
theorem reduceAction_footprint {W names fs} (ih : CoreSpec W names fs)
    (safe : StepFootprintContract W names (Proof.Core.step fs)) (left : Bool) :
    ActionFootprintContract W names (reduceAction fs left) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold reduceAction at call
  cases left
  all_goals
    simp only [Bool.false_eq_true, Bool.true_eq, ite_false, ite_true] at call
    obtain ⟨⟨r, en⟩, reduced, call⟩ := bind_eq_ok call
  case false =>
    obtain ⟨foot, prefixes1, bounded⟩ := safe self y _ reduced G Δ b inv hy bb uy n prefixes withinB
    obtain ⟨_, _, _, _, _, growth, _⟩ := ih.step self y _ reduced G Δ b inv hy bb uy
    cases r with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot, prefixes1, fun _ _ h => by cases h⟩
    | Ok next =>
      cases next with
      | none =>
        cases Result.ok_injective call
        exact ⟨foot, prefixes1, fun _ _ h => by cases h⟩
      | some v =>
        cases Result.ok_injective call
        refine ⟨foot, prefixes1, fun u w h => ?_⟩
        cases h
        exact ⟨⟨a, hx.mono growth.toStoreExtends, withinA⟩, bounded v rfl⟩
  case true =>
    obtain ⟨foot, prefixes1, bounded⟩ := safe self x _ reduced G Δ a inv hx ba ux n prefixes withinA
    obtain ⟨_, _, _, _, _, growth, _⟩ := ih.step self x _ reduced G Δ a inv hx ba ux
    cases r with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot, prefixes1, fun _ _ h => by cases h⟩
    | Ok next =>
      cases next with
      | none =>
        cases Result.ok_injective call
        exact ⟨foot, prefixes1, fun _ _ h => by cases h⟩
      | some v =>
        cases Result.ok_injective call
        refine ⟨foot, prefixes1, fun u w h => ?_⟩
        cases h
        exact ⟨bounded v rfl, ⟨b, hy.mono growth.toStoreExtends, withinB⟩⟩

/-- A second action retains the first action's footprint when the first continues. -/
theorem andAction_footprint {W names first next} (semantic : ActionContract W names first)
    (safeFirst : ActionFootprintContract W names first) (safeNext : ActionFootprintContract W names next) :
    ActionFootprintContract W names (andAction first next) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold andAction at call
  obtain ⟨result, called, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bounded1⟩ := safeFirst self x y result called G Δ a b inv hx hy ba bb ux uy
    n prefixes withinA withinB
  cases result with
  | inr result =>
    cases Result.ok_injective call
    exact ⟨foot1, prefixes1, bounded1⟩
  | inl en =>
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ := semantic self x y _ called G Δ a b inv hx hy ba bb ux uy
    obtain ⟨foot2, prefixes2, bounded2⟩ := safeNext en x y out call G1 Δ1 a b inv1 (hx.mono growth1.toStoreExtends) (hy.mono growth1.toStoreExtends)
      (frame1.depth ▸ ba) (frame1.depth ▸ bb) (ghost1.usableVal frame1 hx ux) (ghost1.usableVal frame1 hy uy)
      n prefixes1 withinA withinB
    exact ⟨foot1.trans foot2, prefixes2, bounded2⟩

/-- Double reduction bounds both optional replacements by the operands' common prefix. -/
theorem reduceBothAction_footprint {W names fs} (ih : CoreSpec W names fs)
    (safe : StepFootprintContract W names (Proof.Core.step fs)) :
    ActionFootprintContract W names (reduceBothAction fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold reduceBothAction at call
  obtain ⟨⟨rx, en1⟩, reducedX, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bounded1⟩ := safe self x _ reducedX G Δ a inv hx ba ux n prefixes withinA
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ := ih.step self x _ reducedX G Δ a inv hx ba ux
  cases rx with
  | Err err => cases Result.ok_injective call; exact ⟨foot1, prefixes1, fun _ _ h => by cases h⟩
  | Ok ox =>
    obtain ⟨⟨ry, en2⟩, reducedY, call⟩ := bind_eq_ok call
    obtain ⟨foot2, prefixes2, bounded2⟩ := safe en1 y _ reducedY G1 Δ1 b inv1 (hy.mono growth1.toStoreExtends)
      (frame1.depth ▸ bb) (ghost1.usableVal frame1 hy uy) n prefixes1 withinB
    obtain ⟨_, _, _, _, _, growth2, _⟩ := ih.step en1 y _ reducedY G1 Δ1 b inv1 (hy.mono growth1.toStoreExtends)
      (frame1.depth ▸ bb) (ghost1.usableVal frame1 hy uy)
    cases ry with
    | Err err => cases Result.ok_injective call; exact ⟨foot1.trans foot2, prefixes2, fun _ _ h => by cases h⟩
    | Ok oy =>
      have boundX : PrefixValReads W n (Rd.ofEngine names en2) (ox.getD x) := by
        cases ox with
        | none => exact ⟨a, hx.mono (growth1.trans growth2), withinA⟩
        | some v =>
          obtain ⟨A, hA, within⟩ := bounded1 v rfl
          exact ⟨A, hA.mono growth2.toStoreExtends, within⟩
      have boundY : PrefixValReads W n (Rd.ofEngine names en2) (oy.getD y) := by
        cases oy with
        | none => exact ⟨b, hy.mono (growth1.trans growth2), withinB⟩
        | some v => exact bounded2 v rfl
      dsimp! at call
      split at call
      · cases Result.ok_injective call
        exact ⟨foot1.trans foot2, prefixes2, fun u v h => by cases h; exact ⟨boundX, boundY⟩⟩
      · cases Result.ok_injective call
        exact ⟨foot1.trans foot2, prefixes2, fun _ _ h => by cases h⟩

/-- Mapping a Boolean comparison to a final step retains its state footprint. -/
theorem coldBool_footprint {W names f} (safe : Scalar2FootprintContract W names f) :
    ConvStepFootprintContract W names (coldBool f) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold coldBool at call
  obtain ⟨⟨r, en⟩, compared, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1⟩ := safe self x y _ compared G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  cases r
  all_goals
    repeat' (first | dsimp! at call | simp only [core.result.Result.map,
      nbe.Step.Done.Insts.CoreOpsFunctionFnOnceTupleBoolStep.call_once, nbe.Step.Done.constructor, bind_ok] at call)
    cases Result.ok_injective call
    exact ⟨foot, prefixes1, fun _ _ h => by cases h⟩

/-- A shape comparison terminates after its bounded Boolean computation. -/
theorem stopBoolAction_footprint {W names f} (safe : Scalar2FootprintContract W names f) :
    ActionFootprintContract W names (stopBoolAction f) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold stopBoolAction at call
  obtain ⟨result, compared, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact coldBool_footprint safe self x y result compared G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB

/-- The Π shape tests choose a bounded binder comparison or leave the engine unchanged. -/
theorem piAction_footprint {W names fs}
    (safe : Scalar2FootprintContract W names (Proof.Core.conv_pis fs)) :
    ActionFootprintContract W names (piAction fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold piAction at call
  obtain ⟨view, _, call⟩ := bind_eq_ok call
  obtain ⟨px, _, call⟩ := bind_eq_ok call
  cases px with
  | false => exact passAction_footprint W names self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  | true =>
    obtain ⟨py, _, call⟩ := bind_eq_ok call
    cases py
    · exact passAction_footprint W names self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    · exact stopBoolAction_footprint safe self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB

/-- Shape dispatch bounds the lambda comparison and preserves term-local state in each literal comparison. -/
theorem shapeAction_footprint {W names fs} (ih : CoreSpec W names fs)
    (safe : Scalar2FootprintContract W names (Proof.Core.conv_lambdas fs)) :
    ActionFootprintContract W names (shapeAction fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  obtain ⟨_, _, _, _, invout, _, _⟩ := shapeAction_spec ih self x y out call G Δ a b inv hx hy ba bb ux uy
  unfold shapeAction at call
  obtain ⟨view, _, call⟩ := bind_eq_ok call
  obtain ⟨vx, _, call⟩ := bind_eq_ok call
  obtain ⟨vy, _, call⟩ := bind_eq_ok call
  cases vx <;> cases vy
  all_goals dsimp only at call
  all_goals first
    | exact passAction_footprint W names self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    | exact stopBoolAction_footprint safe self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    | (obtain ⟨⟨same, en⟩, compared, call⟩ := bind_eq_ok call
       cases Result.ok_injective call
       exact ⟨.of_eq (congrArg (fun tab => tab.contents) (level_eq_prefix_state compared).1),
         invout.prefixes, fun _ _ h => by cases h⟩)
    | (obtain ⟨same, _, call⟩ := bind_eq_ok call
       cases Result.ok_injective call
       exact ⟨.refl _ _, prefixes, fun _ _ h => by cases h⟩)

/-- A recognized predecessor is a subvalue of its source, or a local-free numeral. -/
theorem natPred_localPrefix {W a b n} (pred : natPred W a = some b) (within : a.LocalPrefix W n) :
    b.LocalPrefix W n := by
  unfold natPred at pred
  split at pred
  · cases Option.some.inj pred; trivial
  · split at pred
    · cases Option.some.inj pred; exact within.2.1
    · cases pred
  · cases pred

/-- Recognizing a predecessor allocates only a numeral, preserving every local declaration prefix. -/
theorem nat_predecessor_local_footprint {self v out} (call : nbe.Engine.nat_predecessor self v = ok out)
    (n : Nat) : LocalFootprint n self out.2 := by
  unfold nbe.Engine.nat_predecessor at call
  obtain ⟨view, _, call⟩ := bind_eq_ok call
  obtain ⟨runtime, _, call⟩ := bind_eq_ok call
  cases runtime with
  | Neutral head sp =>
    cases head with
    | Const c ls cls =>
      cases cls with
      | Constructor =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        split at call
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          split at call
          · obtain ⟨_, _, call⟩ := bind_eq_ok call
            split at call
            · cases Result.ok_injective call; exact .refl _ _
            · obtain ⟨_, _, call⟩ := bind_eq_ok call
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              cases Result.ok_injective call; exact .refl _ _
          · cases Result.ok_injective call; exact .refl _ _
        · cases Result.ok_injective call; exact .refl _ _
      | _ => cases Result.ok_injective call; exact .refl _ _
    | _ => cases Result.ok_injective call; exact .refl _ _
  | Nat idx =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · cases Result.ok_injective call; exact .refl _ _
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨r, en⟩, numeral, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact (NeedsBE.natFootprint_spec _ _ _ _ numeral).mono (Nat.zero_le n)
  | _ => cases Result.ok_injective call; exact .refl _ _

/-- Predecessor comparison bounds both recognized predecessors by the common operand prefix. -/
theorem predecessorAction_footprint (W names) : ActionFootprintContract W names predecessorAction := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold predecessorAction at call
  obtain ⟨⟨px, en1⟩, predX, call⟩ := bind_eq_ok call
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ :=
    NeedsBC.natPredecessor_spec W names self x px en1 predX G Δ a inv hx ba ux
  have foot1 := nat_predecessor_local_footprint predX n
  obtain ⟨⟨py, en2⟩, predY, call⟩ := bind_eq_ok call
  have uy1 := ghost1.usableVal frame1 hy uy
  obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ :=
    NeedsBC.natPredecessor_spec W names en1 y py en2 predY G1 Δ1 b inv1 (hy.mono growth1.toStoreExtends) (frame1.depth ▸ bb) uy1
  have foot2 := nat_predecessor_local_footprint predY n
  cases px with
  | none => cases Result.ok_injective call; exact ⟨foot1.trans foot2, inv2.prefixes, fun _ _ h => by cases h⟩
  | some vx =>
    cases py with
    | none => cases Result.ok_injective call; exact ⟨foot1.trans foot2, inv2.prefixes, fun _ _ h => by cases h⟩
    | some vy =>
      cases Result.ok_injective call
      obtain ⟨A, hA, _, _, predA⟩ := result1 _ rfl vx rfl
      obtain ⟨B, hB, _, _, predB⟩ := result2 _ rfl vy rfl
      have withinX := natPred_localPrefix (predA Δ1 inv1.current (frame1.allows ux) rfl rfl) withinA
      have withinY := natPred_localPrefix (predB Δ2 inv2.current (frame2.allows uy1) rfl rfl) withinB
      exact ⟨foot1.trans foot2, inv2.prefixes, fun u v h => by
        cases h; exact ⟨⟨A, hA.mono growth2.toStoreExtends, withinX⟩, ⟨B, hB, withinY⟩⟩⟩

/-- Zero recognition leaves every term-local entry unchanged. -/
theorem zeroAction_footprint (W names) : ActionFootprintContract W names zeroAction := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold zeroAction at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨zx, _, call⟩ := bind_eq_ok call
  cases zx
  · exact passAction_footprint W names self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  · obtain ⟨zy, _, call⟩ := bind_eq_ok call
    cases zy
    · exact passAction_footprint W names self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
    · cases Result.ok_injective call
      exact ⟨.refl _ _, prefixes, fun _ _ h => by cases h⟩

end Kernel.Proof.Nbe
