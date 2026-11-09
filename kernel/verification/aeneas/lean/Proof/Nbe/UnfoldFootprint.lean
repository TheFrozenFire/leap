import Proof.Nbe.DefinitionFootprint
import Proof.Nbe.NativeFootprint
import Proof.Nbe.ReductionUnfold

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Unfolding preserves the local prefix of its definition-headed value and spine. -/
def UnfoldFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → U32 → nbe.List → U32 →
      Result (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v n levels sp out, f self v n levels sp = ok out → ∀ G Δ us es,
    Inv W G Δ names self →
    (Rd.ofEngine names self).slotVal v = some (.Neutral (.Const n levels .Definition) sp) →
    ReadsVal (Rd.ofEngine names self) v (.neutral (.const n us .Definition) es) →
    (CVal.neutral (.const n us .Definition) es).Below Δ.depth → G.UsableVal Δ v →
    ∀ bound, StorePrefixInv W (Rd.ofEngine names self) →
      (CVal.neutral (.const n us .Definition) es).LocalPrefix W bound → StepFootprintPost W names bound self out

/-- Unfolding composes native evaluation, definition evaluation and spine application footprints. -/
theorem unfold_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (native : ConstStepFootprintContract W names (fun cls => cls = .Definition)
      (fun self n _ sp => Proof.Core.native_arithmetic fs self n sp))
    (definition : DefinitionFootprintContract W names (Proof.Core.definition fs)) :
    UnfoldFootprintContract W names (Proof.Core.unfold (Proof.Core.body fs)) := by
  intro self v n levels sp out call G Δ us es inv raw read below usable bound prefixes bounded
  obtain ⟨_, _, equal, head, spine⟩ := reads_neutral raw read
  obtain ⟨rfl, rfl⟩ := CVal.neutral.inj equal
  cases head with
  | const hname levelsRead =>
    dsimp only [Proof.Core.unfold, Proof.Core.body] at call
    obtain ⟨⟨r, en1⟩, evaluatedNative, call⟩ := bind_eq_ok call
    obtain ⟨foot1, prefixes1, bounded1⟩ := native self n levels sp _ evaluatedNative G Δ v us .Definition
      es inv rfl raw read below usable bound prefixes bounded
    cases r with
    | Err err =>
      dsimp! at call
      cases Result.ok_injective call
      exact ⟨foot1, prefixes1, fun _ hv => by cases hv⟩
    | Ok opt =>
      cases opt with
      | some result =>
        dsimp! at call
        cases Result.ok_injective call
        exact ⟨foot1, prefixes1, bounded1⟩
      | none =>
        obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ :=
          ih.native_arithmetic self n levels sp _ evaluatedNative G Δ v us .Definition es
            inv rfl raw read below usable
        dsimp! at call
        obtain ⟨⟨r2, en2⟩, evaluatedDefinition, call⟩ := bind_eq_ok call
        obtain ⟨foot2, prefixes2, bounded2⟩ := definition en1 n levels _ evaluatedDefinition G1 Δ1 us
          inv1 (growth1.lvls levelsRead) bound prefixes1
        cases r2 with
        | Err err =>
          dsimp! at call
          cases Result.ok_injective call
          exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
        | Ok opt2 =>
          cases opt2 with
          | none =>
            dsimp! at call
            cases Result.ok_injective call
            exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
          | some h =>
            obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ :=
              ih.definition en1 n levels _ evaluatedDefinition G1 Δ1 us inv1 (growth1.lvls levelsRead)
            have growth := growth1.trans growth2
            have ghost := ghost1.trans ghost2 growth1
            have frame := frame1.trans frame2
            obtain ⟨B, hB, belowB, useB, _⟩ := result2 (some h) rfl h rfl
            obtain ⟨B', hB', boundedB⟩ := bounded2 h rfl
            cases Reads.functional hB' hB
            dsimp! at call
            obtain ⟨view, viewed, call⟩ := bind_eq_ok call
            cases Result.ok_injective viewed
            obtain ⟨els, listed, call⟩ := bind_eq_ok call
            simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, bind_ok] at call
            obtain ⟨⟨r3, en3⟩, applied, call⟩ := bind_eq_ok call
            have parts := inv.handles.slotVal raw
            obtain ⟨node, stored⟩ := Option.isSome_iff_exists.mp parts.1
            have spineOrigin : (G2.handles.spine sp).Refines (G.handles.val v) := by
              rw [ghost.spines sp node stored]
              exact parts.2.1
            have readings := elims_spec (spine.mono growth.toStoreExtends) listed
            have origins := elims_origins inv2.handles (spine.mono growth.toStoreExtends) spineOrigin listed
            obtain ⟨foot3, prefixes3, bounded3⟩ := ih.apply_elims_footprint en2 h _ _ applied G2 Δ2 B es
              (G.handles.val v) inv2 hB readings (belowB _ trivial) (by rw [frame.depth]; exact below.2)
              (frame.usable usable) (useB.trans (.independent _)) origins bound prefixes2 boundedB bounded.2
            cases r3 with
            | Err err =>
              repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc,
                core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at call)
              cases Result.ok_injective call
              exact ⟨(foot1.trans foot2).trans foot3, prefixes3, fun _ hv => by cases hv⟩
            | Ok result =>
              repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc,
                core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once] at call)
              cases Result.ok_injective call
              exact ⟨(foot1.trans foot2).trans foot3, prefixes3, fun v hv => by cases hv; exact bounded3 _ rfl⟩

end Kernel.Proof.Nbe
