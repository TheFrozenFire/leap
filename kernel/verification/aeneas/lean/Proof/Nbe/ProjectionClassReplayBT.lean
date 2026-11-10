import Proof.Nbe.HeadMaterializationBT
import Proof.Nbe.TagVariantSupport

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A constant-cache miss materializes the class returned by the current declaration lookup. -/
theorem head_value_const_miss_class {self en n l oldClass currentClass v key view}
    (packed : table.pack n l = ok key)
    (miss : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault self.s.heads key = ok none)
    (viewed : nbe.Engine.view self = ok view) (classified : nbe.View.class view n = ok currentClass)
    (call : nbe.Engine.head_value self (.Const n l oldClass) = ok (v, en)) :
    (Rd.ofEngine names en).slotVal v = some (.Neutral (.Const n l currentClass) 0#u32) := by
  change nbe.Engine.constant self n l = ok (v, en) at call
  unfold nbe.Engine.constant at call
  rw [packed, bind_ok, miss, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨declared, _, call⟩ := bind_eq_ok call
  rw [viewed, bind_ok, classified, bind_ok] at call
  obtain ⟨⟨w, en1⟩, pushed, call⟩ := bind_eq_ok call
  obtain ⟨index, vals, appended, engine⟩ := push_structure pushed
  have slot : (Rd.ofEngine names en1).slotVal w = some (.Neutral (.Const n l currentClass) 0#u32) := by
    rw [engine]
    simp [Rd.slotVal, appended, index]
  cases declared with
  | false => cases Result.ok_injective call; exact slot
  | true =>
    obtain ⟨heads, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact slot

/-- Re-materializing an uncached opaque constant after its constructor declaration gives a different recorded class. -/
theorem head_value_stale_opaque_not_exact {self en n l v key view us}
    (packed : table.pack n l = ok key)
    (miss : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault self.s.heads key = ok none)
    (viewed : nbe.Engine.view self = ok view) (classified : nbe.View.class view n = ok .Constructor)
    (call : nbe.Engine.head_value self (.Const n l .Opaque) = ok (v, en)) :
    ¬ ReadsVal (Rd.ofEngine names en) v (.neutral (.const n us .Opaque) []) := by
  have slot := head_value_const_miss_class (names := names) packed miss viewed classified call
  intro reading
  cases reading with
  | neutral raw head spine =>
    cases head
    rw [slot] at raw
    cases raw

/-- The exact projection-prefix contract cannot replay an opaque stored head through a constructor-class cache miss. -/
theorem projection_constant_replay_obstructionBT {W names G Δ self en n l t v us sp g T key view}
    (spec : ProjectionConstantHeadValueBT W names)
    (inv : Inv W G Δ names self)
    (raw : (Rd.ofEngine names self).slotVal v = some (.Neutral (.Const n l .Opaque) sp))
    (structural : ∃ nm, Spec.CNameReads self.env n nm)
    (levels : (Rd.ofEngine names self).LvlsReads l us)
    (below : (CVal.neutral (.const n us .Opaque) []).Below Δ.depth)
    (usable : G.UsableVal Δ v)
    (projected : ∃ vw, nbe.Engine.view self = ok vw ∧ nbe.View.has_projections vw sp = ok true)
    (typed : AtOrigin G (G.handles.val v) Δ (fun δ => Derives W δ (.headTy g (.const n us .Opaque) T)))
    (packed : table.pack n l = ok key)
    (miss : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault self.s.heads key = ok none)
    (viewed : nbe.Engine.view self = ok view) (classified : nbe.View.class view n = ok .Constructor)
    (call : nbe.Engine.head_value self (.Const n l .Opaque) = ok (t, en)) : False := by
  obtain ⟨G', Δ', ghost, frame, inv', growth, result⟩ :=
    spec self n l .Opaque t en G Δ v us sp g T call inv raw structural levels below usable projected typed
  obtain ⟨C, reading, bounded, origin, exactPrefix⟩ := result t rfl
  have same := exactPrefix.here inv'.current (LocalOrigin.allows_frameBT usable frame)
  rw [same] at reading
  exact head_value_stale_opaque_not_exact packed miss viewed classified call reading

/-- Constant-head re-materialization supplies a tag variant while preserving the exact name and universe instance. No rigid or local head type changes. -/
theorem head_value_const_variantBT {W names self en n l us v tag G Δ}
    (inv : Inv W G Δ names self) (structural : ∃ nm, Spec.CNameReads self.env n nm)
    (levels : (Rd.ofEngine names self).LvlsReads l us) (fitting : W.ClassFits n tag)
    (call : nbe.Engine.head_value self (.Const n l tag) = ok (v, en)) :
    EnginePost W names G Δ self (.Ok v, en) (fun _ G' R r =>
      ∃ tag', ReadsVal R r (.neutral (.const n us tag') []) ∧
        G'.handles.val r = .independent ∧
        TagVariant W.ClassFits (.neutral (.const n us tag) []) (.neutral (.const n us tag') [])) := by
  obtain ⟨G', Δ', ghost, frame, inv', growth, result⟩ :=
    head_value_const_materializesBT inv structural levels call
  refine ⟨G', Δ', ghost, frame, inv', growth, fun r returned => ?_⟩
  obtain ⟨tag', fitting', reading, independent, _⟩ := result r returned
  exact ⟨tag', reading, independent, .neutral (.const fitting fitting') .nil⟩

/-- The projection-prefix scenario varies only the constant head's class. Appending the same projection preserves that relation. -/
theorem constant_projection_tagVariantBT {W : World} {n levels tag tag' spine parent field}
    (fitting : W.ClassFits n tag) (fitting' : W.ClassFits n tag')
    (arguments : CElim.TagVariants W.ClassFits spine spine) :
    TagVariant W.ClassFits
      (.neutral (.const n levels tag) (spine ++ [.proj parent field]))
      (.neutral (.const n levels tag') (spine ++ [.proj parent field])) :=
  .neutral (.const fitting fitting') (arguments.append (.proj .nil))

end Kernel.Proof.Nbe
