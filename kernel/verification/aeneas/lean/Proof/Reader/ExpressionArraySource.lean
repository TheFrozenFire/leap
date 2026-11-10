import Proof.Reader.FieldSource
import Proof.Reader.JsonArrays
import Proof.Reader.TableUpdates

open Aeneas Aeneas.Std Result WP Proof.Fixpoint
namespace Kernel.Proof.Reader
open Spec
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- A decoded export index retains its exact mathematical JSON number. -/
def JsonIndexReads (index : ingest.Index) (source : RecordJson) : Prop :=
  ∃ number, source.nat = some number ∧ IndexValue index number

/-- Successful constant-universe scanning preserves source order and resolves the name field. Error exits carry an actual error. -/
def ExpressionArraySource (fields : List (String × RecordJson)) (sources : List RecordJson) :
    Sum (ingest.Index × Slice ingest.Index)
      (Sum (core.result.Result ingest.ExprRecord error_ast.Error)
        (core.result.Result ingest.ExprRecord error_ast.Error)) → Prop
  | .inl (nm, args) =>
      (∃ number, (RecordJson.object fields).num "name" = some number ∧ IndexValue nm number) ∧
      List.Forall₂ JsonIndexReads args.val sources
  | .inr (.inl result) | .inr (.inr result) => ∃ error, result = .Err error

/-- The generated expression scanner retains every universe argument in its original array order. -/
theorem expression_loop_source (value : json.Value) : ∀ iter args out fields prefixSources restSources,
    ingest.expression_loop iter value args = ok out →
    JsonValueReads value (.object fields) → ElementsRead iter restSources →
    List.Forall₂ JsonIndexReads args.val prefixSources →
    ExpressionArraySource fields (prefixSources ++ restSources) out := by
  partial_induct ingest.expression_loop
  intro loop ih iter args out fields prefixSources restSources called reading remaining prefixRead
  dsimp! only at called
  obtain ⟨⟨item, next⟩, stepped, called⟩ := bind_eq_ok called
  have step := elements_next_reads remaining
  rw [stepped, spec_ok] at step
  cases restSources with
  | nil =>
    cases item with
    | some child => exact step.2.elim
    | none =>
      obtain ⟨result, looked, called⟩ := bind_eq_ok called
      cases result with
      | Err error =>
        cases Result.ok_injective called
        exact ⟨error, rfl⟩
      | Ok nm =>
        obtain ⟨slice, converted, called⟩ := bind_eq_ok called
        cases Result.ok_injective called
        obtain ⟨number, sourceAt, nameRead⟩ := index_field_source reading
          (source_key_reads (key := "name") (by rw [U32.max_eq]; decide)) looked
        refine ⟨⟨number, sourceAt, nameRead⟩, ?_⟩
        have same : slice.val = args.val := by
          simp only [core.convert.IntoFrom.into, alloc.vec.FromBoxSliceVec.from] at converted
          cases Result.ok_injective converted
          rfl
        simpa only [same, List.append_nil] using prefixRead
  | cons source rest =>
    cases item with
    | none => exact step.2.elim
    | some child =>
      obtain ⟨result, decoded, called⟩ := bind_eq_ok called
      cases result with
      | Err error =>
        cases Result.ok_injective called
        exact ⟨error, rfl⟩
      | Ok index =>
        obtain ⟨nextArgs, pushed, called⟩ := bind_eq_ok called
        obtain ⟨number, natural, indexRead⟩ := index_reads step.2 decoded
        have nextRead : List.Forall₂ JsonIndexReads nextArgs.val (prefixSources ++ [source]) := by
          rw [Levels.vec_push_val pushed]
          exact List.rel_append prefixRead (.cons ⟨number, natural, indexRead⟩ .nil)
        have result := ih next nextArgs out fields (prefixSources ++ [source]) rest called reading step.1 nextRead
        simpa only [List.append_assoc, List.singleton_append] using result

end
end Kernel.Proof.Reader
