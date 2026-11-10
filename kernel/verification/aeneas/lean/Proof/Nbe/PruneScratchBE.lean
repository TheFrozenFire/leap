import Proof.Nbe.PushSelectedValuesBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Preserving every occupied position preserves the corresponding list prefix. -/
theorem take_of_preserved {α : Type} {before after : List α}
    (h : ∀ (i : Nat) (x : α), before[i]? = some x → after[i]? = some x) : after.take before.length = before := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < before.length
  · have old := List.getElem?_eq_getElem hi
    simpa only [List.getElem?_take, hi, ite_true] using (h _ _ old).trans old.symm
  · simp [List.getElem?_take, hi, List.getElem?_eq_none (by omega : before.length ≤ i)]

/-- Rolling back scratch copies restores the entire source engine. -/
theorem frameValues_rollback {self en : nbe.Engine} {values : alloc.vec.Vec nbe.V}
    (shape : en = {self with s := en.s}) (growth : FrameValuesExtension self.s en.s)
    (call : alloc.vec.Vec.truncate alloc.alloc.Global en.s.frame_values
      (alloc.vec.Vec.len self.s.frame_values) = ok values) :
    {en with s := {en.s with frame_values := values}} = self := by
  have exactValues : values = self.s.frame_values := by
    apply alloc.vec.Vec.ext
    unfold alloc.vec.Vec.truncate at call
    cases Result.ok_injective call
    simpa using take_of_preserved growth.values
  rw [exactValues]
  conv_lhs => rw [shape, growth.shape]

/-- The pruning error path rolls back every temporary copied capture. -/
theorem prune_error_engine {names self env σ mask out error}
    (source : EnvRep (Rd.ofEngine names self) env σ)
    (call : nbe.Engine.prune self env mask = ok out) (failed : out.1 = .Err error) : out.2 = self := by
  unfold nbe.Engine.prune at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨result, en⟩, pushed, call⟩ := bind_eq_ok call
  obtain ⟨shape, extension, copied⟩ := push_values_spec source pushed
  cases result with
  | Err err =>
    obtain ⟨values, truncated, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact frameValues_rollback shape extension truncated
  | Ok success =>
    iterate 10 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨existing, _, call⟩ := bind_eq_ok call
    cases existing with
    | some f =>
      iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      cases failed
    | none =>
      iterate 7 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨probe, table⟩, _, call⟩ := bind_eq_ok call
      cases probe with
      | Found v =>
        iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        cases failed
      | Vacant slot =>
        iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        cases failed

end Kernel.Proof.Nbe
