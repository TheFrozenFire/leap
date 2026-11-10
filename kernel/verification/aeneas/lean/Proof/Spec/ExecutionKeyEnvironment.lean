import Proof.Spec.ExecutionSupport

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

/-- Environment pruning retains the evaluation and local-identity tables while allocating
or reusing its selected capture. -/
private theorem prune_support_tables {names self env capture mask out}
    (source : EnvRep (Rd.ofEngine names self) env capture)
    (call : nbe.Engine.prune self env mask = ok out) :
    (out.2.s.eval, out.2.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  unfold nbe.Engine.prune at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨result, en⟩, pushed, call⟩ := bind_eq_ok call
  obtain ⟨shape, extension, copied⟩ := push_values_spec source pushed
  have unchanged := congrArg (fun store => (store.eval, store.local_ids)) extension.shape
  cases result with
  | Err err =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact unchanged
  | Ok success =>
    iterate 10 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨existing, _, call⟩ := bind_eq_ok call
    cases existing with
    | some frame =>
      iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact unchanged
    | none =>
      iterate 7 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨probe, table⟩, _, call⟩ := bind_eq_ok call
      cases probe with
      | Found value =>
        iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact unchanged
      | Vacant slot =>
        iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact unchanged

/-- Key normalization changes capture storage and its interning tables while
preserving all evaluation and local-identity entries registered by earlier checks. -/
theorem keyEnv_support_tables {names self env capture term out}
    (source : EnvRep (Rd.ofEngine names self) env capture)
    (call : nbe.Engine.key_env self env term = ok out) :
    (out.2.s.eval, out.2.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  unfold nbe.Engine.key_env at call
  repeat' first
    | split at call
    | exact prune_support_tables source call
    | (cases Result.ok_injective call; rfl)
    | obtain ⟨_, _, call⟩ := bind_eq_ok call

end Kernel.Proof.ModelConstruction
