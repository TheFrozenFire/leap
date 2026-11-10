import Proof.Nbe.Contracts
import Proof.Nbe.MemoPrefixDefs
import Proof.Fixpoint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 256
set_option synthInstance.maxSize 10000000

private def memoContainers (s : nbe.Store) := (s.types, s.infer, s.checked, s.vals)

private theorem push_frame_values_loop_memos (frame : nbe.Frame) :
    ∀ s bits out, nbe.Engine.push_frame_values_loop s frame bits = ok out →
      memoContainers out = memoContainers s := by
  partial_induct nbe.Engine.push_frame_values_loop
  intro rec ih s bits out call
  dsimp only at call
  split at call
  · iterate 11 obtain ⟨_, _, call⟩ := bind_eq_ok call
    have unchanged := ih _ _ out call
    exact unchanged
  · cases Result.ok_injective call
    rfl

private theorem push_frame_values_memos {self frame bits out}
    (call : nbe.Engine.push_frame_values self frame bits = ok out) :
    memoContainers out.s = memoContainers self.s := by
  unfold nbe.Engine.push_frame_values at call
  obtain ⟨store, pushed, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact push_frame_values_loop_memos frame _ _ _ pushed

private theorem push_values_loop_memos (self : nbe.Engine) :
    ∀ t e s v v1 i k b i1 i2 o b1 b2 i3 m m1 node base out,
      nbe.Engine.push_values_loop self t e s v v1 i k b i1 i2 o b1 b2 i3 m m1 node base = ok out →
      memoContainers (match out with | .inl en => en.s | .inr (_, store) => store) =
        memoContainers s := by
  partial_induct nbe.Engine.push_values_loop
  intro rec ih t e s v v1 i k b i1 i2 o b1 b2 i3 m m1 node base out call
  dsimp only at call
  obtain ⟨phase, selected, call⟩ := bind_eq_ok call
  have phaseMemos : match phase with
      | .inl en => memoContainers en.s = memoContainers s
      | .inr (.inr (_, store)) => memoContainers store = memoContainers s
      | .inr (.inl (_, _, store, _)) => memoContainers store = memoContainers s := by
    split at selected
    · split at selected
      · obtain ⟨_, _, selected⟩ := bind_eq_ok selected
        obtain ⟨_, _, selected⟩ := bind_eq_ok selected
        obtain ⟨_, _, selected⟩ := bind_eq_ok selected
        obtain ⟨_, _, selected⟩ := bind_eq_ok selected
        obtain ⟨_, _, selected⟩ := bind_eq_ok selected
        split at selected
        · obtain ⟨_, _, selected⟩ := bind_eq_ok selected
          cases Result.ok_injective selected
          rfl
        · obtain ⟨en, pushed, selected⟩ := bind_eq_ok selected
          cases Result.ok_injective selected
          exact push_frame_values_memos pushed
      · obtain ⟨_, _, selected⟩ := bind_eq_ok selected
        obtain ⟨_, _, selected⟩ := bind_eq_ok selected
        obtain ⟨⟨values, bits⟩, _, selected⟩ := bind_eq_ok selected
        obtain ⟨_, _, selected⟩ := bind_eq_ok selected
        obtain ⟨_, _, selected⟩ := bind_eq_ok selected
        obtain ⟨_, _, selected⟩ := bind_eq_ok selected
        cases Result.ok_injective selected
        rfl
    · cases Result.ok_injective selected
      rfl
  cases phase with
  | inl en => cases Result.ok_injective call; exact phaseMemos
  | inr phase =>
    cases phase with
    | inr err => cases Result.ok_injective call; exact phaseMemos
    | inl next =>
      rcases next with ⟨t, e, s, v, v1, i, k, b, i1, i2, o, b1, b2, i3, m, m1, node, base⟩
      exact (ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ out call).trans phaseMemos

private theorem push_values_memos {self env mask out}
    (call : nbe.Engine.push_values self env mask = ok out) :
    memoContainers out.2.s = memoContainers self.s := by
  unfold nbe.Engine.push_values at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨phase, pushed, call⟩ := bind_eq_ok call
    have unchanged := push_values_loop_memos self _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pushed
    cases phase <;> cases Result.ok_injective call <;> exact unchanged

private theorem prune_memos {self env mask out}
    (call : nbe.Engine.prune self env mask = ok out) :
    memoContainers out.2.s = memoContainers self.s := by
  unfold nbe.Engine.prune at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨result, en⟩, pushed, call⟩ := bind_eq_ok call
  have unchanged := push_values_memos pushed
  cases result with
  | Err err =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact unchanged
  | Ok unit =>
    iterate 10 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨existing, _, call⟩ := bind_eq_ok call
    cases existing with
    | some f =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact unchanged
    | none =>
      iterate 7 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨probe, table⟩, _, call⟩ := bind_eq_ok call
      cases probe with
      | Found v =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact unchanged
      | Vacant slot =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact unchanged

/-- Environment normalization retains the containers used by every prefix-certified memo. -/
theorem key_env_memo_containers {self env e out}
    (call : nbe.Engine.key_env self env e = ok out) :
    out.2.s.types = self.s.types ∧ out.2.s.infer = self.s.infer ∧
      out.2.s.checked = self.s.checked ∧ out.2.s.vals = self.s.vals := by
  have unchanged : memoContainers out.2.s = memoContainers self.s := by
    unfold nbe.Engine.key_env at call
    repeat' first
      | split at call
      | exact prune_memos call
      | (cases Result.ok_injective call; rfl)
      | obtain ⟨_, _, call⟩ := bind_eq_ok call
  exact ⟨congrArg (fun x => x.1) unchanged, congrArg (fun x => x.2.1) unchanged,
    congrArg (fun x => x.2.2.1) unchanged, congrArg (fun x => x.2.2.2) unchanged⟩

/-- Normalizing an inference key transports all existing memo-prefix certificates. -/
theorem MemoPrefixes.key_env {W names self env e out}
    (memos : MemoPrefixes W (Rd.ofEngine names self))
    (call : nbe.Engine.key_env self env e = ok out)
    (growth : StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names out.2)) :
    MemoPrefixes W (Rd.ofEngine names out.2) := by
  obtain ⟨types, infer, checked, vals⟩ := key_env_memo_containers call
  exact memos.transfer growth (.of_eq types infer checked vals)

end Kernel.Proof.Nbe
