import Proof.Nbe.Contracts
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A helper's state stays inside its input prefix on success and Rust error. -/
def ScalarFootprintContract {α : Type} (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → Result (core.result.Result α nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self v out, f self v = ok out → ∀ G Δ a,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
    a.Below Δ.depth → G.UsableVal Δ v → ∀ n,
    StorePrefixInv W (Rd.ofEngine names self) → a.LocalPrefix W n →
    LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2)

/-- Sort inspection inherits reduction's footprint, including a failed sort test. -/
theorem sort_level_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs)) :
    ScalarFootprintContract W names (Proof.Core.sort_level (Proof.Core.body fs)) := by
  intro self v out call G Δ a inv read below usable n prefixes bounded
  dsimp only [Proof.Core.sort_level, Proof.Core.body] at call
  obtain ⟨⟨r, en⟩, reduced, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1, _⟩ :=
    whnf self v _ reduced G Δ a inv read below usable n prefixes bounded
  cases r with
  | Err err => cases Result.ok_injective call; exact ⟨foot, prefixes1⟩
  | Ok t =>
    obtain ⟨view, _, call⟩ := bind_eq_ok call
    obtain ⟨node, _, call⟩ := bind_eq_ok call
    cases node <;> dsimp only at call
    all_goals first
      | (cases Result.ok_injective call; exact ⟨foot, prefixes1⟩)
      | (obtain ⟨err, _, call⟩ := bind_eq_ok call
         cases Result.ok_injective call
         exact ⟨foot, prefixes1⟩)

end Kernel.Proof.Nbe
