import Proof.Nbe.PrefixContracts
import Proof.Nbe.TypingBodies

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Sort inspection inherits weak-head reduction's prefix guarantee on success and Rust errors. -/
theorem sort_level_prefix_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions)
    (whnf : ValuePrefixContract W names (Proof.Core.whnf fs)) :
    LevelPrefixContract W names (Proof.Core.sort_level (Proof.Core.body fs)) := by
  intro self v out call G Δ a inv read below usable memos n prefixes bounded
  dsimp only [Proof.Core.sort_level, Proof.Core.body] at call
  obtain ⟨⟨r, en⟩, reduced, call⟩ := bind_eq_ok call
  obtain ⟨⟨foot, prefixes1, _⟩, memos1⟩ :=
    whnf self v _ reduced G Δ a inv read below usable memos n prefixes bounded
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes1, memos1, fun _ _ => trivial⟩
  | Ok t =>
    obtain ⟨view, _, call⟩ := bind_eq_ok call
    obtain ⟨node, _, call⟩ := bind_eq_ok call
    cases node <;> dsimp only at call
    all_goals first
      | (cases Result.ok_injective call
         exact ⟨foot, prefixes1, memos1, fun _ _ => trivial⟩)
      | (obtain ⟨err, _, call⟩ := bind_eq_ok call
         cases Result.ok_injective call
         exact ⟨foot, prefixes1, memos1, fun _ _ => trivial⟩)

end Kernel.Proof.Nbe
