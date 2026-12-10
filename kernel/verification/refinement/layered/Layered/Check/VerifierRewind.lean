import Layered.Check.TermsPrivExt
import Layered.Check.Transaction

/-! A rewind to the verifier's checkpoint truncates the tails of the term arenas and the levels. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

private def KeepsBase {α : Type} (a b : verified_arena.Arena α) : Prop :=
  b.base = a.base ∧ b.private = a.private

private theorem truncate_keeps_base {α : Type} {a b : verified_arena.Arena α} {n : Usize}
    (bound : a.base.len.val ≤ n.val) (call : verified_arena.Arena.truncate a n = Result.ok (true, b)) :
    KeepsBase a b := by
  unfold verified_arena.Arena.truncate at call
  simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok] at call
  rw [ite_eq_left (show n ≥ a.base.len from bound)] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl⟩

private theorem drain_keeps_base {α : Type} {a b : verified_arena.Arena α} {n : Usize} {rem}
    (bound : a.base.len.val ≤ n.val) (call : verified_arena.Arena.drain_from a n = Result.ok (some rem, b)) :
    KeepsBase a b := by
  unfold verified_arena.Arena.drain_from at call
  simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok] at call
  rw [ite_eq_left (show n ≥ a.base.len from bound)] at call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨rfl, rfl⟩

/-- Rewinding an extended verifier store to its entry checkpoint restores the entry's cells and keeps
every fork field. -/
theorem verifier_rewind_frame (arc : ArcBaseGetMutLaw) {entry built out : term.Terms} {cp : term.TermsCheckpoint}
    (store : StoreOK entry.u.levels entry.scope) (levels : LevelArenaWF entry.u.levels)
    (inst : InstOK entry) (checkpoint : term.Terms.checkpoint entry = Result.ok cp) (ext : TermsPrivExt entry built)
    (call : term.Terms.rewind built cp = Result.ok out) :
    StoreOK out.u.levels out.scope ∧ LevelArenaWF out.u.levels ∧ InstOK out ∧
    TermArenasEq out.scope entry.scope ∧ arenaVals out.u.levels = arenaVals entry.u.levels ∧
    StorageForkKeep entry.scope out.scope ∧ ArenaForkKeep entry.u.levels out.u.levels := by
  sorry

end Layered.Check
