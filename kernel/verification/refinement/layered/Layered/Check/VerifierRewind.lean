import Layered.Check.TermsPrivExt
import Layered.Check.Transaction

/-! A rewind to the verifier's checkpoint truncates the tails of all three arenas. -/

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

private theorem storage_rewind_keeps_base {s post : scope_backend.Storage} {n : Usize}
    (nb : s.nodes.base.len.val ≤ n.val) (mb : s.«meta».base.len.val ≤ n.val)
    (call : scope_backend.Storage.rewind s n = Result.ok (true, post)) :
    KeepsBase s.nodes post.nodes ∧ KeepsBase s.«meta» post.«meta» := by
  sorry

/-- At or above each arena's base length rewind preserves the base and privacy of that arena. -/
theorem terms_rewind_keeps_bases {t out : term.Terms} {mark : Usize × Usize}
    (hn : t.scope.base.len.val ≤ mark.1.val) (hm : t.scope.«meta».base.len.val ≤ mark.1.val)
    (hl : t.u.levels.base.len.val ≤ mark.2.val) (call : term.Terms.rewind t mark = Result.ok out) :
    out.scope.base = t.scope.base ∧ out.scope.private = t.scope.private ∧
    out.scope.«meta».private = t.scope.«meta».private ∧
    out.u.levels.base = t.u.levels.base ∧ out.u.levels.private = t.u.levels.private := by
  sorry

/-- Rewinding an extended verifier store to its entry checkpoint restores values and keeps every fork field. -/
theorem verifier_rewind_frame (arc : ArcBaseGetMutLaw) {entry built out : term.Terms} {mark : Usize × Usize}
    (store : StoreOK entry.u.levels entry.scope) (levels : LevelArenaWF entry.u.levels)
    (checkpoint : term.Terms.checkpoint entry = Result.ok mark) (ext : TermsPrivExt entry built)
    (call : term.Terms.rewind built mark = Result.ok out) :
    StoreOK out.u.levels out.scope ∧ LevelArenaWF out.u.levels ∧ InstOK out ∧
    arenaVals out.scope = arenaVals entry.scope ∧
    TermArenasEq out.scope entry.scope ∧ arenaVals out.u.levels = arenaVals entry.u.levels ∧
    out.scope.base = entry.scope.base ∧ out.scope.private = entry.scope.private ∧
    out.scope.«meta».private = entry.scope.«meta».private ∧
    out.u.levels.base = entry.u.levels.base ∧ out.u.levels.private = entry.u.levels.private := by
  sorry

end Layered.Check
