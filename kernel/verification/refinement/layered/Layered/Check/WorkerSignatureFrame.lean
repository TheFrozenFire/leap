import Layered.Check.BuiltinsValidateFrame
import Layered.Check.WorkerCalls
import Layered.Check.Transaction

/-! # Signature validation on a worker's private fork -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.EndStatement Layered.Terms

namespace Layered.Check

private theorem empty_tail_of_mark {α : Type} {a b : verified_arena.Arena α}
    (base : b.base = a.base) (tail : a.tail.val = []) (len : arenaLen b = arenaLen a) :
    b.tail.val = [] := by
  simpa [arenaLen, base, tail] using len

private theorem cells_of_empty_tails {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (ha : InMemoryArenaWF a) (hb : InMemoryArenaWF b) (base : b.base = a.base)
    (ta : a.tail.val = []) (tb : b.tail.val = []) : ∀ k, arenaCell b k = arenaCell a k := by
  sorry

/-- An empty-tailed fork stays at the same readable cells when the checked checkpoint
agrees with its entry mark or when the worker explicitly rewinds to that mark. -/
theorem worker_checkpoint_frame {a checked b : term.Terms} {base : Usize × Usize}
    (store : StoreOK a.u.levels a.scope) (levels : LevelArenaWF a.u.levels)
    (privateFork : a.scope.private = true ∧ a.u.levels.private = true)
    (tails : a.scope.tail.val = [] ∧ a.u.levels.tail.val = [])
    (start : term.Terms.checkpoint a = Result.ok base) (growth : TermsPrivExt a checked)
    (branch : (b = checked ∧ term.Terms.checkpoint checked = Result.ok base) ∨
      term.Terms.rewind checked base = Result.ok b) :
    StoreOK b.u.levels b.scope ∧ LevelArenaWF b.u.levels ∧ InstOK b ∧
    b.scope.base = a.scope.base ∧ b.u.levels.base = a.u.levels.base ∧ b.scope.private = true ∧
    b.u.levels.private = true ∧
    b.scope.tail.val = [] ∧ b.u.levels.tail.val = [] ∧
    (∀ k, termCell b.scope k = termCell a.scope k) ∧
    (∀ k, arenaCell b.u.levels k = arenaCell a.u.levels k) := by
  sorry

/-- Both verdicts of signature validation return a fork with the same readable cells.
When validation allocates, the worker rewinds those allocations to its entry checkpoint. -/
theorem worker_signature_frame {a b : term.Terms} {ev ctx decl verdict}
    (store : StoreOK a.u.levels a.scope) (levels : LevelArenaWF a.u.levels) (inst : InstOK a)
    (privateFork : a.scope.private = true ∧ a.u.levels.private = true)
    (tails : a.scope.tail.val = [] ∧ a.u.levels.tail.val = [])
    (run : parse.validate_worker_signature a ev ctx decl = Result.ok (verdict, b)) :
    StoreOK b.u.levels b.scope ∧ LevelArenaWF b.u.levels ∧ InstOK b ∧
    b.scope.base = a.scope.base ∧ b.u.levels.base = a.u.levels.base ∧ b.scope.private = true ∧
    b.u.levels.private = true ∧
    b.scope.tail.val = [] ∧ b.u.levels.tail.val = [] ∧
    (∀ k, termCell b.scope k = termCell a.scope k) ∧
    (∀ k, arenaCell b.u.levels k = arenaCell a.u.levels k) := by
  sorry

end Layered.Check
