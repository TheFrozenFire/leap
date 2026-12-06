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

private theorem cells_of_empty_tails {α : Type} {a b : verified_arena.Arena α}
    (ha : InMemoryArenaWF a) (hb : InMemoryArenaWF b) (base : b.base = a.base)
    (ta : a.tail.val = []) (tb : b.tail.val = []) : ∀ k, arenaCell b k = arenaCell a k :=
  congrFun (arenaCell_agree ha hb (by simp [arenaVals, base, ta, tb]))

/-- An empty-tailed fork stays at the same readable cells when the checked checkpoint
agrees with its entry mark or when the worker explicitly rewinds to that mark. -/
theorem worker_checkpoint_frame {a checked b : term.Terms} {base : Usize × Usize}
    (store : StoreOK a.u.levels a.scope) (levels : LevelArenaWF a.u.levels)
    (privateFork : a.scope.nodes.private = true ∧ a.scope.«meta».private = true ∧
      a.u.levels.private = true)
    (tails : a.scope.nodes.tail.val = [] ∧ a.scope.«meta».tail.val = [] ∧ a.u.levels.tail.val = [])
    (start : term.Terms.checkpoint a = Result.ok base) (growth : TermsPrivExt a checked)
    (branch : (b = checked ∧ term.Terms.checkpoint checked = Result.ok base) ∨
      term.Terms.rewind checked base = Result.ok b) :
    StoreOK b.u.levels b.scope ∧ LevelArenaWF b.u.levels ∧ InstOK b ∧
    b.scope.nodes.base = a.scope.nodes.base ∧ b.scope.«meta».base = a.scope.«meta».base ∧
    b.u.levels.base = a.u.levels.base ∧ b.scope.nodes.private = true ∧
    b.scope.«meta».private = true ∧ b.u.levels.private = true ∧
    b.scope.nodes.tail.val = [] ∧ b.scope.«meta».tail.val = [] ∧ b.u.levels.tail.val = [] ∧
    (∀ k, arenaCell b.scope.nodes k = arenaCell a.scope.nodes k) ∧
    (∀ k, arenaCell b.scope.«meta» k = arenaCell a.scope.«meta» k) ∧
    (∀ k, arenaCell b.u.levels k = arenaCell a.u.levels k) := by
  obtain ⟨hs, hl, hi, nb, mb, lb, np, mp, lp, -, -⟩ := growth
  have pn := np.trans privateFork.1
  have pm := mp.trans privateFork.2.1
  have pl := lp.trans privateFork.2.2
  rcases branch with ⟨rfl, stop⟩ | rewind
  · obtain ⟨sn, sl⟩ := terms_checkpoint_spec store.terms.nodesWF levels.mem start
    obtain ⟨en, el⟩ := terms_checkpoint_spec hs.terms.nodesWF hl.mem stop
    have tn := empty_tail_of_mark nb tails.1 (en.symm.trans sn)
    have tm := empty_tail_of_mark mb tails.2.1
      (hs.terms.len.trans ((en.symm.trans sn).trans store.terms.len.symm))
    have tl := empty_tail_of_mark lb tails.2.2 (el.symm.trans sl)
    exact ⟨hs, hl, hi, nb, mb, lb, pn, pm, pl, tn, tm, tl,
      cells_of_empty_tails store.terms.nodesWF hs.terms.nodesWF nb tails.1 tn,
      cells_of_empty_tails store.terms.metasWF hs.terms.metasWF mb tails.2.1 tm,
      cells_of_empty_tails levels.mem hl.mem lb tails.2.2 tl⟩
  · exact terms_rewind_private_at_base store levels tails start ⟨nb, mb, lb, pn, pm, pl⟩ hs rewind

/-- Both verdicts of signature validation return a fork with the same readable cells.
When validation allocates, the worker rewinds those allocations to its entry checkpoint. -/
theorem worker_signature_frame {a b : term.Terms} {ev ctx decl verdict}
    (store : StoreOK a.u.levels a.scope) (levels : LevelArenaWF a.u.levels) (inst : InstOK a)
    (privateFork : a.scope.nodes.private = true ∧ a.scope.«meta».private = true ∧
      a.u.levels.private = true)
    (tails : a.scope.nodes.tail.val = [] ∧ a.scope.«meta».tail.val = [] ∧ a.u.levels.tail.val = [])
    (run : parse.validate_worker_signature a ev ctx decl = Result.ok (verdict, b)) :
    StoreOK b.u.levels b.scope ∧ LevelArenaWF b.u.levels ∧ InstOK b ∧
    b.scope.nodes.base = a.scope.nodes.base ∧ b.scope.«meta».base = a.scope.«meta».base ∧
    b.u.levels.base = a.u.levels.base ∧ b.scope.nodes.private = true ∧
    b.scope.«meta».private = true ∧ b.u.levels.private = true ∧
    b.scope.nodes.tail.val = [] ∧ b.scope.«meta».tail.val = [] ∧ b.u.levels.tail.val = [] ∧
    (∀ k, arenaCell b.scope.nodes k = arenaCell a.scope.nodes k) ∧
    (∀ k, arenaCell b.scope.«meta» k = arenaCell a.scope.«meta» k) ∧
    (∀ k, arenaCell b.u.levels k = arenaCell a.u.levels k) := by
  obtain ⟨_, _, _, start, validate, stop, branch⟩ := worker_signature_calls run
  apply worker_checkpoint_frame store levels privateFork tails start
    (builtins_validate_priv_ext store levels inst validate)
  rcases branch with ⟨rfl, rfl⟩ | ⟨_, rewind⟩
  · exact .inl ⟨rfl, stop⟩
  · exact .inr rewind

end Layered.Check
