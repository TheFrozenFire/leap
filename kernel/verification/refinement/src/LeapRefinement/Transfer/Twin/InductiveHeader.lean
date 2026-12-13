module

public import LeapRefinement.Transfer.Twin.TermLevels

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms

namespace Leap.Host.Transfer

/-- Intern the parameter levels and return the updated term store. -/
theorem term.Terms.param_levels_src {self : term.Terms} {ps : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : alloc.vec.Vec U32 × term.Terms}
    (levels : ArenaWF self.u.levels)
    (levelMap : ∀ fm, self.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.param_levels self ps).eval
      (Twin.Body.Kernel.term.Terms.param_levels self ps).entry q = .ok (out, rest)) :
    self.param_levels ps = .ok out := by
  rw [Twin.Body.Kernel.term.Terms.param_levels.eq_body] at run
  rw [term.Terms.param_levels.eq_def]
  obtain ⟨⟨_, _⟩, _, params, run⟩ := body_bind_ok run
  rw [term.Universes.param_levels_src levels levelMap legal params, bind_ok]
  exact (body_lift_ok run).1

/-- A legal twin run computes the inductive block header and returns the same updated input. -/
theorem inductive.block_header_src {s out : parse.Input} {inds : Slice inductive.Ind}
    {r : core.result.Result inductive.BlockHeader (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (levels : ArenaWF s.t.u.levels)
    (levelMap : ∀ fm, s.t.u.map.base.deref.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.block_header s inds).eval
      (Twin.Body.Kernel.inductive.block_header s inds).entry q = .ok ((r, out), rest)) :
    inductive.block_header s inds = .ok (r, out) := by
  rw [Twin.Body.Kernel.inductive.block_header.eq_body] at run
  rw [inductive.block_header.eq_def]
  obtain ⟨empty, checked, run⟩ := body_bind_lift_ok run
  rw [checked, bind_ok]
  by_cases noFormers : empty = true
  · rw [ite_eq_left noFormers]
    exact (body_lift_ok ((body_dite_pos noFormers).symm.trans run)).1
  rw [ite_eq_right noFormers]
  replace run := (body_dite_neg noFormers).symm.trans run
  iterate 3
    obtain ⟨_, pureStep, run⟩ := body_bind_lift_ok run
    rw [pureStep, bind_ok]
  obtain ⟨first, index, run⟩ := body_bind_lift_ok run
  rw [index, bind_ok]
  obtain ⟨again, secondIndex, run⟩ := body_bind_lift_ok run
  have same := Result.ok_injective (secondIndex.symm.trans index)
  subst again
  rw [bind_ok]
  obtain ⟨_, cloned, run⟩ := body_bind_lift_ok run
  rw [cloned, bind_ok]
  dsimp only
  obtain ⟨⟨_, _⟩, _, params, run⟩ := body_bind_ok run
  rw [term.Terms.param_levels_src levels levelMap legal params, bind_ok]
  exact (body_lift_ok run).1

end Leap.Host.Transfer
