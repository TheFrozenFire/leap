import Layered.Session.BlockPhys
import Layered.Session.MapKeep
import Layered.Check.RecursorDeclarations

/-!
# The physical frame of `add_typed`, step by step

`inductive::add_typed` (`inductive.rs:518-557`) reads the block's signatures without writing the input, interns
the parameters' universe levels (`block_header`) and runs `check_block` on the result. Each step keeps the frame of
`TypedFrame` on every outcome.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- Interning universe levels is a step of the frame. -/
theorem LevelSteps.typed (hArc : ArcGetMutLaw) {inp : parse.Input} {t' : term.Terms} (h : LevelSteps inp.t t') :
    TypedFrame { inp with t := t' } inp :=
  TypedFrame.ofTerms fun hok hlw hinst hmap => by
    obtain ⟨hsc, hok', hlw', hinst', hxL⟩ := h.ok hok hlw hinst
    exact ⟨hok', hlw', hinst', by rw [hsc]; exact ArenaExtends.refl _, by rw [hsc]; exact ArenaExtends.refl _, hxL,
      (show t'.u.map.base.flat = inp.t.u.map.base.flat from LevelSteps.mapKeep hArc h).trans hmap⟩

/-- `block_header` (`inductive.rs:493-507`) interns the parameters' levels, or refuses an empty block untouched. -/
theorem block_header_typed (hArc : ArcGetMutLaw) {s s' : parse.Input} {inds : Slice inductive.Ind}
    {r : core.result.Result inductive.BlockHeader (error_ast.Error error.Diagnostic)}
    (h : inductive.block_header s inds = Result.ok (r, s')) : TypedFrame s' s := by
  unfold inductive.block_header at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact TypedFrame.refl _
  · unwind h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact LevelSteps.typed hArc (terms_param_levels_steps ‹_›)

/-- The loop of `add_typed` over the block's types: the signatures are read without writing the input, and the
input reaches `check_block` through `block_header`. -/
theorem add_typed_loop_typed (hArc : ArcGetMutLaw)
    (hCB : ∀ (s out : parse.Input) inds ctors hd r,
      inductive.check_block s inds ctors hd .Generated = Result.ok (r, out) → TypedFrame out s)
    (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32) :
    ∀ iter inds ctors res, inductive.add_typed_loop0 iter input i names inds ctors = Result.ok res →
      TypedFrame res.2 input := by
  partial_induct inductive.add_typed_loop0
  intro loop ih iter inds ctors res hl
  rcases res with ⟨r, out⟩
  have bh : ∀ {s s' : parse.Input} {inds : Slice inductive.Ind}
      {r : core.result.Result inductive.BlockHeader (error_ast.Error error.Diagnostic)},
      inductive.block_header s inds = Result.ok (r, s') → TypedFrame s' s := block_header_typed hArc
  unwind hl
  all_goals first
    | exact ih _ _ _ _ hl
    | exact (bh ‹_›).trans (hCB _ _ _ _ _ _ hl)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hl); exact TypedFrame.refl _)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hl); exact bh ‹_›)

/-- `add_typed` keeps the frame on every outcome, given that `check_block` does. -/
theorem add_typed_typed (hArc : ArcGetMutLaw)
    (hCB : ∀ (s out : parse.Input) inds ctors hd r,
      inductive.check_block s inds ctors hd .Generated = Result.ok (r, out) → TypedFrame out s)
    {inp out : parse.Input} {blk : declaration.InductiveBlock}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.add_typed inp blk = Result.ok (r, out)) : TypedFrame out inp := by
  unfold inductive.add_typed at h
  unwind h
  exact add_typed_loop_typed hArc hCB _ _ _ _ _ _ (r, out) h

end Layered.Session
