import Layered.Session.Reach

/-!
# The milestone-two input: returned inductive blocks

`BlockCalls` states what a returned fresh inductive declaration on a ready input provides: the physical core and frames of the returned input, its unchanged queue state, and on success the exact fresh rows, the cut's well-formedness and closure with the new record, the live environment invariant, and on a safe block the block arm at its record.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Layered.Check Layered.Nbe Layered.Nbe.Physical

namespace Layered.Session

/-- The record of a returned inductive declaration. -/
noncomputable def blockRecord (i idx : Nat) (blk : declaration.InductiveBlock) (before after : parse.Input)
    (delta : RowDelta) : SubmittedRecord :=
  let decl := declaration.Declaration.Inductive blk
  ⟨i, ⟨idx, decl, captureArenas before, submittedPrimaryNames decl, declSubmittedSafe decl⟩,
    { delta with postArenas := captureArenas after }⟩

def BlockCalls (fullInd : Bool) (b : BuildIdentity) (A : Call → Prop) : Prop :=
  ∀ p iid blk pre post obs res inp inp' ij d,
    let decl := declaration.Declaration.Inductive blk
    let event : CallEvent := ⟨.declare iid decl, pre, res, post, obs⟩
    let delta : RowDelta := ⟨obs.installedDelta, obs.removedKeys, captureArenas inp'⟩
    let q := blockRecord iid p.length blk inp inp' delta
    let old := v (ij.H.appendSubmitted ij.Q)
    Reachable b A (p ++ [event]) → pre.inputs iid = some inp → post.inputs iid = some inp' →
    (journal p).inputs iid = some ij → InputCoupled p (pre.activeOwnerIds iid) ij inp →
    InputReach fullInd p ij inp d → inp.transaction_failed = false →
    declaration.Input.declare inp decl = Result.ok (res, inp') →
    declaration.identical.Input.identical_redeclaration inp decl = Result.ok (.Ok false) →
    (∃ temp, Kernel.«inductive».add_typed inp blk = Result.ok (res, temp)) →
    ∃ rows', InputCore inp' rows' d.frames.length ∧ TermsPrefix inp.t inp'.t ∧
      NamesPrefix inp.env inp'.env ∧ MapKeeps inp inp' ∧
      EnvJournaled inp'.env (d.frames.reverse.map (·.e0)) ∧
      (∀ s ∈ d.frames, DepUndoOK inp' s) ∧ inp'.transaction = inp.transaction ∧
      inp'.jobs = inp.jobs ∧ inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
      inp'.stores = inp.stores ∧ inp'.base_verdicts = inp.base_verdicts ∧
      inp.generations.val ≤ inp'.generations.val ∧ CachedContextOK inp' ∧
      (inp'.context = inp.context ∨ inp.generations.val < inp'.context.generation.val) ∧
      inp'.defer_submit = inp.defer_submit ∧
      match res with
      | .Err _ => inp'.transaction_failed = true
      | .Ok () => inp'.transaction_failed = false ∧
          (∀ x ∈ delta.rows, lookupDeclInMap inp.env.decls x.1 = Result.ok none) ∧
          ExactFreshRows (captureArenas inp) (preInputFingerprint inp) decl delta ∧
          CutWF index (old.snoc (qv q)) ∧ RowsClosed index (old.snoc (qv q)) ∧
          EnvOK inp'.t inp'.env synthetic.Context.LIVE rows' ∧ EntryPhys inp' ∧ LiteralAdmission inp' ∧
          (∀ W' ev', NativeOK W' ⟨inp'.checks, ev'⟩ → StoreInv W' Ghost.init inp'.checks ev') ∧
          HolderOK inp'.t inp'.env inp'.package_verdicts.1 inp'.package_verdicts.2 ∧
          ((qv q).submittedSafe = true → BlockArm index fullInd old (qv q))

end Layered.Session
