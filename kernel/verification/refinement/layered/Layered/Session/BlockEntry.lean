import Layered.Session.Inputs

/-!
# The entry of a returned inductive block

`BlockEntry b A` collects the binders of `BlockCalls` up to and including the evaluation of
`add_typed`, together with the ten antecedents that hold of them: a reachable prefix ending in the
returned declaration, the input lookups before and after, the journal entry and its coupling and
reachability, an unfailed transaction, and the declaration, identical-redeclaration and inner runs.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Layered.Check Layered.Nbe Layered.Nbe.Physical

namespace Layered.Session

/-- The binders of a returned fresh inductive declaration and the antecedents of `BlockCalls`. -/
structure BlockEntry (fullInd : Bool) (b : BuildIdentity) (A : Call → Prop) where
  p : RustPrefix
  iid : InputId
  blk : declaration.InductiveBlock
  pre : HostState
  post : HostState
  obs : HostObs (.declare iid (.Inductive blk))
  res : CallReturn (.declare iid (.Inductive blk))
  inp : parse.Input
  inp' : parse.Input
  ij : InputJournal
  d : ReachData
  reachable : Reachable b A (p ++ [⟨.declare iid (.Inductive blk), pre, res, post, obs⟩])
  before : pre.inputs iid = some inp
  after : post.inputs iid = some inp'
  journaled : (journal p).inputs iid = some ij
  coupled : InputCoupled p (pre.activeOwnerIds iid) ij inp
  reach : InputReach fullInd p ij inp d
  unfailed : inp.transaction_failed = false
  declare : declaration.Input.declare inp (.Inductive blk) = Result.ok (res, inp')
  fresh : declaration.identical.Input.identical_redeclaration inp (.Inductive blk) = Result.ok (.Ok false)
  inner : ∃ temp, Kernel.«inductive».add_typed inp blk = Result.ok (res, temp)

namespace BlockEntry

variable {fullInd : Bool} {b : BuildIdentity} {A : Call → Prop} (e : BlockEntry fullInd b A)

/-- The cut before the block. -/
noncomputable def old : Cut U32 := v (e.ij.H.appendSubmitted e.ij.Q)

/-- The block's record. -/
noncomputable def q : SubmittedRecord :=
  blockRecord e.iid e.p.length e.blk e.inp e.inp'
    ⟨e.obs.installedDelta, e.obs.removedKeys, captureArenas e.inp'⟩

end BlockEntry

end Layered.Session
