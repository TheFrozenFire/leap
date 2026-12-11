module

public import LeapRefinement.Host.Accessors

/-! Transfers for the `verified_interner` sources. `Interner::get` looks in the `tail` map first and, on a
miss, reads through the `base` arena into the `Map` page store; its premise is the `FlatMapOK`-shaped
`hfm` that `Accessors.mapGet_…` takes, which is vacuous for never-flat maps. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Interner::get` at the `Univ`/`U32` instantiation on a cursor of legal
replies gives the source equation: the `tail` hash-map lookup, and on a miss the `base` deref and one
`Map::get`. -/
theorem verified_interner.Interner.get_src
    {self : verified_interner.Interner level_ast.Univ U32} {key : level_ast.Univ}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_11
        self key).eval
      (Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_11
        self key).entry q = ok (r, rest)) :
    verified_interner.Interner.get level_ast.Univ.Insts.CoreHashHash level_ast.Univ.Insts.CoreCmpEq
      level_ast.Univ.Insts.Leap_kernelStorageStableHash level_ast.Univ.Insts.CoreCloneClone
      PairUnivU32.Insts.Leap_kernelStoragePageRecord self key = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.verified_interner.Interner.get.i3107731869.LeapRefinement.Host.Twin.Bodies.L000_11 at h
  unfold verified_interner.Interner.get
  obtain ⟨o, ho, h⟩ := body_bind_lift_ok h
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
    have hm' : alloc.sync.Arc.deref self.base = m := Result.ok_injective hm
    subst hm'
    rw [hm, bind_ok]
    exact mapGet_Univ_U32_Blanket_PairUnivU32 hfm hq h
  | some val => exact (body_lift_ok h).1

end Leap.Host.Transfer
