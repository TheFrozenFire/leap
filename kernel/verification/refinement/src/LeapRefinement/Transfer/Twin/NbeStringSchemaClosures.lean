module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.NbeStringSchema

/-! Transfers for the `nbe.string_schema` closure rows (the 50 `matches_schema.closure_*` /
`supported.closure*` rows). Most are pure delegations: the twin body is a single application of another
twin, so the proof is the callee's transfer with the premises on the projection the closure is defeq to. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors

namespace Leap.Host.Transfer

/-- Pure delegation: `closure_2.closure.closure` is defeq to `Syntax` (= `term.Terms`) and its body is
`Syntax.zero`, so this is `Syntax.zero_src` applied to the run. -/
theorem nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {c : nbe.string_schema.matches_schema.closure_2.closure.closure} {tupled_args : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  exact nbe.string_schema.Syntax.zero_src hw hq h

end Leap.Host.Transfer
