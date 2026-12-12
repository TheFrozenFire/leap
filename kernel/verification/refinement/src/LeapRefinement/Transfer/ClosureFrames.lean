module

public import Kernel.Funs
public import LeapRefinement.Fixpoint

public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Leap.Host.Transfer

set_option linter.dupNamespace false in
/-- The parameter predicate returns the same captured store and parameter slice. -/
theorem inductive.params_within.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut_capture_eq
    {c c' : inductive.params_within.closure.closure} {arg : U32} {r : Bool}
    (run : inductive.params_within.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
      c arg = ok (r, c')) : c' = c := by
  unfold Kernel.inductive.params_within.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut at run
  cases c
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  rfl

end Leap.Host.Transfer
