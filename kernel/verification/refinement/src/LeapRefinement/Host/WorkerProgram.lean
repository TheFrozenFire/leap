module

public import LeapRefinement.Host.Generated
public import LeapRefinement.Host.Generated.Bodies.L037_0
public import LeapRefinement.Host.Runtime

/-! Entry code for the two closures submitted to the checking pool: the derived core of the
captured closure's `call_once`. -/

@[expose] public section

namespace Leap.Host.Occurrence

open Leap.Host.Generated

noncomputable def workerEntryCode {A : ABI} (capture : WorkerClosure) :
    EntryCode (Entry.work (A := A) capture) :=
  match capture with
  | .cursor c => ⟨_, Body.Kernel.parse.Input.dispatch_batch.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool.call_once c (), id⟩
  | .shared c => ⟨_, Body.Kernel.parse.Input.dispatch_batch.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool.call_once c (), id⟩

end Leap.Host.Occurrence
