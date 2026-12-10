module

public import LeapRefinement.Host.Generated.Bodies
public import LeapRefinement.Host.Runtime

/-! Entry code for work submitted to the checking pool: the derived core of `Work::run`. -/

@[expose] public section

namespace Leap.Host.Occurrence

open Leap.Host.Generated

noncomputable def workerEntryCode {A : ABI} (work : Kernel.parse.Work) : EntryCode (Entry.work (A := A) work) :=
  ⟨_, Body.Kernel.parse.Work.run work, id⟩

end Leap.Host.Occurrence
