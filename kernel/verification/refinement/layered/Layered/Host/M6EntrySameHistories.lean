import Layered.Stateful.DagHost
import LeapRefinement.Host.EntrySameHistories
import LeapRefinement.Host.SameCores

/-! Agreement at the pinned M6 entry points that query Arc counts or compare image pointers. -/

namespace Layered.Stateful

open Aeneas Aeneas.Std Leap.EndStatement Leap.Host Leap.Host.Occurrence

/-- The pinned bootstrap writer and its expanded twin admit the same histories. -/
theorem m6WriteBootstrap_sameHistories {iid : InputId} {path : String}
    {sections : List (U32 × Model.Digest)} {tc : Model.Digest}
    (args : ArgsM6 (.writeBootstrap iid path sections tc)) :
    Body.SameHistories (m6EntryCode (.writeBootstrap iid path sections tc) args).body
      ((Twin.Body.Kernel.snapshot.write_bootstrap args.down.1 (pathOfString path)
        (abiSections sections args.down.2.down) (abiDigest tc)).expand Twin.fineOp) := by
  change Body.SameHistories
    (Generated.Body.Kernel.snapshot.write_bootstrap args.down.1 (pathOfString path)
      (abiSections sections args.down.2.down) (abiDigest tc)) _
  same_histories

/-- The pinned freeze entry and its expanded twin admit the same histories. -/
theorem m6Freeze_sameHistories {iid : InputId} (args : ArgsM6 (.freeze iid)) :
    Body.SameHistories (m6EntryCode (.freeze iid) args).body
      ((Twin.Body.Kernel.snapshot.thaw.freeze args.down).expand Twin.fineOp) := by
  change Body.SameHistories (Generated.Body.Kernel.snapshot.thaw.freeze args.down) _
  same_histories

end Layered.Stateful
