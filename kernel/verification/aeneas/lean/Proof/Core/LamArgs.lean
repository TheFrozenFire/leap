import Proof.Core.Specs

namespace Proof.CoreExample

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The argument-peeling entry point inherits the loop's contract. -/
theorem lamArgs_body (fs : Core.Functions) (ih : CoreSpec fs) :
    LamArgsSpec (Core.body fs) := by
  intro self env args i lenv body out h
  exact ih.1 args self env i lenv body out h

end Proof.CoreExample
