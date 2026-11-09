import Proof.Inductive.CheckerWorldMatching
import Proof.Reader.CheckerReadiness

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- An installed matching world and canonical reader names establish the structural handoff for every checker created from that snapshot. -/
theorem WorldMatches.checkerWorldReady {W names engine}
    (matching : WorldMatches W names engine)
    (coherent : Reader.NamesCoherent engine.env) (rendered : Reader.NamesRendered engine.env)
    (store : nbe.Store) (parameters : alloc.vec.Vec U32) :
    Reader.CheckerWorldReady names engine.t engine.env store parameters := by
  obtain ⟨world, stored, checkers⟩ := Inductive.checker_world_ready_of_matching
    matching.toStructuralWorldMatches matching.syntaxStored coherent rendered
  exact ⟨world, stored, fun checker created => checkers store parameters checker created⟩

end Kernel.Proof.Nbe
