module

public import LeapRefinement.Host.Boundary
public meta import LeapRefinement.Host.ReadCheck
public meta import LeapRefinement.Host.Refused

/-!
# Control of the arm-equation gate

An arm equation that lifts a source calling a stand-in must fail `refuse_in_arms`.
-/

noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Generated

namespace Leap.EndStatement.Controls

/-- An arm equation lifting a capacity read whole. -/
def liftedRead (v : alloc.vec.Vec Std.U32) : ArmEquation :=
  ⟨Std.Usize, 0#usize, alloc.vec.Vec.capacity alloc.alloc.Global v,
    Implementation.lift (σ := signature) (call := sourceCall) (alloc.vec.Vec.capacity alloc.alloc.Global v)⟩

fails_closed "a lifted arm reaches the refused symbol"
refuse_in_arms [alloc.vec.Vec.capacity] at liftedRead

end Leap.EndStatement.Controls
