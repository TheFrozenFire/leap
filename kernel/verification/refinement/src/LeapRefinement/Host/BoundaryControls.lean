module

public import LeapRefinement.Host.Boundary
public meta import LeapRefinement.Host.ReadCheck
public meta import LeapRefinement.Host.Refused

/-!
# Control of the arm-equation gate

An arm equation that lifts a source calling a stand-in, or that pairs a derived core with a recovery proved outside the walked recovery modules, must fail `refuse_in_arms`.
-/

noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

namespace Leap.EndStatement.Controls

/-- An arm equation lifting a capacity read whole. -/
def liftedRead (v : alloc.vec.Vec Std.U32) : ArmEquation :=
  ⟨Std.Usize, 0#usize, alloc.vec.Vec.capacity alloc.alloc.Global v,
    Implementation.lift (σ := signature) (call := sourceCall) (alloc.vec.Vec.capacity alloc.alloc.Global v)⟩

fails_closed "a lifted arm reaches the refused symbol"
refuse_in_arms [alloc.vec.Vec.capacity] at liftedRead

/-- The derived core's recovery, restated outside the walked recovery modules. -/
theorem newRecovers (threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner) :
    type_of% (Leap.Host.Generated.Body.Kernel.parse.Input.new.recovers threads) :=
  Leap.Host.Generated.Body.Kernel.parse.Input.new.recovers threads

/-- An arm equation pairing the derived core with the restated recovery. -/
def restatedRecovery (threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner)
    (inp : Kernel.parse.Input) : ArmEquation :=
  ⟨_, inp, Kernel.parse.Input.new threads,
    (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.new threads) (newRecovers threads)).implementation⟩

fails_closed "is not Leap.Host.Generated.Body.Kernel.parse.Input.new's from a walked recovery module"
refuse_in_arms [alloc.vec.Vec.capacity] at restatedRecovery

end Leap.EndStatement.Controls
