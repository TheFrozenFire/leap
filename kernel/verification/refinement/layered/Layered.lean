import Layered.Builtins.Validate
import Layered.Nbe.NbeSoundness
import Layered.Nbe.Sound.DerivesSound
import Layered.Nbe.Sound.NatOpEquations
import Layered.Nbe.Sound.WorldAgreesWitness
import Layered.Check.CheckSoundness
import Layered.Check.Ctors
import Layered.Check.EnvOps
import Layered.Check.FamAxBridge
import Layered.Check.InductiveClosed
import Layered.Check.InductiveSoundness
import Layered.Check.NativeFrame
import Layered.Check.RecursorRule
import Layered.Check.ReserveNames
import Layered.Check.Stage1Bridge
import Layered.Check.TypeFormers

/-!
# Layered Verification Root Target

Imports every soundness entrypoint and proof leaf under `Layered.*` so that `lake build Layered`
builds the entire layered kernel verification library in one target.
-/
