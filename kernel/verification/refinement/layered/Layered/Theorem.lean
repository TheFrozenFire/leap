import Layered.Stateful.KernelSound

/-!
# The kernel soundness theorem

For every build `b` compiled from the extracted kernel and run on a host that obeys the host premises:
- `b` has a run that accepts a well-typed definition and a run that refuses an ill-typed one (`NonVacuous`);
- every transcript a run of `b` shows is sound (`SoundTranscript`): what it accepted on each input is realized by
  a well-formed, consistent environment that answers its inspections and queries as the transcript says.

The public interface is `LeapRefinement.Statement.KernelAPI`, the notions are in `LeapRefinement.Statement.Soundness`
and `LeapRefinement.Statement.Reading`, and `Runs` is in `LeapRefinement.Statement.Runs`. The proof is assembled in
`Layered.Stateful.KernelSound`.
-/

namespace Leap.Statement

open Leap.EndStatement

theorem kernel_sound (b : BuildIdentity) (host : ExtractionAndHostPremises b) :
    NonVacuous (Runs b) ∧ ∀ (tr : Transcript), Runs b tr → SoundTranscript tr :=
  Layered.Stateful.kernel_sound_assembled b host

end Leap.Statement
