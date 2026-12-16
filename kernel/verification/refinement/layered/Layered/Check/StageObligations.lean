import Layered.Check.KnownResolutions
import Layered.Check.StageTrack
import Layered.Check.HolderTransport

/-!
# Stage obligations at a captured context

A stage of an inductive block captures the context, selects its store and starts a checker there. At a capture from an input whose cache is clean, the captured context is not live, so its known constants are the ones it recorded, which resolve as the context does; a spelling it resolves names a present row, so the reserved `Nat` constructors are safe rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem known_new_nonlive {ev : env.Environment} {ctx : synthetic.Context} (hl : ctx.live = false) :
    nbe.Known.new ev ctx = Result.ok ctx.known := by
  simp [nbe.Known.new, synthetic.known, hl]

/-- Fixed spelling resolutions of a checker agree with the view it captured. -/
def SpellingAgrees (inp : parse.Input) (ctx : synthetic.Context) : Prop :=
  ∀ text, SpellingText text → synthetic.resolve inp.env ctx text = parse.views.Input.spelling inp text

theorem spellings_val : synthetic.SPELLINGS.val = spellingStrings.map toStr := by
  unfold synthetic.SPELLINGS spellingStrings
  simp [Aeneas.Std.Array.make]

theorem rowsKept_refl (ev : env.Environment) : RowsKept ev ev := fun _ d h => ⟨d, h, RowKept.refl d⟩

end Layered.Check
