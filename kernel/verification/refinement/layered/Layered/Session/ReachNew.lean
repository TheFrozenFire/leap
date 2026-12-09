import Layered.Session.Alloc
import Layered.Check.EntryPhysNew
import Layered.Check.NameBuilderVerdicts
import Layered.Check.Transaction
import LeapRefinement.Session.Queries

/-!
# A fresh input

`Input::new` (`parse.rs:378-430`) returns a drained input: nothing is queued, the declaration map is empty, and the views are idle.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Fixpoint
open Layered.Check Layered.Nbe Layered.Nbe.Physical

namespace Layered.Session

variable {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner} {inp : parse.Input}

/-- The returned input is drained and declares nothing. -/
theorem input_new_drained (hnew : parse.Input.new threads = Result.ok inp) :
    drained inp ∧ ∀ k, lookupDeclInMap inp.env.decls k = Result.ok none := by
  have hrows := (env_new_invariants (t := inp.t) (input_new_env hnew)).1.table
  refine ⟨?_, fun k => hrows.map k⟩
  unfold parse.Input.new at hnew
  iterate 18 obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  exact ⟨rfl, rfl, rfl⟩

end Layered.Session
