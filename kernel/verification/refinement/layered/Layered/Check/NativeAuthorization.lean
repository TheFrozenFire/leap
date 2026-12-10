import Layered.Check.GenerateInnerBasics
import Layered.Check.CheckSoundness
import Layered.Check.EnvOKSteps
import Layered.Check.NativeMatches

/-!
# Native Authorization Frames

Transport a verifier receipt through arena growth, name resolution and agreeing declaration tables.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

theorem authorizedMono : AuthorizedMono := by
  sorry

#print axioms authorizedMono

/-- Native authorization reads the environment only through its declarations and name tables. -/
theorem nativeMatch_env_congr {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context} {n : U32}
    (hd : ev'.decls = ev.decls) (hn : ev'.names = ev.names) (hm : ev'.name_map = ev.name_map)
    (hk : ev'.name_keys = ev.name_keys) : NativeMatch t ev' ctx n ↔ NativeMatch t ev ctx n := by
  sorry

theorem authorizedEnvCongr : AuthorizedEnvCongr := fun _ _ _ _ _ hd _ hn hm hk _ => nativeMatch_env_congr hd hn hm hk

#print axioms authorizedEnvCongr

end Layered.Check
