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
  intro ctx t t' ev ev' rs rs' n _ _ hE hE' hxN hxL hrs _ hkeep _ hxK hget h
  refine NativeMatch.mono hxN hxL (IndexExtends.of_extends hxK) (IndexExtends.of_extends (hkeep hE.namesWF).2)
    (resolve_keep hget _) (fun m d hd => ?_) h
  have hr := hE.table.map m
  rw [hd] at hr
  rw [hE'.table.map m, hrs m d (Result.ok_injective hr).symm]

#print axioms authorizedMono

/-- Native authorization reads the environment only through its declarations and name tables. -/
theorem nativeMatch_env_congr {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context} {n : U32}
    (hd : ev'.decls = ev.decls) (hn : ev'.names = ev.names) (hm : ev'.name_map = ev.name_map)
    (hk : ev'.name_keys = ev.name_keys) : NativeMatch t ev' ctx n ↔ NativeMatch t ev ctx n := by
  have hget : ∀ q, nameGet ev' q = nameGet ev q := fun q => by unfold nameGet; rw [hm]
  have hK : IndexExtends ev.name_keys ev'.name_keys := by rw [hk]; exact IndexExtends.refl _
  have hK' : IndexExtends ev'.name_keys ev.name_keys := by rw [hk]; exact IndexExtends.refl _
  have hM : IndexExtends ev.names ev'.names := by rw [hn]; exact IndexExtends.refl _
  have hM' : IndexExtends ev'.names ev.names := by rw [hn]; exact IndexExtends.refl _
  constructor
  · exact NativeMatch.mono (TermArenasExtend.refl _) (ArenaExtends.refl _) hK' hM'
      (fun text m h => (resolve_congr hget ctx text).symm.trans h) (fun m d h => by rw [← hd]; exact h)
  · exact NativeMatch.mono (TermArenasExtend.refl _) (ArenaExtends.refl _) hK hM
      (fun text m h => (resolve_congr hget ctx text).trans h) (fun m d h => by rw [hd]; exact h)
theorem authorizedEnvCongr : AuthorizedEnvCongr := fun _ _ _ _ _ hd _ hn hm hk _ => nativeMatch_env_congr hd hn hm hk

#print axioms authorizedEnvCongr

end Layered.Check
