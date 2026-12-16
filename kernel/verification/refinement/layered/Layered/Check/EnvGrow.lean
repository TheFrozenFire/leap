import Layered.Check.WorldPrefix
import Layered.Nbe.Physical.InitEngine

/-!
# An Environment That Gains Rows

Installing declarations adds rows to the environment and keeps its names. The world of an engine over
the grown environment extends the world of an engine over the earlier one, when the term arenas
extend, the known constants agree and native arithmetic authorization persists. A store's invariant
reads the environment only through its interned constant heads, which keep their classes, so it
carries over to the grown environment.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A store's invariant over an environment that gains rows: only the interned constant heads read the
environment. -/
theorem StoreInv.env_grow {W : World} {G : Ghost} {s : nbe.Store} {ev ev' : env.Environment}
    {t t' : term.Terms} {ctx ctx' : synthetic.Context} {rows rows' : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows')
    (hsub : ∀ n d, rows n = some d → rows' n = some d) : StoreInv W G s ev' :=
  h.transport h.clearable (fun _ _ h => h) rfl rfl (fun _ _ h => h) h.cache.scopes h.scopesValid h.scopesBound
    h.lastScopeValid (hnat := h.native) (hheadsEnv := fun hh => HeadsTableOK.env_grow hh hE hE' hsub)

/-! ### Environments with the same declarations -/

theorem unknown_constant_congr {ev ev' : env.Environment} (hn : ev'.names = ev.names) (n : U32) :
    env.Environment.unknown_constant ev' n = env.Environment.unknown_constant ev n := by
  simp only [env.Environment.unknown_constant, hn]

theorem resolve_name_map {ev ev' : env.Environment} (hm : ev'.name_map = ev.name_map) (ctx : synthetic.Context)
    (text : Str) : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  unfold synthetic.resolve
  simp only [env.Environment.impl.name_map, hm]

end Layered.Check
