import Layered.Check.KnownResolutions
import Layered.Check.QuotientDeclare
import Layered.Nbe.Physical.InitEngine
import Layered.Check.WorldIn

/-! The default verifier engine starts in an empty frame in a world with native authorization disabled. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem verifier_engine_inv {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {hb : U64} {depth : U32} {en₀ : nbe.Engine} {rows : U32 → Option env.Decl}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (_inst : InstOK t)
    (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = Result.ok kn)
    (resolutions : KnownResolutions ev ctx kn)
    (call : nbe.Engine.without_native t ev ctx hb depth = Result.ok en₀) :
    ∃ G Δ, Inv (natFree (engineWorld en₀)) G Δ en₀ ∧ Δ.params = [] ∧
      Δ.unsafe_ = false ∧ Δ.partial_ = false ∧ Δ.locals = (fun _ => none) ∧
      StoreInv (natFree (engineWorld en₀)) G en₀.s ev ∧ FrameCurrent Δ G.locals ∧
      Δ.depth = 0 ∧ Δ.context = 0 ∧ Δ.scope = en₀.scope.val ∧ en₀.d = 0#u32 := by
  sorry

end Layered.Check
