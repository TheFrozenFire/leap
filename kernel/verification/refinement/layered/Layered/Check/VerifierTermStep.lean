import Layered.Check.TermStep
import Layered.Check.VerifierEngine

/-! Term writes by the native verifier extend its world with native authorization disabled. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem verifier_term_step {en : nbe.Engine} {t : term.Terms} {rows : U32 → Option env.Decl} {G Δ}
    (inv : Inv (natFree (engineWorld en)) G Δ en)
    (store : StoreOK en.t.u.levels en.t.scope) (levels : LevelArenaWF en.t.u.levels)
    (envOK : EnvOK en.t en.env en.context rows) (known : KnownOK en.env en.context en.known)
    (nodes : NodeOverlayOK en) (metas : MetaOverlayOK en)
    (store' : StoreOK t.u.levels t.scope) (levels' : LevelArenaWF t.u.levels)
    (growN : ArenaExtends en.t.scope.nodes t.scope.nodes)
    (growL : ArenaExtends en.t.u.levels t.u.levels) (metas' : MetaOverlayOK { en with t := t }) :
    Inv (natFree (engineWorld { en with t := t })) G Δ { en with t := t } ∧
      WorldExtends (natFree (engineWorld en)) (natFree (engineWorld { en with t := t })) := by
  let en' : nbe.Engine := { en with t := t }
  have grow : WorldExtends (engineWorld en) (engineWorld en') :=
    engineWorld_extends growN growL rfl rfl (fun n run =>
      NativeMatch.mono growN growL (IndexExtends.refl _) (IndexExtends.refl _)
        (fun _ _ h => h) (fun _ _ h => h) run)
  have ext : WorldExtends (natFree (engineWorld en)) (natFree (engineWorld en')) :=
    { grow with authorized := fun _ h => False.elim h }
  have world : WorldMatches (natFree (engineWorld en')) en' :=
    engineWorld_matches_with_authorization (en := en') store' levels' (fun k x h => growN _ _ (nodes k x h)) metas'
      (envOK.grow growN levels.mem levels'.mem growL) known _ (fun _ h => False.elim h)
  have prefixMatch := engineWorld_matches_prefix_with_authorization (M := en) (F := en')
    _ _ world store levels nodes metas envOK growN growL rfl rfl rfl ext
  exact ⟨Inv.withLocals (inv.mono_world ext (fun _ _ h => h) prefixMatch) t en.locals en.local_binders []
    (by simp) world, ext⟩

end Layered.Check
