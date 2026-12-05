import Layered.Check.QuotientDeclare
import Layered.Nbe.Physical.InitEngine

/-! The default verifier engine starts in an empty frame in a world with native authorization disabled. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

def natFree (W : World) : World := { W with authorized := fun _ => False }

theorem KnownResolutions.knownOK {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    (h : KnownResolutions ev ctx kn) : KnownOK ev ctx kn := by
  intro o s mem
  simp only [knownSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h 0 _ _ rfl rfl
  · exact h 1 _ _ rfl rfl
  · exact h 2 _ _ rfl rfl
  · exact h 3 _ _ rfl rfl
  · exact h 4 _ _ rfl rfl
  · exact h 5 _ _ rfl rfl
  · exact h 6 _ _ rfl rfl
  · exact h 7 _ _ rfl rfl
  · exact h 8 _ _ rfl rfl
  · exact h 9 _ _ rfl rfl
  · exact h 10 _ _ rfl rfl
  · exact h 11 _ _ rfl rfl

theorem verifier_engine_inv {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {hb : U64} {depth : U32} {en₀ : nbe.Engine} {rows : U32 → Option env.Decl}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (_inst : InstOK t)
    (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = ok kn)
    (resolutions : KnownResolutions ev ctx kn)
    (call : nbe.Engine.without_native t ev ctx hb depth = ok en₀) :
    ∃ G Δ, Inv (natFree (engineWorld en₀)) G Δ en₀ ∧ Δ.params = [] ∧
      Δ.unsafe_ = false ∧ Δ.partial_ = false ∧ Δ.locals = (fun _ => none) ∧
      StoreInv (natFree (engineWorld en₀)) G en₀.s ev ∧ FrameCurrent Δ G.locals ∧
      Δ.depth = 0 ∧ Δ.context = 0 ∧ Δ.scope = en₀.scope.val ∧ en₀.d = 0#u32 := by
  unfold nbe.Engine.without_native at call
  obtain ⟨s, defaultStore, call⟩ := bind_eq_ok call
  obtain ⟨en, created, call⟩ := bind_eq_ok call
  obtain ⟨budget, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨ht, he, hc, hk, nodes, metas, _⟩ := engine_new_fields created
  have sameKnown := Result.ok_injective (hk.symm.trans known)
  have w : WorldMatches (natFree (engineWorld en)) en :=
    engineWorld_matches_with_authorization (ht ▸ store) (ht ▸ levels)
      (fun k x h => by simp [nodes] at h) (fun k x h => by simp [metas] at h)
      (ht ▸ he ▸ hc ▸ envOK) (he ▸ hc ▸ sameKnown ▸ resolutions.knownOK) _ (fun _ h => False.elim h)
  obtain ⟨G, Δ, inv, sinv, frame, zeroDepth, zeroContext, params, scope, safe, total, locals, zeroD⟩ :=
    engine_new_default_inv defaultStore created w
  refine ⟨G, Δ, ?_, params, safe, total, locals, sinv, frame, zeroDepth, zeroContext, scope, zeroD⟩
  exact { inv with
    world := inv.world.of_same_static rfl rfl rfl rfl rfl rfl
    frame := { inv.frame with }
    extra := { inv.extra with } }

end Layered.Check
