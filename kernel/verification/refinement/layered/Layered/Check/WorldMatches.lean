import Layered.Check.StringSchema
import Layered.Check.WorldMeta

/-!
# The Engine World Matches Its Engine

An engine whose term store is well formed, whose packed and extra overlays agree with the store,
whose declaration metadata classifies as its environment does, and whose environment and known
constants satisfy `EnvOK` and `KnownOK` matches `engineWorld en`.
The `hNat` premise supplies safe rows for the zero and successor named by an authorized operation.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem engineWorld_matches_with_authorization {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hok : StoreOK en.t.u.levels en.t.scope) (hlw : LevelArenaWF en.t.u.levels)
    (hnb : NodeOverlayOK en) (hdm : DeclMetaClassAgrees en.decl_meta en.env)
    (hE : EnvOK en.t en.env en.context rows) (hK : KnownOK en.env en.context en.known)
    (authorization : U32 → Prop)
    (hNat : ∀ (n : U32), authorization n →
      (∀ z, (engineWorld en).known.nat_zero = some z →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_zero z) ∧
      (∀ s, (engineWorld en).known.nat_succ = some s →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_succ s)) :
    WorldMatches { engineWorld en with authorized := authorization } en := by
  sorry

theorem engineWorld_matches {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hok : StoreOK en.t.u.levels en.t.scope) (hlw : LevelArenaWF en.t.u.levels)
    (hnb : NodeOverlayOK en) (hdm : DeclMetaClassAgrees en.decl_meta en.env)
    (hE : EnvOK en.t en.env en.context rows) (hK : KnownOK en.env en.context en.known)
    (hNat : ∀ (n : U32), (engineWorld en).authorized n →
      (∀ z, (engineWorld en).known.nat_zero = some z →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_zero z) ∧
      (∀ s, (engineWorld en).known.nat_succ = some s →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_succ s)) :
    WorldMatches (engineWorld en) en :=
  engineWorld_matches_with_authorization hok hlw hnb hdm hE hK _ hNat

#print axioms engineWorld_matches

/-- `Engine::new` (`nbe.rs`) takes its declaration metadata from the environment's checking cache, which
agrees with the declaration map on every class when the rows are the environment's. -/
theorem engine_new_declMetaClass {t : term.Terms} {frozen : Option term.Frozen} {ev : env.Environment}
    {ctx : synthetic.Context} {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine} {rows : U32 → Option env.Decl} (hrows : EnvRows ev rows)
    (hnew : nbe.Engine.new t frozen ev ctx s params unsafe_ partial_ = Result.ok en) :
    DeclMetaClassAgrees en.decl_meta en.env := by
  sorry

end Layered.Check
