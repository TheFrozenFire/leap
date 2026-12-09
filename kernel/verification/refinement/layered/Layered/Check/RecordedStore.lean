import Layered.Check.GenerateInnerOk

/-!
# The recorded store

`take_package_store` (`parse.rs`) reads the context, moves the package verdicts into a fresh store selected for it and records the receipts of the visible operations. From an entry whose receipts hold, the store it takes satisfies the store invariant in the static world of the recorded terms at the input's context.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `W` without native operations. -/
def worldWithoutNative (W : World) : World := { W with natOp := fun _ => none, authorized := fun _ => False }

theorem worldWithoutNative_extends (W : World) : WorldExtends (worldWithoutNative W) W :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, (fun _ _ h => by cases h),
    (fun _ h => h.elim)⟩

/-- A store satisfying the invariant in every world that authorizes its verdict map satisfies it, with its
map cleared, in any world. -/
theorem storeInv_of_guard {s : nbe.Store} {ev : env.Environment}
    (guard : ∀ W' ev', NativeOK W' ⟨s, ev'⟩ → StoreInv W' Ghost.init s ev') (W : World) :
    ∃ vs, StoreInv W Ghost.init { s with native := vs } ev := by
  obtain ⟨vs0, hent⟩ : ∃ vs0 : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global,
      vs0.contents.entries = [] := by
    have hspec := KernelModel.map_clear_spec s.native
    rw [show std.collections.hash.map.HashMap.clear s.native = Result.ok _ from rfl, WP.spec_ok] at hspec
    exact ⟨_, hspec⟩
  have h0 := guard (worldWithoutNative W) ev (fun _ _ _ _ _ hop => by cases hop)
  exact ⟨vs0, h0.mono_world_with_native (worldWithoutNative_extends W) (fun _ _ hm => by simp [hent] at hm)⟩

/-- The store `take_package_store` returns satisfies the store invariant at the input's context. -/
theorem take_package_store_inv (vf : VerifierFrame) {inp out : parse.Input} {store : nbe.Store}
    {rows : U32 → Option env.Decl}
    (hs : StoreOK inp.t.u.levels inp.t.scope) (hl : LevelArenaWF inp.t.u.levels) (hi : InstOK inp.t)
    (live : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (cached : CachedContextOK inp)
    (closed : DeclsClosed inp.t inp.env) (unpacked : inp.env.name_map.flat = none) (route : SpellingRouteTotal inp)
    (checks : HolderOK inp.t inp.env inp.package_verdicts.1 inp.package_verdicts.2)
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (h : parse.Input.take_package_store inp = Result.ok (store, out)) :
    inp.context.live = false ∧ EnvOK out.t inp.env inp.context rows ∧
      VerdictsOK out.t inp.env inp.context store.native ∧
      ∃ G, StoreInv (staticWorld out.t inp.env inp.context inp.context.known) G store inp.env := by
  sorry

/-- The declarations of a static world are its rows. -/
theorem staticWorld_decl_rows {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) (n : U32) :
    (staticWorld t ev ctx kn).decl n = (rows n).map declInfo := by
  sorry

/-- The static world at a captured context grows with the terms, the name tables and the rows. -/
theorem staticWorld_extends_grow {t0 t1 : term.Terms} {ev0 ev1 : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows0 rows1 : U32 → Option env.Decl}
    (hlive : ctx.live = false)
    (hE0 : EnvOK t0 ev0 ctx rows0) (hE1 : EnvOK t1 ev1 ctx rows1)
    (hxN : TermArenasExtend t0.scope t1.scope)
    (hxL : ArenaExtends t0.u.levels t1.u.levels)
    (hxNm : ArenaExtends ev0.names ev1.names)
    (hxK : ArenaExtends ev0.name_keys ev1.name_keys)
    (hSub : ∀ n d, rows0 n = some d → rows1 n = some d) :
    WorldExtends (staticWorld t0 ev0 ctx kn) (staticWorld t1 ev1 ctx kn) := by
  sorry

/-- An environment invariant at a captured context carries to a grown environment satisfying the live
invariant: a captured context resolves independently of the environment. -/
theorem EnvOK.nonlive_grow {t0 t1 : term.Terms} {ev0 ev1 : env.Environment} {ctx : synthetic.Context}
    {rows0 rows1 : U32 → Option env.Decl} (hlive : ctx.live = false) (hE0 : EnvOK t0 ev0 ctx rows0)
    (hE1 : EnvOK t1 ev1 synthetic.Context.LIVE rows1) (hxNm : ArenaExtends ev0.names ev1.names) :
    EnvOK t1 ev1 ctx rows1 :=
  { hE1 with
    reservedNamed := fun text n htx hres =>
      hxNm _ _ (hE0.reservedNamed text n htx (by rw [resolve_nonlive_env (ev := ev1) hlive]; exact hres)) }

/-- A store invariant at a captured context carries to a grown environment over the same terms. -/
theorem storeInv_static_grow {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows rows' : U32 → Option env.Decl} {G : Ghost} {s : nbe.Store} (hlive : ctx.live = false)
    (hE : EnvOK t ev ctx rows) (hE' : EnvOK t ev' ctx rows') (hxNm : ArenaExtends ev.names ev'.names)
    (hxK : ArenaExtends ev.name_keys ev'.name_keys) (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hv : VerdictsOK t ev ctx s.native) (h : StoreInv (staticWorld t ev ctx ctx.known) G s ev) :
    StoreInv (staticWorld t ev' ctx ctx.known) G s ev' := by
  sorry

end Layered.Check
