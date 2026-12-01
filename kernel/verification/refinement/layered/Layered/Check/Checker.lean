import Layered.Check.CheckTyped

/-!
# The Term-Level Checker (`check.rs`: `Checker`)

`Checker::with_safety` opens a fresh local context in a store and builds an engine over it;
from `StoreInv` this establishes `Inv` in a root frame with no opened locals. `Checker::infer_sort`
infers a term's type and reads its sort: on success the term infers, in every frame of the
checker's scope, to a type whose weak head is a sort. Exporting that level into the term arena
changes only the engine's terms.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical Leap.EndStatement Leap.Refinement.Levels

namespace Layered.Check

/-- `Checker::with_safety` (`check.rs:160-177`): from `StoreInv`, the checker's engine satisfies
`Inv` in a root frame at depth `0` with the checker's parameters and safety, no opened locals, and
keeps `StoreInv`. -/
theorem checker_with_safety_inv {W : World} {G : Ghost} {t : term.Terms}
    {env1 : env.Environment} {context : synthetic.Context} {store : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (hstore : StoreInv W G store env1)
    (h : check.Checker.with_safety t env1 context store params unsafe_ = ok ck)
    (hw : WorldMatches W ck.en) :
    ∃ G' Δ, Inv W G' Δ ck.en ∧ StoreInv W G' ck.en.s env1 ∧ FrameCurrent Δ G'.locals ∧
      Δ.depth = 0 ∧ Δ.params = params.val ∧ Δ.unsafe_ = unsafe_ ∧ Δ.partial_ = false ∧
      Δ.locals = (fun _ => none) ∧ ck.gadgets = none := by
  unfold check.Checker.with_safety at h
  obtain ⟨store1, hnlc, h⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hinv1, hctx1, _⟩ := store_new_local_context_inv hstore hnlc
  obtain ⟨G', hinv, hsinv', hGloc, hctxEq, _⟩ := engine_new_of_store_inv hinv1 hnew hw
  have hlocNone : G.locals en.s.context.val = (fun _ => none) := by
    funext i
    exact hstore.localsContextBound en.s.context.val i (by rw [hctxEq]; omega)
  exact ⟨G', _, hinv, hsinv', fun _ => by rw [hGloc], rfl, rfl, rfl, rfl, hlocNone, rfl⟩

/-- `Engine::export_level` (`nbe.rs`) writes only the engine's terms. -/
theorem export_level_frame :
    ∀ (self : nbe.Engine) (l : U32) (out : U32 × nbe.Engine),
      nbe.Engine.export_level self l = ok out → ∃ t', out.2 = { self with t := t' } := by
  partial_induct nbe.Engine.export_level
  intro loop ih self l out h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  obtain ⟨u, _, h⟩ := bind_eq_ok h
  cases u with
  | Zero =>
    obtain ⟨⟨i1, t⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨t, rfl⟩
  | Param _ =>
    obtain ⟨⟨i1, t⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨t, rfl⟩
  | Succ a =>
    obtain ⟨⟨i1, self1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1⟩ := ih _ _ _ h1
    obtain ⟨⟨i2, t⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨t, ?_⟩
    simp only at ht1
    rw [ht1]
  | Max a b =>
    obtain ⟨⟨i1, self1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1⟩ := ih _ _ _ h1
    obtain ⟨⟨i2, self2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨t2, ht2⟩ := ih _ _ _ h2
    obtain ⟨⟨i3, t⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨t, ?_⟩
    simp only at ht1 ht2
    rw [ht2, ht1]
  | IMax a b =>
    obtain ⟨⟨i1, self1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1⟩ := ih _ _ _ h1
    obtain ⟨⟨i2, self2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨t2, ht2⟩ := ih _ _ _ h2
    obtain ⟨⟨i3, t⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨t, ?_⟩
    simp only at ht1 ht2
    rw [ht2, ht1]

/-- `Checker::infer_sort` (`check.rs:326-337`): a successful call certifies that `e` infers, in
every frame of the checker's scope, to a type whose weak head is a sort; the checker's engine
afterwards is a post-state of `Inv` except for its terms. -/
theorem infer_sort_sound (W : World) (hPinD2 : PinD2StringFallback W)
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv W G Δ ck.en)
    (h : check.Checker.infer_sort ck e true = ok (.Ok l, ck')) :
    ∃ G' en1 t', EnginePost W G Δ ck.en en1 G' ∧ ck' = { ck with en := { en1 with t := t' } } ∧
      ∃ τ u, ∀ Δ', ScopeFrame G'.locals Δ Δ' →
        Derives W Δ' (.infer .full CEnv.empty e τ) ∧ Derives W Δ' (.whnf τ (.sort u)) := by
  have hInfer : InferSpec W nbe.Engine.infer := engine_infer_sound W hPinD2
  have hSL : SortLevelSpec W nbe.Engine.sort_level := engine_sort_level_sound W hPinD2
  have hroot : EnvRep (EngineRd ck.en) nbe.ROOT CEnv.empty := envRep_root_id hinv.cache.substRoots
  have hrootA : (G.handles.env nbe.ROOT).Allows Δ := by
    rw [hinv.cache.substRootsOrigin.1]; trivial
  unfold check.Checker.infer_sort at h
  obtain ⟨⟨r, en⟩, hit, h⟩ := bind_eq_ok h
  unfold nbe.Engine.infer_term at hit
  obtain ⟨⟨ri, eni⟩, hinf, hit⟩ := bind_eq_ok hit
  obtain ⟨G1, hp1, hinfOut⟩ := hInfer hinv hroot CEnv.Below.root hrootA hinf
  cases ri with
  | Err _ =>
    obtain ⟨_, rfl⟩ := verdict_err hit
    cases Result.ok_injective h
  | Ok val =>
    obtain ⟨rfl, rfl⟩ := verdict_ok hit
    obtain ⟨τ, hvR, hvSc, hvUs, hvEv⟩ := hinfOut
    have hvEv' : ScopedEvidence W G1 (evalOrigin W Δ G.handles nbe.ROOT e) Δ.scope
        (.infer .full CEnv.empty e τ) := hvEv
    have heA : (evalOrigin W Δ G.handles nbe.ROOT e).Allows Δ := evalOrigin_allows_of_env hrootA
    obtain ⟨⟨r1, en1⟩, hlos, h⟩ := bind_eq_ok h
    unfold nbe.Engine.level_of_sort at hlos
    obtain ⟨⟨rs, ens⟩, hsl, hlos⟩ := bind_eq_ok hlos
    obtain ⟨G2, hp2, hslOut⟩ := hSL hp1.inv hvR (hvSc _ CEnv.Below.root) (hvUs Δ heA) hsl
    obtain ⟨r2, hme, h⟩ := bind_eq_ok h
    cases rs with
    | Err _ =>
      obtain ⟨_, rfl⟩ := verdict_err hlos
      unfold core.result.Result.map_err at hme
      obtain ⟨_, _, hme⟩ := bind_eq_ok hme
      cases Result.ok_injective hme
      cases Result.ok_injective h
    | Ok lv =>
      obtain ⟨rfl, rfl⟩ := verdict_ok hlos
      unfold core.result.Result.map_err at hme
      cases Result.ok_injective hme
      obtain ⟨⟨i, e1⟩, hex, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨t', ht'⟩ := export_level_frame _ _ _ hex
      simp only at ht'
      obtain ⟨u, _, hwh⟩ := hslOut
      refine ⟨G2, en1, t', hp1.trans hp2, by rw [ht'], τ, u, fun Δ' hf => ⟨?_, ?_⟩⟩
      · exact replay_mono (fun c i l h => hp2.ghost.locals c i l h)
          (ScopedEvidence.replay hp1.inv.frame.scopeEntry hvEv' heA) Δ' hf
      · exact Evidence.replay hwh (hvUs Δ heA) Δ' hf

#print axioms checker_with_safety_inv
#print axioms infer_sort_sound

end Layered.Check
