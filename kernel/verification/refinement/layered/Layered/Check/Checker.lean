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
every frame of the checker's scope that the source term's origin allows, to a type whose weak head
is a sort; the checker's engine afterwards is a post-state of `Inv` except for its terms. -/
theorem infer_sort_sound (W : World) (hPinD2 : PinD2StringFallback W)
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv W G Δ ck.en)
    (h : check.Checker.infer_sort ck e true = ok (.Ok l, ck')) :
    ∃ G' en1 t', EnginePost W G Δ ck.en en1 G' ∧ ck' = { ck with en := { en1 with t := t' } } ∧
      ∃ τ u, ∀ Δ', OFrame G'.locals Δ (evalOrigin W Δ G.handles nbe.ROOT e) Δ' →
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
      · exact ScopedEvidence.oreplay hp1.inv.frame.scopeEntry hvEv' (.refl _)
          (fun c i l h => hp2.ghost.locals c i l h) Δ' hf
      · exact Evidence.oreplay hwh hvUs (fun _ _ _ h => h) Δ' hf

private theorem le_sum_of_mem' : ∀ {l : List Nat} {c : Nat}, c ∈ l → c ≤ l.sum
  | x :: xs, c, hc => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · have := le_sum_of_mem' hc; omega

/-- Some local context has no materialized locals: each materialized local is backed by its own
store slot, whose head records its context. -/
theorem Inv.exists_fresh_context {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) : ∃ c, ∀ lid, G.locals c lid = none := by
  let ctxs := en.s.locals.val.map (fun info =>
    match G.handles.val info.head with
    | .dependent c => c
    | .independent => 0)
  refine ⟨ctxs.sum + 1, fun lid => ?_⟩
  cases h : G.locals (ctxs.sum + 1) lid with
  | none => rfl
  | some l =>
    obtain ⟨_, info, _, hget, _, _, _, _, hhd⟩ := hinv.extra.localsBacked _ lid l h
    change en.s.locals.val[lid]? = some info at hget
    have hmem : ctxs.sum + 1 ∈ ctxs :=
      List.mem_map.mpr ⟨info, List.mem_of_getElem? hget, by simp only [hhd]⟩
    have := le_sum_of_mem' hmem
    omega

/-- `Checker::infer_sort` on a closed term: the certificate holds in a frame of the checker's
scope with no locals at all. -/
theorem infer_sort_closed_sound (W : World) (hPinD2 : PinD2StringFallback W)
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv W G Δ ck.en) (hnf : ¬ HasFree W e)
    (h : check.Checker.infer_sort ck e true = ok (.Ok l, ck')) :
    ∃ G' en1 t', EnginePost W G Δ ck.en en1 G' ∧ ck' = { ck with en := { en1 with t := t' } } ∧
      ∃ τ u, ∃ Δ0 : Ctx, (∀ i, Δ0.locals i = none) ∧ Δ0.depth = Δ.depth ∧
        Δ0.params = Δ.params ∧ Δ0.scope = Δ.scope ∧ Δ0.unsafe_ = Δ.unsafe_ ∧
        Δ0.partial_ = Δ.partial_ ∧
        Derives W Δ0 (.infer .full CEnv.empty e τ) ∧ Derives W Δ0 (.whnf τ (.sort u)) := by
  obtain ⟨G', en1, t', hp, hck, τ, u, hd⟩ := infer_sort_sound W hPinD2 hinv h
  obtain ⟨c, hc⟩ := Inv.exists_fresh_context hp.inv
  have hor : evalOrigin W Δ G.handles nbe.ROOT e = .independent := by
    rw [evalOrigin_no_free hnf, hinv.cache.substRootsOrigin.1]
  let Δ0 : Ctx := { Δ with context := c, locals := fun _ => none }
  have hf : OFrame G'.locals Δ (evalOrigin W Δ G.handles nbe.ROOT e) Δ0 :=
    ⟨fun i => (hc i).symm, rfl, rfl, rfl, rfl, by rw [hor]; trivial⟩
  exact ⟨G', en1, t', hp, hck, τ, u, Δ0, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, hd Δ0 hf⟩

/-- Growing the checker's terms and appending to its local context keeps `Inv`, given the world of
the grown engine and that a local context without checker locals has no materialized locals. -/
theorem Inv.withLocals {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    {lv : alloc.vec.Vec (U32 × Option U32)} {lb : alloc.vec.Vec (U32 × U32)}
    {xs : List (U32 × Option U32)} (hinv : Inv W G Δ en)
    (hw : WorldMatches W { en with t := t', locals := lv, local_binders := lb })
    (hlv : lv.val = en.locals.val ++ xs)
    (hfresh : en.locals.val = [] → ∀ lid, G.locals Δ.context lid = none) :
    Inv W G Δ { en with t := t', locals := lv, local_binders := lb } where
  world := hw
  levels := hinv.levels
  clearable := hinv.clearable
  localEvalClearable := hinv.localEvalClearable
  cache := hinv.cache
  valsRead := hinv.valsRead
  envsRead := hinv.envsRead
  envOrigin := hinv.envOrigin
  valsClass := hinv.valsClass
  closureOrigin := hinv.closureOrigin
  neuOrigin := hinv.neuOrigin
  localHead := hinv.localHead
  frame := { hinv.frame with }
  localEval := hinv.localEval
  trialEvals := hinv.trialEvals
  spinesPos := hinv.spinesPos
  extra := { hinv.extra with
    openLocals := fun _ lid l hgl => by
      by_cases h0 : en.locals.val = []
      · rw [hfresh h0 lid] at hgl; cases hgl
      · obtain ⟨ty, h1, h2⟩ := hinv.extra.openLocals h0 lid l hgl
        refine ⟨ty, ?_, h2⟩
        change lv.val[l.index]? = _
        rw [hlv, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
        exact h1 }

#print axioms checker_with_safety_inv
#print axioms infer_sort_sound
#print axioms infer_sort_closed_sound

end Layered.Check
