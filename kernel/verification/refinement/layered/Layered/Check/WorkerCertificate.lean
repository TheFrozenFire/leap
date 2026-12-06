import Layered.Check.WorkerCalls
import Layered.Check.CheckSoundness
import Layered.Check.TermStep
import Layered.Check.VerdictProvenance

/-! # The declaration certificate of the final successful worker attempt -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

def DeclDerivesCert (W : World) (d : env.Decl) (value : Option U32) (thm : Bool) : Prop :=
  ∃ (Δ : Ctx) (τ : CVal) (u : Lvl),
    NoLocals Δ ∧
    Δ.unsafe_ = false ∧
    Δ.params = d.params.val ∧
    Derives W Δ (.infer .full CEnv.empty d.ty τ) ∧
    Derives W Δ (.whnf τ (.sort u)) ∧
    (thm = true → u = Lvl.zero) ∧
    (∀ v, value = some v → Derives W Δ (.checkValue true CEnv.empty v d.ty))

private theorem inv_on_demand {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) (dl : U32) (b : limits.Budget) :
    Inv W G Δ { { en with native := .OnDemand, depth_limit := dl } with budget := b } := by
  have hx : StoreExtends (EngineRd en)
      (EngineRd { { en with native := .OnDemand, depth_limit := dl } with budget := b }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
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
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := hinv.localEval
      trialEvals := hinv.trialEvals
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

/-- The budgeted, on-demand engine of a worker attempt starts at the selected store's
world, with its frozen overlays installed and no open locals. -/
theorem worker_frozen_engine {t : term.Terms} {ev ctx rows} {s : nbe.Store} {G : Ghost}
    {frozen bn bm ps unsafe_ partial_ en} (depth : U32) (budget : limits.Budget)
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = Result.ok ctx.known)
    (res : KnownOK ev ctx ctx.known)
    (nat : ∀ n, (staticWorld t ev ctx ctx.known).authorized n → NatReservedOK (staticWorld t ev ctx ctx.known))
    (values : StoreInv (staticWorld t ev ctx ctx.known) G s ev) (empty : ∀ lid, G.locals s.context.val lid = none)
    (freeze : term.Terms.frozen t = Result.ok frozen) (nodes : term.Frozen.impl.nodes frozen = Result.ok bn)
    (metas : term.Frozen.impl.meta frozen = Result.ok bm)
    (new_ : nbe.Engine.new t (some bn) (some bm) ev ctx s ps unsafe_ partial_ = Result.ok en)
    (holder : HolderOK t ev s.verdict_known s.native) :
    let start := { { en with native := .OnDemand, depth_limit := depth } with budget }
    ∃ G' Δ, Inv (engineWorld start) G' Δ start ∧ OuterOK rows start ∧
      start.t = t ∧ start.env = ev ∧ start.context = ctx ∧ start.known = ctx.known ∧ start.locals.val = [] ∧
      start.s.generation = s.generation ∧ start.s.verdict_known = ctx.known ∧
      HolderOK t ev start.s.verdict_known start.s.native := by
  obtain ⟨ht, he, hc, hk, hn, hm, locals, key, keep, clear⟩ := engine_new_frozen_fields freeze nodes metas new_
  have hkn := Result.ok_injective (hk.symm.trans known)
  have world := engineWorld_eq_staticWorld ht he hc hkn
  have outer : OuterOK rows en :=
    ⟨ht ▸ store, ht ▸ levels, ht ▸ inst, nodeOverlayOK_of_base (ht ▸ store.terms.nodesWF) (ht ▸ hn),
      metaOverlayOK_of_base (ht ▸ store.terms.metasWF) (ht ▸ hm), ht ▸ he ▸ hc ▸ envOK,
      he ▸ hc ▸ hkn ▸ res, world ▸ nat⟩
  obtain ⟨G', inv, -⟩ := engine_new_of_store_inv values empty new_ (world ▸ outer.world)
  have start := inv_on_demand inv depth budget
  refine ⟨G', _, world ▸ start,
    ⟨outer.store, outer.levels, outer.inst, outer.nodes, outer.metas, outer.env, outer.known, outer.nat⟩,
    ht, he, hc, hkn, locals, engine_new_same_generation (en := en) new_, key.trans hkn,
    ?_⟩
  change HolderOK t ev en.s.verdict_known en.s.native
  by_cases same : s.verdict_known = en.known
  · rw [key, ← same, keep same]; exact holder
  · intro _ _ n hit
    rw [clear same] at hit
    cases hit

private theorem cloned_params {v v' : alloc.vec.Vec U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = Result.ok v') : v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  exact (congrArg Slice.val hsp).symm

/-- The successful pass checks the declaration in its own incoming world.
The output terms coincide with the terms at entry to this pass. -/
theorem WorkerAttempt.derives_cert {G : Ghost}
    {t t' : term.Terms} {env1 : env.Environment} {context : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {store store' : nbe.Store} {d : env.Decl} {value : Option U32} {thm : Bool}
    {lim : limits.Limits}
    (hkn : nbe.Known.new env1 context = Result.ok kn)
    (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels)
    (hE : EnvOK t env1 context rows)
    (hdead : context.live = false → KnownOK env1 context context.known)
    (hNat : ∀ (n : U32), (staticWorld t env1 context kn).authorized n →
      (∀ z, (staticWorld t env1 context kn).known.nat_zero = some z →
        (staticWorld t env1 context kn).ReservedSafe (staticWorld t env1 context kn).known.nat_zero z) ∧
      (∀ s, (staticWorld t env1 context kn).known.nat_succ = some s →
        (staticWorld t env1 context kn).ReservedSafe (staticWorld t env1 context kn).known.nat_succ s))
    (hstore : StoreInv (staticWorld t env1 context kn) G store env1)
    (hfresh : ∀ lid, G.locals store.context.val lid = none)
    (huns : d.unsafe_ = false)
    (h : WorkerAttempt env1 context d value thm lim t store t' store' (.Ok ()) none) :
    let W := staticWorld t env1 context kn
    ∃ G', StoreInv W G' store' env1 ∧
      (∀ lid, G'.locals store'.context.val lid = none) ∧
      t' = t ∧ store'.context = store.context ∧
      store'.generation = store.generation ∧ store'.verdict_known = kn ∧
      (store.verdict_known = kn → store'.native = store.native) ∧
      (store.verdict_known ≠ kn → store'.native.contents.entries = []) ∧
      DeclDerivesCert W d value thm := by
  obtain ⟨frozen, b1, b2, v, en, demand, depth, limited, b3, r, en2,
    hfrozen, hb1, hb2, hv, hnew, hdemand, _, hlim, _, hct, hfin, _, hparts⟩ := h
  cases Result.ok_injective hdemand
  unfold nbe.Engine.limit_recursion at hlim
  obtain ⟨dl, _, hlim⟩ := bind_eq_ok hlim
  cases Result.ok_injective hlim
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hparts)
  have hr : r = .Ok () := by
    unfold limits.Budget.finish at hfin
    split at hfin
    · exact Result.ok_injective hfin
    · obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
  subst hr
  obtain ⟨ht, henv, hctx, hkn', hnodes, hmeta, henLoc, key, keep, clear⟩ :=
    engine_new_frozen_fields hfrozen hb1 hb2 hnew
  have hknEq : en.known = kn := Result.ok_injective (hkn'.symm.trans hkn)
  have hWeq : engineWorld en = staticWorld t env1 context kn :=
    engineWorld_eq_staticWorld ht henv hctx hknEq
  have hwm : WorldMatches (staticWorld t env1 context kn) en := by
    have hnb : NodeOverlayOK en := nodeOverlayOK_of_base (ht ▸ hok.terms.nodesWF) (ht ▸ hnodes)
    have hmb : MetaOverlayOK en := metaOverlayOK_of_base (ht ▸ hok.terms.metasWF) (ht ▸ hmeta)
    have hK : KnownOK en.env en.context en.known := by
      rw [henv, hctx]
      exact knownOK_of_context hdead hkn'
    rw [← hWeq]
    exact engineWorld_matches (ht ▸ hok) (ht ▸ hlw) hnb hmb
      (ht ▸ henv ▸ hctx ▸ hE) hK (hWeq ▸ hNat)
  obtain ⟨G1, hinv, _, _, hctxEq, _⟩ := engine_new_of_store_inv hstore hfresh hnew hwm
  have hinv1 := inv_on_demand hinv dl b3
  have hvEq : v.val = d.params.val := cloned_params hv
  obtain ⟨G', hp, hcert⟩ := check_typed_sound (staticWorld t env1 context kn) hinv1 hct
  have hstore' : StoreInv (staticWorld t env1 context kn) G' en2.s env1 := by
    have hs := hp.inv.toStoreInv
    have henv2 : en2.env = env1 := hp.sameEnv.trans henv
    rwa [henv2] at hs
  have hctx' : en2.s.context = store.context := hp.sameContext.trans hctxEq
  have hgen0 : en.s.generation = store.generation := engine_new_same_generation hnew
  have hgen' : en2.s.generation = store.generation := hp.sameGeneration.trans hgen0
  have hloc' : en2.locals.val = [] := by rw [hp.sameLocalsVec]; exact henLoc
  have hfresh' : ∀ lid, G'.locals en2.s.context.val lid = none := by
    intro lid
    cases hgl : G'.locals en2.s.context.val lid with
    | none => rfl
    | some l =>
      obtain ⟨_, hget, _⟩ := hp.inv.extra.openLocals lid l (by dsimp only; rw [hctxEq, ← hctx']; exact hgl)
      rw [hloc'] at hget
      cases hget
  -- Instantiate `DeclCertificate` at the empty-locals context `Δ'` via `noLocals_scopeFrame_of_empty_locals`.
  obtain ⟨Δ', hnl, hSf⟩ := noLocals_scopeFrame_of_empty_locals hp.inv hloc'
  obtain ⟨τ, u, htyD, hthm, hvalD⟩ := hcert
  obtain ⟨hInf, hWhnf⟩ := htyD Δ' hSf
  refine ⟨G', hstore', hfresh', hp.sameT.trans ht, hctx', hgen',
    hp.sameVerdictKnown.trans (key.trans hknEq), fun eq => hp.sameNative.trans (keep (eq.trans hknEq.symm)),
    fun ne => by rw [hp.sameNative]; exact clear (fun eq => ne (eq.trans hknEq)),
    Δ', τ, u, hnl, by rw [hSf.2.2.2.2.1]; exact huns, by rw [hSf.2.2.1]; exact hvEq,
    hInf, hWhnf, hthm, fun val hvEq' => ?_⟩
  exact hvalD val hvEq' Δ' hSf

private theorem WorkerAttempts.last {ev ctx d value thm lim t s out}
    (attempts : WorkerAttempts ev ctx d value thm lim t s out) :
    ∃ start store, WorkerAttempt ev ctx d value thm lim start store out.1 out.2.1 out.2.2 none := by
  induction attempts with
  | done h => exact ⟨_, _, h⟩
  | retry _ _ _ _ ih => exact ih

/-- A returning successful job validates its signature, runs zero or more authorization
rounds, and finishes with a successful pass at the terms and store of its final round. -/
theorem worker_job_last_attempt {t ev s job nextTerms saved}
    (run : parse.check_job t ev s job = Result.ok (nextTerms, saved, .Ok ())) :
    ∃ selected checked lastTerms lastStore,
      nbe.Store.for_context s job.context = Result.ok selected ∧
      parse.validate_worker_signature t ev job.context job.decl = Result.ok (.Ok (), checked) ∧
      synthetic.Context.impl.live job.context = Result.ok false ∧
      WorkerAttempts ev job.context job.decl job.value job.theorem job.limits checked selected
        (nextTerms, saved, .Ok ()) ∧
      WorkerAttempt ev job.context job.decl job.value job.theorem job.limits lastTerms lastStore
        nextTerms saved (.Ok ()) none := by
  obtain ⟨selected, r, checked, select, _, validate, check⟩ := worker_job_calls run
  cases r with
  | Err e => cases (Prod.mk.inj (Prod.mk.inj check).2).2
  | Ok u =>
    cases u
    obtain ⟨dead, last, attempts, diag⟩ := worker_declaration_calls check
    cases last with
    | Err e => obtain ⟨_, _, _, _, eq⟩ := diag; cases eq
    | Ok u =>
      cases u
      obtain ⟨lastTerms, lastStore, final⟩ := attempts.last
      exact ⟨selected, checked, lastTerms, lastStore, select, validate, dead, attempts, final⟩

end Layered.Check
