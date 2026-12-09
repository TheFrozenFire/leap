import Layered.Check.WorkerCalls
import Layered.Check.CheckSoundness
import Layered.Check.TermStep
import Layered.Check.VerdictProvenance
import Layered.Check.DeclDerivesCert

/-! # The declaration certificate of the final successful worker attempt -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

private theorem inv_on_demand {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    (hinv : Inv W G Δ en) (dl : U32) (b : limits.Budget) :
    Inv W G Δ { { en with native := .OnDemand, depth_limit := dl } with budget := b } := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Layered.Check
