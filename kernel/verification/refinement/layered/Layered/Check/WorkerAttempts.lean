import Layered.Check.SavedBatch
import Layered.Check.WorkerSignatureFrame
import Layered.Check.WorkerRetry
import Layered.Check.WorkerCertificate
import Layered.Check.WorkerDiagnostic
import Layered.Check.WorkerJobSound
import Layered.Check.KnownResolutions

/-! Store invariants and declaration certificates across on-demand verifier retries. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
namespace Layered.Check

theorem WorkerAttempt.retry_state {ev ctx d value th lim t s nextTerms saved r op vs back b resumed updated rows G}
    (vf : VerifierFrame) (dead : ctx.live = false) (known : nbe.Known.new ev ctx = Result.ok ctx.known)
    (res : KnownResolutions ev ctx ctx.known)
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (privateFork : t.scope.nodes.private = true ∧ t.scope.«meta».private = true ∧ t.u.levels.private = true)
    (env : EnvOK t ev ctx rows) (closed : DeclsClosed t ev)
    (nat : ∀ n, (staticWorld t ev ctx ctx.known).authorized n → NatReservedOK (staticWorld t ev ctx ctx.known))
    (holder : HolderOK t ev s.verdict_known s.native)
    (store : StoreInv (staticWorld t ev ctx ctx.known) G s ev) (empty : ∀ lid, G.locals s.context.val lid = none)
    (attempt : WorkerAttempt ev ctx d value th lim t s nextTerms saved r (some op))
    (take : nbe.Store.verdicts saved = Result.ok (vs, back))
    (authorize : native.authorized nextTerms ev ctx vs op = Result.ok (b, resumed, updated)) :
    let out := back updated
    TermsPrivExt t resumed ∧ ArenaExtends t.scope.«meta» resumed.scope.«meta» ∧
    EnvOK resumed ev ctx rows ∧ DeclsClosed resumed ev ∧
    (∀ n, (staticWorld resumed ev ctx ctx.known).authorized n → NatReservedOK (staticWorld resumed ev ctx ctx.known)) ∧
    out.generation = s.generation ∧ HolderOK resumed ev out.verdict_known out.native ∧
    ∃ G', StoreInv (staticWorld resumed ev ctx ctx.known) G' out ev ∧ ∀ lid, G'.locals out.context.val lid = none := by
  obtain ⟨frozen, bn, bm, ps, en, demand, depth, limited, budget, inner, checked, freeze, nodes, metas,
    _, new_, hd, _, hlim, _, check, _, _, parts⟩ := attempt
  cases Result.ok_injective hd
  unfold nbe.Engine.limit_recursion at hlim
  obtain ⟨dl, _, hlim⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hlim
  cases Result.ok_injective hlim
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective parts)
  obtain ⟨G0, Δ, inv0, outer0, ht, he, hc, hk, noLocals, gen0, key0, holder0⟩ :=
    worker_frozen_engine dl budget hs hl hi env known res.knownOK nat store empty freeze nodes metas new_ holder
  obtain ⟨G1, post⟩ := worker_check_typed_frame inv0 outer0 check
  obtain ⟨grow, metaGrowth⟩ := post.grow
  obtain ⟨hclosed, receipt, values, sameGhost⟩ := worker_readback_store outer0 post.toQuotePost
    ((congrArg (·.val) post.sameLocals).trans noLocals) (ht ▸ he ▸ closed) (ht ▸ he ▸ holder0)
  have he' := post.env.trans he
  have hc' := post.context.trans hc
  have hk' := post.known.trans hk
  have world := engineWorld_eq_staticWorld (t := checked.t) rfl he' hc' hk'
  have hkey := post.verdictKnown.trans key0
  rw [he'] at hclosed receipt values
  rw [world] at values
  have env' : EnvOK checked.t ev ctx rows := he' ▸ hc' ▸ post.outer.env
  have nat' := post.outer.toOuter.nat
  rw [world] at nat'
  obtain ⟨hs', hl', hi', nvals, mvals, lvals, nf, mf, lf, envR, closedR, sameWorld, gen, _, holdR, invR, locR⟩ :=
    worker_retry_writeback vf post.outer.store post.outer.levels post.outer.inst env' dead known res hclosed
      (receipt ctx (hkey ▸ res.headsAt)) hkey values sameGhost take authorize
  have nc := arenaCell_agree post.outer.store.terms.nodesWF hs'.terms.nodesWF nvals
  have mc := arenaCell_agree post.outer.store.terms.metasWF hs'.terms.metasWF mvals
  have lc := arenaCell_agree post.outer.levels.mem hl'.mem lvals
  change TermsPrivExt _ checked.t at grow
  rw [ht] at grow metaGrowth
  obtain ⟨_, _, _, _, _, _, pn, pm, pl, _, _⟩ := (show TermsPrivExt t checked.t from grow)
  obtain ⟨np, nb⟩ := nf (pn.trans privateFork.1)
  obtain ⟨mp, mb⟩ := mf (pm.trans privateFork.2.1)
  obtain ⟨lp, lb⟩ := lf (pl.trans privateFork.2.2)
  have step : TermsPrivExt checked.t resumed :=
    ⟨hs', hl', hi', nb, mb, lb, np.trans (pn.trans privateFork.1).symm,
      mp.trans (pm.trans privateFork.2.1).symm, lp.trans (pl.trans privateFork.2.2).symm,
      arenaExtends_of_cells (congrFun nc), arenaExtends_of_cells (congrFun lc)⟩
  exact ⟨grow.trans step, metaGrowth.trans (arenaExtends_of_cells (congrFun mc)), envR, closedR,
    sameWorld ▸ nat', gen.trans (post.generation.trans gen0), holdR, G1, invR, locR⟩

/-- Successful attempts finish with a declaration certificate in the world of the first
attempt. Intermediate diagnostic appends and verifier writebacks preserve the private fork. -/
theorem WorkerAttempts.success_state {ev ctx d value th lim t s result rows}
    (vf : VerifierFrame) (dead : ctx.live = false) (known : nbe.Known.new ev ctx = Result.ok ctx.known)
    (res : KnownResolutions ev ctx ctx.known) (safe : d.unsafe_ = false)
    (attempts : WorkerAttempts ev ctx d value th lim t s result) (okResult : result.2.2 = .Ok ())
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (privateFork : t.scope.nodes.private = true ∧ t.scope.«meta».private = true ∧ t.u.levels.private = true)
    (env : EnvOK t ev ctx rows) (closed : DeclsClosed t ev)
    (nat : ∀ n, (staticWorld t ev ctx ctx.known).authorized n → NatReservedOK (staticWorld t ev ctx ctx.known))
    (bounds : d.ty.val < arenaLen t.scope.nodes ∧ ∀ v, value = some v → v.val < arenaLen t.scope.nodes)
    (holder : HolderOK t ev s.verdict_known s.native)
    {G} (store : StoreInv (staticWorld t ev ctx ctx.known) G s ev) (empty : ∀ lid, G.locals s.context.val lid = none) :
    TermsPrivExt t result.1 ∧ ArenaExtends t.scope.«meta» result.1.scope.«meta» ∧
    result.2.1.generation = s.generation ∧ result.2.1.verdict_known = ctx.known ∧
    HolderOK result.1 ev result.2.1.verdict_known result.2.1.native ∧
    (∃ G', StoreInv (staticWorld result.1 ev ctx ctx.known) G' result.2.1 ev ∧
      ∀ lid, G'.locals result.2.1.context.val lid = none) ∧
    DeclDerivesCert (staticWorld t ev ctx ctx.known) d value th := by
  induction attempts generalizing G with
  | @done t s nextTerms saved r run =>
    change r = .Ok () at okResult
    cases okResult
    obtain ⟨G', inv, loc, rfl, _, gen, key, keep, clear, cert⟩ :=
      run.derives_cert known hs hl env (fun _ => res.knownOK) nat store empty safe
    refine ⟨.of_base hs hl hi, .refl _, gen, key, ?_, ⟨_, inv, loc⟩, cert⟩
    change HolderOK nextTerms ev saved.verdict_known saved.native
    by_cases same : s.verdict_known = ctx.known
    · rw [key, ← same, keep same]; exact holder
    · intro _ _ n hit
      rw [clear same] at hit
      cases hit
  | @retry t s nextTerms saved r op vs back b resumed updated out run take authorize rest ih =>
    obtain ⟨grow, metaGrowth, envR, closedR, natR, gen, holdR, G', invR, locR⟩ :=
      run.retry_state vf dead known res hs hl hi privateFork env closed nat holder store empty take authorize
    obtain ⟨hsR, hlR, hiR, _, _, _, pn, pm, pl, nodes, univs⟩ := (show TermsPrivExt t resumed from grow)
    have len := arenaLen_le_of_extends hs.terms.nodesWF hsR.terms.nodesWF nodes
    obtain ⟨endGrow, endMeta, endGen, key, endHold, endVals, cert⟩ :=
      ih okResult hsR hlR hiR ⟨pn.trans privateFork.1, pm.trans privateFork.2.1, pl.trans privateFork.2.2⟩
        envR closedR natR ⟨lt_of_lt_of_le bounds.1 len, fun v h => lt_of_lt_of_le (bounds.2 v h) len⟩
        holdR invR locR
    exact ⟨grow.trans endGrow, metaGrowth.trans endMeta, endGen.trans gen, key, endHold, endVals,
      cert.restrict hs hl env nodes univs bounds.1 bounds.2⟩

theorem worker_job_success {t nextTerms s out pb job rows}
    (vf : VerifierFrame) (member : job ∈ pb.jobs.val) (saved : SavedStore t pb s)
    (res : KnownResolutions pb.env job.context job.context.known)
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (privateFork : t.scope.nodes.private = true ∧ t.scope.«meta».private = true ∧ t.u.levels.private = true)
    (tails : t.scope.nodes.tail.val = [] ∧ t.scope.«meta».tail.val = [] ∧ t.u.levels.tail.val = [])
    (env : EnvOK t pb.env job.context rows) (closed : DeclsClosed t pb.env)
    (nat : ∀ n, (staticWorld t pb.env job.context job.context.known).authorized n →
      NatReservedOK (staticWorld t pb.env job.context job.context.known))
    (safe : job.decl.unsafe_ = false)
    (bounds : job.decl.ty.val < arenaLen t.scope.nodes ∧ ∀ v, job.value = some v → v.val < arenaLen t.scope.nodes)
    (run : parse.check_job t pb.env s job = Result.ok (nextTerms, out, .Ok ())) :
    TermsPrivExt t nextTerms ∧ ArenaExtends t.scope.«meta» nextTerms.scope.«meta» ∧
    out.generation = some job.context.generation ∧ out.verdict_known = job.context.known ∧
    HolderOK nextTerms pb.env out.verdict_known out.native ∧
    (∃ G, StoreInv (staticWorld nextTerms pb.env job.context job.context.known) G out pb.env ∧
      ∀ lid, G.locals out.context.val lid = none) ∧
    DeclDerivesCert (staticWorld t pb.env job.context job.context.known) job.decl job.value job.theorem := by
  obtain ⟨sel, checked, _, _, select, validate, live, attempts, _⟩ := worker_job_last_attempt run
  have dead : job.context.live = false := by
    simpa [synthetic.Context.impl.live] using live
  have known : nbe.Known.new pb.env job.context = Result.ok job.context.known := by
    simp [nbe.Known.new, synthetic.known, dead]
  obtain ⟨cs, cl, ci, nb, mb, lb, np, mp, lp, _, _, _, nodes, metas, levels⟩ :=
    worker_signature_frame hs hl hi privateFork tails validate
  have hn := arenaExtends_of_cells nodes
  have hm := arenaExtends_of_cells metas
  have hu := arenaExtends_of_cells levels
  have ec := env.grow hn hl.mem cl.mem hu
  have wc := staticWorld_congr_env_cells (kn := job.context.known) dead env ec nodes levels
    (fun _ => rfl) (fun _ => rfl)
  have receipt := (for_context_verdicts res saved.1 select).2.2
  have hsel : ∃ G, StoreInv (staticWorld t pb.env job.context job.context.known) G sel pb.env ∧
      ∀ lid, G.locals sel.context.val lid = none := by
    by_cases keep : s.generation = none ∨ s.generation = some job.context.generation
    · obtain ⟨G, vs, inv, empty⟩ := saved.2 job member keep
      exact select_in_reader res saved.1 (G := G) (fun _ => ⟨vs, inv⟩) (fun _ => empty) select
    · exact select_in_reader res saved.1 (G := Ghost.init) (fun h => (keep h).elim) (fun _ _ => rfl) select
  obtain ⟨G, inv, empty⟩ := hsel
  have len := arenaLen_le_of_extends hs.terms.nodesWF cs.terms.nodesWF hn
  obtain ⟨grow, metaGrow, gen, key, hold, values, cert⟩ :=
    attempts.success_state vf dead known res safe rfl cs cl ci ⟨np, mp, lp⟩ ec
      (closed.of_cells (funext nodes)) (wc ▸ nat)
      ⟨lt_of_lt_of_le bounds.1 len, fun v h => lt_of_lt_of_le (bounds.2 v h) len⟩
      (receipt.grow hn hu (.refl _) (.refl _) (fun _ d hd => ⟨d,hd,RowKept.refl d⟩))
      (wc ▸ inv) empty
  have pre : TermsPrivExt t checked := ⟨cs, cl, ci, nb, mb, lb, np.trans privateFork.1.symm,
    mp.trans privateFork.2.1.symm, lp.trans privateFork.2.2.symm, hn, hu⟩
  exact ⟨pre.trans grow, hm.trans metaGrow, gen.trans (for_context_generation select), key, hold,
    values, wc ▸ cert⟩

end Layered.Check
