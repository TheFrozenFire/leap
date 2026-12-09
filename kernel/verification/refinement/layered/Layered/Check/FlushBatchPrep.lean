import Layered.Check.FlushWorkers
import Layered.Check.FlushBatchAdmit

/-!
# The physical half of a batch flush

A `flush` (`parse.rs:2079-2083`) of an input coupled to a target, with its base verdicts held, its declarations closed
and each queued job's known slots resolved and terms closed, keeps the owner's world and the target's logical world,
reads each job's generation context unchanged, and certifies every queued job at the flushed input. Coverage of the
flushed input follows once the batch resolves every queued job.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (BindingTable arenaCell)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

theorem flush_batch_prep {inp inp' : parse.Input} {T₀ T₁ : M1Target}
    (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
      (f : F) (h : parse.checkers.Handle T0) (res : T0),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hArcGetMut : ArcBaseGetMutLaw)
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (gOf : synthetic.Context → GenContextC)
    (hJobsWorld : ∀ job ∈ inp.jobs.val,
      (∀ n, (staticWorld inp.t inp.env job.context job.context.known).authorized n →
        NatReservedOK (staticWorld inp.t inp.env job.context job.context.known)) ∧
      GenKnownMatch (staticWorld inp.t inp.env job.context job.context.known) (gOf job.context))
    (base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (closed : DeclsClosed inp.t inp.env)
    (jobs : ∀ j ∈ inp.jobs.val, KnownResolutions inp.env j.context j.context.known ∧
      TermClosed inp.t j.decl.ty ∧ ∀ v ∈ j.value.toList, TermClosed inp.t v)
    (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp'))
    (hE₀ : EnvWF T₀.E) (hC₀ : M1InputCoupledF inp T₀) :
    (staticWorld inp'.t inp'.env inp'.context inp'.context.known =
        staticWorld inp.t inp.env inp.context inp.context.known) ∧
      (T₀.toLogicalWorld inp' hE₀ = T₀.toLogicalWorld inp hE₀) ∧
      (∀ job ∈ inp.jobs.val,
        GenKnownMatch (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context)) ∧
      (∀ job ∈ inp.jobs.val,
        DeclMetaleanSound (staticWorld inp'.t inp'.env job.context job.context.known)
          (gOf job.context) job.decl job.value job.«theorem») ∧
      ((∀ n occ, T₀.B.resolve n = some occ → T₁.B.resolve n = some occ) →
        (∀ j ∈ inp.jobs.val, ∃ occ, T₁.B.resolve j.decl.name = some occ) →
        M1InputCoupledF inp' T₁) ∧
      (inp'.env.name_intern = inp.env.name_intern ∧
        ∀ k, arenaCell inp'.env.name_keys k = arenaCell inp.env.name_keys k) := by
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
    _, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC₀
  obtain ⟨_, htf', hjb', _, hpb', F⟩ := flush_owner_frame hPool hArcGetMut hMapErrOk hok hlw hinst hnt hE hRust
  obtain ⟨hStores', hCert⟩ := flush_workers hPool hCatch hArcGetMut hok hlw hinst hnt hE hNoPb hStores base closed
    (fun j hj => ⟨(hJobsInv j hj).2.2.2.2.2.2.2, (jobs j hj).1, (hJobsInv j hj).1, (hJobsInv j hj).2.2.2.1,
      (hJobsInv j hj).2.2.2.2.1, (hJobsInv j hj).2.2.2.2.2.1, (hJobsWorld j hj).1, (jobs j hj).2.1, (jobs j hj).2.2⟩)
    hJobsGenUniq hRust
  have hctx' := F.context
  have hE' : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctx']; exact F.envOK
  have hWEq : staticWorld inp'.t inp'.env inp'.context inp'.context.known =
      staticWorld inp.t inp.env inp.context inp.context.known := by
    rw [hctx']
    exact staticWorld_congr_env_cells hlive hE F.envOK F.nodes F.levels F.names F.keys
  have hL₀Eq : T₀.toLogicalWorld inp' hE₀ = T₀.toLogicalWorld inp hE₀ := by
    unfold M1Target.toLogicalWorld
    congr 1
    · funext k; exact F.nodes k
    · funext k; exact F.levels k
  have hJobsGkm' : ∀ job ∈ inp.jobs.val,
      GenKnownMatch (staticWorld inp'.t inp'.env job.context job.context.known) (gOf job.context) := by
    intro job hj
    have hEj0 := (hJobsInv job hj).2.2.2.2.2.2.2
    have hEj' : EnvOK inp'.t inp'.env job.context rows :=
      envOK_change_ctx hE' (fun text n hrt hres => by
        rw [resolve_dead inp.env inp'.env job.context text (hJobsInv job hj).2.2.2.1] at hres
        rw [F.names]; exact hEj0.reservedNamed text n hrt hres)
    rw [staticWorld_congr_env_cells (hJobsInv job hj).2.2.2.1 hEj0 hEj' F.nodes F.levels F.names F.keys]
    exact (hJobsWorld job hj).2
  have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
    intro slot text hsm
    rw [hctx'] at hsm ⊢
    rw [resolve_dead inp.env inp'.env inp.context text hlive]
    exact hknOK slot text hsm
  refine ⟨hWEq, hL₀Eq, hJobsGkm', fun job hj => (hCert job hj).metalean_sound (hJobsGkm' job hj),
    fun hResMono hCovBatch => ?_, F.nameIntern, F.keys⟩
  refine ⟨rows, F.store, F.levelsWF, F.inst, F.tables, hE', (by rw [hctx']; exact hlive),
    (by rw [hctx', F.generations]; exact hgenLe), hknOK', (by rw [F.views]; exact hvwCur),
    (by rw [F.views]; exact hvwLoc), htf', hpb', hStores',
    ⟨by rw [F.checks]; exact hChkInv.1, by
      rw [F.checks]
      exact hChkInv.2.grow (arenaExtends_of_cells F.nodes) (arenaExtends_of_cells F.levels)
        (IndexExtends.of_extends (arenaExtends_of_cells F.keys)) (IndexExtends.of_extends (arenaExtends_of_cells F.names))
        (show RowsKept inp.env inp'.env from fun _ d hd => ⟨d, by rw [F.decls]; exact hd, RowKept.refl d⟩)⟩,
    (fun j hj => by rw [hjb'] at hj; cases hj),
    (fun j1 hj1 => by rw [hjb'] at hj1; cases hj1),
    (fun n d hr hu hp => ?_)⟩
  rcases hCov n d hr hu hp with ⟨occ, hocc⟩ | ⟨j, hj, hjn⟩
  · exact Or.inl ⟨occ, hResMono n occ hocc⟩
  · subst hjn; exact Or.inl (hCovBatch j hj)

end Layered.Check
