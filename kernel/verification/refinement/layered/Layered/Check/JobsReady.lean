import Layered.Check.DeclareDecls
import Layered.Check.NestedRestore

/-!
# The Queued Jobs' Readiness

Every queued job's context resolves the known names (`KnownResolutions`), and its type and value are closed terms of
the store. A queued job's context is dead, so its resolutions do not read the environment (`resolve_dead`); a closed
term stays closed when the store grows (`termClosed_mono`). So a call that keeps the queue keeps its readiness, and a
call that drains it (`flush`, a submission) leaves nothing to keep.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The queued jobs' readiness, as `flush_workers` reads it at the flushed input. -/
def JobsReady (inp : parse.Input) : Prop :=
  ∀ j ∈ inp.jobs.val, KnownResolutions inp.env j.context j.context.known ∧ TermClosed inp.t j.decl.ty ∧
    ∀ v ∈ j.value.toList, TermClosed inp.t v

theorem KnownResolutions.dead {ev ev' : env.Environment} {ctx : synthetic.Context} {k : nbe.Known}
    (h : KnownResolutions ev ctx k) (hl : ctx.live = false) : KnownResolutions ev' ctx k :=
  fun i text o ht ho => (resolve_dead ev ev' ctx text hl).trans (h i text o ht ho)

/-- A call that keeps the queue and grows the store keeps the queued jobs' readiness, over dead job contexts. -/
theorem JobsReady.transport {a b : parse.Input} (h : JobsReady a) (hjobs : b.jobs = a.jobs)
    (hx : ArenaExtends a.t.scope.nodes b.t.scope.nodes) (hdead : ∀ j ∈ a.jobs.val, j.context.live = false) :
    JobsReady b := by
  intro j hj
  rw [hjobs] at hj
  obtain ⟨hk, hty, hval⟩ := h j hj
  exact ⟨hk.dead (hdead j hj), termClosed_mono hty hx, fun v hv => termClosed_mono (hval v hv) hx⟩

/-- An empty queue is ready. -/
theorem JobsReady.empty {a : parse.Input} (h : a.jobs.val = []) : JobsReady a := by
  intro j hj
  rw [h] at hj
  cases hj

/-- `flush` drains the queue (`parse.rs:1996`). -/
theorem flush_jobsReady {inp out : parse.Input} (h : parse.Input.flush inp = Result.ok (.Ok (), out)) :
    JobsReady out :=
  JobsReady.empty (flush_ok (fun _ _ _ hh => (settle_map_err_ok hh).1) h).2.2.1

/-- A safe `install` (`parse.rs:1196-1237`) keeps the queued jobs ready: it queues the row's job with the context it has
just captured, which is dead and resolves the known names, over a type and a value `check_closed` found closed; a
full batch submits, which drains the queue. -/
theorem install_jobsReady {inp out : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {rows : U32 → Option env.Decl} (hok : StoreOK inp.t.u.levels inp.t.scope) (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows) (hlive : inp.context.live = false)
    (hknOK : KnownOK inp.env inp.context inp.context.known)
    (hkr : KnownResolutions inp.env inp.context inp.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false := by
  obtain ⟨-, hty, hval, d1, inpMid, lim, -, -, hd1ty, -, -, -, htM, -, -, -, -, -, -, -, -, -, -, -, -, -, hliveM,
    hctxM, hknM, -, -, hjobsM, -, hout⟩ := input_install_safe_ok hok hnt hE hlive hknOK hNoLoc hSafe hKind hNamed h
  have hkrM : KnownResolutions inpMid.env inpMid.context inpMid.context.known := by
    rcases hctxM with ⟨hc, -⟩ | ⟨-, -, -, heager, hand⟩
    · rw [hc]; exact hkr.dead hlive
    · exact knownResolutions_of_slots hknM heager hand
  have hM : JobsReady inpMid ∧ ∀ j ∈ inpMid.jobs.val, j.context.live = false := by
    refine ⟨fun j hjm => ?_, fun j hjm => ?_⟩
    · rw [hjobsM] at hjm
      rcases List.mem_append.mp hjm with hjo | hjn
      · obtain ⟨hk, hty', hval'⟩ := hj j hjo
        exact ⟨hk.dead (hdead j hjo), htM ▸ hty', fun v hv => htM ▸ hval' v hv⟩
      · rw [List.mem_singleton.mp hjn]
        refine ⟨hkrM, by rw [htM]; exact hd1ty ▸ hty, fun v hv => ?_⟩
        rw [htM]
        exact hval v (by simpa using hv)
    · rw [hjobsM] at hjm
      rcases List.mem_append.mp hjm with hjo | hjn
      · exact hdead j hjo
      · rw [List.mem_singleton.mp hjn]; exact hliveM
  rcases hout with hout | ⟨-, -, sb, self4, hsub, hout⟩
  · rw [hout]
    exact hM
  · have hempty : self4.jobs.val = [] := by
      obtain ⟨inp1, hfin, -, -, -, rest⟩ := submit_ok (fun _ _ _ hh => (settle_map_err_ok hh).1) hsub
      rcases rest with ⟨hj1, rfl⟩ | ⟨-, -, hj4, -⟩
      · exact hj1
      · exact hj4
    rw [hout]
    exact ⟨JobsReady.empty hempty, fun j hjm => by rw [hempty] at hjm; cases hjm⟩

/-- An `install` of an unsafe or partial row (`parse.rs:1187-1250`) keeps the queued jobs ready: it queues no job, and
its passes, the capture and the flagged row's validation leave the store, so only the environment grows, which a dead
job context does not read. -/
theorem install_flagged_jobsReady {inp out : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (hu : d.unsafe_ = true ∨ d.«partial» = true)
    (hj : JobsReady inp) (hdead : ∀ j ∈ inp.jobs.val, j.context.live = false)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), out)) :
    JobsReady out ∧ ∀ j ∈ out.jobs.val, j.context.live = false := by
  obtain ⟨self2, self3, ctx, d', t1, e, c, hout, hcore, hctx, -, -, -, -, -, -, hdu, hdp, hval, -⟩ :=
    install_uninterpreted_eq hu h
  have ht1 : t1 = self3.t := validate_flagged_terms (by rw [hdu, hdp]; exact hu) hval
  obtain ⟨ht3, -, -, -, -, -, -, hj3, -⟩ := views_context_frame hctx
  have hjobs : out.jobs = inp.jobs := by rw [hout]; exact hj3.trans hcore.2.2.2.2.2.2.2.1
  have ht : out.t = inp.t := by rw [hout]; exact ht1.trans (ht3.trans hcore.1)
  exact ⟨JobsReady.transport hj hjobs (by rw [ht]; exact ArenaExtends.refl _) hdead,
    fun j hjm => hdead j (by rw [← hjobs]; exact hjm)⟩

end Layered.Check
