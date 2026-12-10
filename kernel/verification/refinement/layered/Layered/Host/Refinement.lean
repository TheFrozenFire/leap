import Layered.Stateful.StepSim
import LeapRefinement.Host.Generated.Bodies
import LeapRefinement.Host.Transfer.Exclusive

/-!
# The concurrent run against the derived kernel cores

Each public call's entry code is the derived core of its kernel entry function (`sessionEntryCode`). This file states
what a completed run of those cores, and of the cores they reach, does to the layered representation, read from a
`ConcurrentRuntime`'s replayed log (`ExecToConcurrent`):
- lifted arms (`bodyEq_pure_to_sourceEq`);
- Seam A, the checkpoint draw: `ConcurrentDrawTracking`, `checkpoint_bodyEq_extract_draw`, `concurrent_owner_fresh`,
  `same_input_owner_strict`;
- Seam B, the polled budget and the declaration-checking loop: `budget_beat_ok_no_abort`, `budget_finish_ok`,
  `declarationChecks_phys_frame`, `declarationChecks_sound`, `queryLoop_body_sim`;
- Seam C, worker delivery and the settlement of `flush`: `WorkerCatchRepliesOK`, `work_run_outcome`,
  `dispatch_bodyEq_worker_entries`, `flush_bodyEq_worker_deliveries`;
- the per-arm cores (`declare`, `install`, `Input::new`, `checkpoint` with `checkpoint_after_flush`,
  `commit_checkpoint`, `rollback`, the queries) and the per-arm `bodyEq_*_sim`, with `execToConcurrent_trace_sim`.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check
  Layered.Session
open Leap.Refinement.Terms (termLen)
open Leap.Host.Transfer (ArcReplyOK)

/-- A derived body run from its entry on a reply cursor. -/
noncomputable abbrev _root_.Leap.Host.Occurrence.Body.run {α : Type} (b : Leap.Host.Occurrence.Body α) :
    Leap.Host.Core Leap.Host.Generated.signature α :=
  b.eval b.entry

/-! ### 4. Concurrent `ExecToConcurrent` → `BodyEq` seams & trace simulation -/

/-- A lifted core returns exactly the source result. -/
theorem liftCore_ok {α : Type} {f : Result α} {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    {x : α} (h : Leap.Host.liftCore f q = .ok (x, rest)) : f = .ok x := by
  obtain ⟨v, hv, heq⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective heq
  exact hv

/-- Lifted arms: for the `Call` arms whose `armEquation` is `Implementation.lift` (`inspect` with `nameCount`,
`termCounts` or `viewGeneration`, and `takeRelease`), `BodyEq` reduces directly to `SourceEq` (and hence `StepGraph`
via `stepGraph_iff_retained`). The other arms reach host sites and go through the transfers of
`Host.Transfer.Exclusive`. -/
theorem bodyEq_pure_to_sourceEq {ev : CallEvent} {w : ArmWitness ev.call}
    {q : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hpure : match ev.call with
      | .inspect _ .nameCount | .inspect _ .termCounts | .inspect _ .viewGeneration | .takeRelease _ => True
      | _ => False)
    (hbody : BodyEq ev w q) :
    SourceEq ev w := by
  sorry

/-! #### Seam A: Concurrent checkpoint draw tracking (`Host.CheckpointLog` / `Host.Checkpoint`) -/

/-- Tracks, for every logical checkpoint owner ID `oid < st.nextTokenEvent` returned before prefix
index `idx`, the exact log index `drawPos oid < σ.log.length` of its `.returned` `DrawRecord` in
`σ.log`, its enclosing `leaveABI` at `leavePos oid < σ.log.length` (with `projectLeaveReturns`
rank `< idx`), and its target input `drawInput oid`. -/
structure ConcurrentDrawTracking (σ : ConcurrentRuntime) (idx : Nat) (st : HostState)
    (ownerOf : Nat → U64) (ctr : InputId → Nat)
    (drawPos : Nat → Nat) (leavePos : Nat → Nat) (drawInput : Nat → InputId) : Prop where
  drawRecord : ∀ oid, oid < st.nextTokenEvent →
    ∃ (owner : Leap.Host.Occurrence.Activation σ.p) (r : Leap.Host.DrawRecord σ.p)
      (c : Call) (args : SessionArgs c) (ret : CallReturn c) (out : SessionWriteback c args ret),
      (σ.log.map Leap.Host.Occurrence.Label.drawEvent)[drawPos oid]? = some (some (.returned r)) ∧
      r.call.parent = owner.ticket ∧
      r.answer = some (UInt64.ofNat (ownerOf oid).val) ∧
      σ.log[leavePos oid]? = some ⟨owner, .leaveABI c args ret out⟩ ∧
      Call.targetInput c = some (drawInput oid) ∧
      (projectLeaveReturns (σ.log.take (leavePos oid))).length < idx ∧
      drawPos oid < leavePos oid
  drawPosInj : ∀ oid₁ oid₂, oid₁ < st.nextTokenEvent → oid₂ < st.nextTokenEvent →
    drawPos oid₁ = drawPos oid₂ → oid₁ = oid₂
  ctrBound : ∀ oid, oid < st.nextTokenEvent →
    (ownerOf oid).val ≤ ctr (drawInput oid)
  ctrWitness : ∀ iid, ctr iid = 0 ∨
    ∃ oid, oid < st.nextTokenEvent ∧ drawInput oid = iid ∧ ctr iid = (ownerOf oid).val
  sameInputLeaveOrder : ∀ oid iid, oid < st.nextTokenEvent → drawInput oid = iid →
    ∀ (ePos : Nat) (owner' : Leap.Host.Occurrence.Activation σ.p)
      (c' : Call) (args' : SessionArgs c'),
      σ.log[ePos]? = some ⟨owner', .enterABI c' args'⟩ →
      Call.targetInput c' = some iid → leavePos oid < ePos ∨ ePos < drawPos oid

/-- Initial `ConcurrentDrawTracking` at `idx = 0`, `HostState.empty` (`nextTokenEvent = 0`). -/
theorem concurrentDrawTracking_empty (σ : ConcurrentRuntime) :
    ConcurrentDrawTracking σ 0 HostState.empty (fun _ => 0#u64) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _),
   fun _ _ h => absurd h (Nat.not_lt_zero _),
   fun _ h => absurd h (Nat.not_lt_zero _),
   fun _ => Or.inl rfl,
   fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

/-- Monotonicity of `ConcurrentDrawTracking` across any non-checkpoint-Ok step that keeps
`nextTokenEvent`, agrees with `ownerOf` below `nextTokenEvent`, keeps `ctr`, and advances `idx`. -/
theorem concurrentDrawTracking_mono {σ : ConcurrentRuntime} {idx idx' : Nat}
    {st st' : HostState} {ownerOf ownerOf' : Nat → U64} {ctr : InputId → Nat}
    {drawPos leavePos : Nat → Nat} {drawInput : Nat → InputId}
    (htrack : ConcurrentDrawTracking σ idx st ownerOf ctr drawPos leavePos drawInput)
    (hidx : idx ≤ idx')
    (hnte : st'.nextTokenEvent = st.nextTokenEvent)
    (hown : ∀ oid, oid < st.nextTokenEvent → ownerOf' oid = ownerOf oid) :
    ConcurrentDrawTracking σ idx' st' ownerOf' ctr drawPos leavePos drawInput := by
  refine ⟨fun oid h => ?_, fun o₁ o₂ h₁ h₂ => htrack.drawPosInj o₁ o₂ (hnte ▸ h₁) (hnte ▸ h₂),
    fun oid h => ?_, fun iid => ?_, fun oid iid h => htrack.sameInputLeaveOrder oid iid (hnte ▸ h)⟩
  · have h₀ : oid < st.nextTokenEvent := hnte ▸ h
    obtain ⟨owner, r, c, args, ret, out, h1, h2, h3, h4, h5, h6, h7⟩ := htrack.drawRecord oid h₀
    exact ⟨owner, r, c, args, ret, out, h1, h2, by rw [hown oid h₀]; exact h3, h4, h5,
      Nat.lt_of_lt_of_le h6 hidx, h7⟩
  · have h₀ : oid < st.nextTokenEvent := hnte ▸ h
    rw [hown oid h₀]
    exact htrack.ctrBound oid h₀
  · rcases htrack.ctrWitness iid with hz | ⟨oid, hoid, hdi, hcw⟩
    · exact Or.inl hz
    · exact Or.inr ⟨oid, hnte.symm ▸ hoid, hdi, by rw [hown oid hoid]; exact hcw⟩

/-- Seam A1: a returned `Ok` `checkpoint` event at index `idx` of `ExecToConcurrent b pref σ`
contains a `.returned` `DrawRecord` inside its `[enterABI, leaveABI]` span whose `parent` is its
`owner.ticket` and whose `answer` equals `some cp.owner`, with `projectLeaveReturns` rank `idx`. -/
theorem checkpoint_bodyEq_extract_draw {b : BuildIdentity} {pref : RustPrefix}
    {σ : ConcurrentRuntime} {idx : Nat} (hidx : idx < pref.length)
    {iid : InputId} {tid : TokenId} {cp : parse.transaction.Checkpoint}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .checkpoint iid)
    (hret : (pref[idx]'hidx).ret = (hcall ▸ (.Ok tid : CallReturn (.checkpoint iid))))
    (htok : (pref[idx]'hidx).post.tokens tid = some cp) :
    ∃ (dPos lPos : Nat) (owner : Leap.Host.Occurrence.Activation σ.p)
      (r : Leap.Host.DrawRecord σ.p) (args : SessionArgs (pref[idx]'hidx).call)
      (out : SessionWriteback (pref[idx]'hidx).call args (pref[idx]'hidx).ret),
      (σ.log.map Leap.Host.Occurrence.Label.drawEvent)[dPos]? = some (some (.returned r)) ∧
      r.call.parent = owner.ticket ∧
      r.answer = some (UInt64.ofNat cp.owner.val) ∧
      σ.log[lPos]? = some ⟨owner, .leaveABI (pref[idx]'hidx).call args (pref[idx]'hidx).ret out⟩ ∧
      (projectLeaveReturns (σ.log.take lPos)).length = idx ∧
      dPos < lPos ∧ lPos < σ.log.length := by
  sorry

/-- Seam A2: cross-input owner freshness directly from `BoundaryReplay.draws σ.replay` +
`DrawReplay.ordered_return_owners_ne` (`Host/CheckpointLog.lean:236`). Works even when concurrent
checkpoints on distinct inputs return out of draw order. -/
theorem concurrent_owner_fresh {σ : ConcurrentRuntime} {idx : Nat} {st : HostState}
    {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {drawPos leavePos : Nat → Nat} {drawInput : Nat → InputId}
    {dPos : Nat} {r : Leap.Host.DrawRecord σ.p} {owner : U64}
    (htrack : ConcurrentDrawTracking σ idx st ownerOf ctr drawPos leavePos drawInput)
    (hret : (σ.log.map Leap.Host.Occurrence.Label.drawEvent)[dPos]? = some (some (.returned r)))
    (hans : r.answer = some (UInt64.ofNat owner.val))
    (hfresh : ∀ oid, oid < st.nextTokenEvent → drawPos oid ≠ dPos) :
    ∀ oid, oid < st.nextTokenEvent → ownerOf oid ≠ owner := by
  sorry

/-- Seam A3: per-input strict owner monotonicity (`ctr iid < cp.owner.val`) from
`DisjointLivePublic` (`Host/Concurrent.lean`) + `DrawHistory` (linearization inside call brackets)
+ `CheckpointDraws.bounds` (`Host/Checkpoint.lean:24`). -/
theorem same_input_owner_strict {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {drawPos leavePos : Nat → Nat} {drawInput : Nat → InputId}
    {iid : InputId} {tid : TokenId} {cp : parse.transaction.Checkpoint}
    (hconc : ExecToConcurrent b pref σ)
    (htrack : ConcurrentDrawTracking σ idx (endState (pref.take idx)) ownerOf ctr drawPos leavePos drawInput)
    (hcall : (pref[idx]'hidx).call = .checkpoint iid)
    (hret : (pref[idx]'hidx).ret = (hcall ▸ (.Ok tid : CallReturn (.checkpoint iid))))
    (htok : (pref[idx]'hidx).post.tokens tid = some cp) :
    ctr iid < cp.owner.val := by
  sorry

/-! #### Seam B: the polled budget and the declaration-checking loop (`check_declaration_loop`) -/

/-- Seam B0 (`limits.Budget.beat`): a `reached = none` post-state implies `b.reached = none` and
the beat returned `.Ok ()` (hence `b.reached.isSome → b'.reached.isSome`, though a later beat may
replace one reached limit with the other). -/
theorem budget_beat_ok_no_abort {b b' : limits.Budget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : limits.Budget.beat b = .ok (r, b')) :
    b'.reached = none → b.reached = none ∧ r = .Ok () := by
  intro hnone
  unfold limits.Budget.beat at hcall
  obtain ⟨⟨c, ct⟩, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases c
  · simp only [uncurry, Bool.false_eq_true, ↓reduceIte] at hcall
    split at hcall
    · obtain ⟨e, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      cases Result.ok_injective hcall
      simp at hnone
    · cases Result.ok_injective hcall
      exact ⟨hnone, rfl⟩
    · obtain ⟨i, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      cases Result.ok_injective hcall
      exact ⟨hnone, rfl⟩
  · simp only [uncurry, ↓reduceIte] at hcall
    obtain ⟨e, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
    simp at hnone

/-- Seam B1 (`limits.Budget.finish`): accepting verdict `.Ok ()` forces `b.reached = none` and
`r = .Ok ()` (since a reached limit overrides any `r` in `limits.rs:134`). -/
theorem budget_finish_ok {b : limits.Budget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hfin : limits.Budget.finish b r = .ok (.Ok ())) :
    b.reached = none ∧ r = .Ok () := by
  unfold limits.Budget.finish at hfin
  split at hfin
  · exact ⟨by assumption, Result.ok_injective hfin⟩
  · obtain ⟨e, -, hfin⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hfin
    cases Result.ok_injective hfin

/-- Seam B2 (physical frame of the derived `check_declaration_loop` core): any completed checking loop on replies
satisfying `CursorContractsOK`, whatever its cancellation and limit replies, preserves `TermsPhysOK`, `TermNamesIn`,
`TermsPrefix`, `StorePhysOK`, and `StorePoolEntryOK`, and yields `ErrorPhysOK` on `.Err`. -/
theorem declarationChecks_phys_frame {s₀ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store} {job : parse.Job}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep s₀ k g ctr)
    (hjobMem : job ∈ s₀.jobs.val)
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names) (htEq : TermsCellsEq t s₀.t)
    (hrows : EnvRows ev g.rows) (hen : EnvNamesIn g.rows (arenaLen ev.names))
    (hkeys : FlushNameKeysOK ev) (hnamesEq : NamesCellsEq ev s₀.env)
    (hst : StorePhysOK st t.scope ev.names) (hpool : StorePoolEntryOK s₀ g.rows st)
    (hgen : st.generation = none ∨ st.generation = some job.context.generation)
    (hctx : ContextNamesIn job.context ev.names)
    (hjobDecl : DeclNamesIn (arenaLen ev.names) job.decl ∧ job.decl.ty.val < termLen t.scope)
    (hjobVal : ∀ v, job.value = some v → v.val < termLen t.scope)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hrun : (Leap.Host.Generated.Body.Kernel.check.check_declaration_loop t ev job.context st job.decl job.value
      job.theorem job.limits).run q = .ok ((t', st', r), rest)) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' t'.scope ev.names ∧ StorePoolEntryOK s₀ g.rows st' ∧
    (∀ err, r = .Err err → ErrorPhysOK err ev.names) := by
  sorry

/-- Seam B3 (soundness of the derived `check_declaration_loop` core): an `.Ok ()` completion on replies satisfying
`CursorContractsOK`, whatever its cancellation and limit replies, discharges `Model.Checks`
via `budget_finish_ok` and `Flush.check_typed_sound` (which is parametric over `en.budget`). -/
theorem declarationChecks_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {t t' : term.Terms} {ev : env.Environment} {st st' : nbe.Store}
    {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapT : TermsPhysOK t ∧ TermNamesIn t ev.names ∧ TermsCellsEq t s.t)
    (hsnapE : EnvRows ev g.rows ∧ NamesCellsEq ev s.env ∧ FlushNameKeysOK ev)
    (hst : StorePoolEntryOK s g.rows st ∧ StorePhysOK st t.scope ev.names)
    (hgen : st.generation = none ∨ st.generation = some job.context.generation)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hrun : (Leap.Host.Generated.Body.Kernel.check.check_declaration_loop t ev job.context st job.decl job.value
      job.theorem job.limits).run q = .ok ((t', st', .Ok ()), rest)) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry

/-- Whether a `Model.Term` contains any `.strLit` subterm (used for string-literal admission in
`queryLoop_body_sim`). -/
def TermHasStrLit : Model.Term → Bool
  | .strLit _ => true
  | .app f a | .lam f a | .pi f a => TermHasStrLit f || TermHasStrLit a
  | .letE ty v b => TermHasStrLit ty || TermHasStrLit v || TermHasStrLit b
  | .proj _ _ a => TermHasStrLit a
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ => false

/-- Seam B4 (the `query_loop0_loop0` core soundness & frame): body-level simulation of the
live query loop under any cancellation and limit replies and `CursorContractsOK q`, on a
fresh `Store.with_verdicts` store (so `level_eqs`/`vals`/`pruned_cache` are empty and `native` is
authorized) and closed, string-literal-admitted query operand(s). Preserves `Rep`, `ArenasExtend`,
and `s'.env = s.env`, and on `.Ok ans` discharges `Model.Answers k.entries` directly. -/
theorem queryLoop_body_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {query : parse.query.Query} {n : Usize} {st : nbe.Store}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {ps : List Model.Name}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hquiesc : s.jobs.val = [])
    (hps : List.Forall₂ (DenotesName s) params.val ps) (hnd : ps.Nodup)
    (hstore : ∃ known vs,
      parse.Input.live_known s = .ok known ∧
      parse.Input.pooled_verdicts s known = .ok vs ∧
      nbe.Store.with_verdicts known vs = .ok st)
    (hqIn : match query with
      | .Whnf e | .Infer e =>
          e.val < termLen s.t.scope ∧ TermClosed s.t e ∧
          ∃ tm, DenotesTerm s e tm ∧ (s.string_package = true ∨ TermHasStrLit tm = false)
      | .DefEq a b =>
          a.val < termLen s.t.scope ∧ b.val < termLen s.t.scope ∧
          TermClosed s.t a ∧ TermClosed s.t b ∧
          ∃ ta tb, DenotesTerm s a ta ∧ DenotesTerm s b tb ∧
            (s.string_package = true ∨ (TermHasStrLit ta = false ∧ TermHasStrLit tb = false)))
    (hcur : Leap.Host.Transfer.CursorContractsOK q)
    (hrun : (Leap.Host.Generated.Body.Kernel.parse.query.Input.query_loop0_loop0 s params query n st).run q =
      .ok ((r, s'), rest)) :
    Rep s' k g ctr ∧ ArenasExtend s s' ∧ s'.env = s.env ∧
    (match query, r with
      | .Whnf e, .Ok (.Term res) =>
          ∃ tm resTm, DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
            Model.Answers k.entries (.whnf ps tm n.val) (.term resTm)
      | .Infer e, .Ok (.Term res) =>
          ∃ tm resTm, DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
            Model.Answers k.entries (.infer ps tm n.val) (.term resTm)
      | .DefEq a b, .Ok (.DefEq eq) =>
          ∃ ta tb, DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧
            Model.Answers k.entries (.defEq ps ta tb n.val) (.flag eq)
      | _, .Ok _ => False
      | _, .Err _ => True) := by
  sorry

/-! #### Seam C: worker delivery (`Work.run`) and the settlement of `flush` -/

/-- Cursor contract for the three `catch_worker` sites: every `.Ok` catch reply in `q` is what the caught closure's
derived core returns on an inner cursor satisfying `CursorContractsOK` (`worker_run` over `Cursor` ranges at
`_worker_entry_0`, over `Shared` ranges at `_worker_entry_1`, `recheck_run` at `_recheck_0`). -/
def WorkerCatchRepliesOK (q : Leap.Host.Cursor Leap.Host.Generated.signature) : Prop :=
  ∀ r ∈ q,
    match r with
    | ⟨.catchWorker_parse_worker_entry_0, arg, (.Ok out, p'), _⟩ =>
        ∃ qInner, Leap.Host.Transfer.CursorContractsOK qInner ∧
          (Leap.Host.Generated.Body.SiteSource.catchWorkerCursor arg.1 arg.2.1 arg.2.2).run qInner =
            .ok ((out, p'), [])
    | ⟨.catchWorker_parse_worker_entry_1, arg, (.Ok out, p'), _⟩ =>
        ∃ qInner, Leap.Host.Transfer.CursorContractsOK qInner ∧
          (Leap.Host.Generated.Body.SiteSource.catchWorkerShared arg.1 arg.2.1 arg.2.2).run qInner =
            .ok ((out, p'), [])
    | ⟨.catchWorker_parse_Input_recheck_0, arg, (.Ok out, p'), _⟩ =>
        ∃ qInner, Leap.Host.Transfer.CursorContractsOK qInner ∧
          (Leap.Host.Generated.Body.Kernel.parse.recheck_run.Insts.CoreOpsFunctionFnOncePairRecheckStateMut1ProgressPairOptionPairUsizeErrorDiagnosticStore.call_once
            arg.2.2 (arg.1, arg.2.1)).run qInner =
            .ok ((out, p'), [])
    | _ => True

/-- Host replay bridge: every reply cursor sliced from a replayed `ConcurrentRuntime` log
satisfies `CursorContractsOK` (directly from `SiteEffect` on `σ.replay`). -/
theorem boundaryReplay_cursorContractsOK {σ : ConcurrentRuntime}
    {owner : Leap.Host.Occurrence.Activation σ.p}
    {prior inner later : List (Leap.Host.Occurrence.Label sessionABI σ.p)}
    (hlog : σ.log = prior ++ inner ++ later) :
    Leap.Host.Transfer.CursorContractsOK (Leap.Host.Occurrence.cursorFor owner inner) := by
  sorry

/-- Seam C0a: a completed run of the derived `Work.run` core on work prepared for `batch` (its terms, environment,
store, jobs and order), on replies satisfying `CursorContractsOK` and `WorkerCatchRepliesOK`, delivers a
`WorkerOutcomeOK s₀ g.rows batch` outcome. -/
theorem work_run_outcome {s₀ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {batch : parse.Batch} {work : parse.Work}
    {outcome : Leap.Host.WorkerValue} {clean : Bool}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep s₀ k g ctr) (hinv : Model.Inv k)
    (hjobsSub : ∀ j ∈ batch.jobs.val, j ∈ s₀.jobs.val)
    (hrows : EnvRows batch.env g.rows) (hen : EnvNamesIn g.rows (arenaLen batch.env.names))
    (hkeys : FlushNameKeysOK batch.env) (hnamesEq : NamesCellsEq batch.env s₀.env)
    (hjobs : ∀ j ∈ batch.jobs.val, ContextNamesIn j.context batch.env.names ∧
      DeclNamesIn (arenaLen batch.env.names) j.decl ∧
      j.decl.ty.val < termLen s₀.t.scope ∧
      ∀ v, j.value = some v → v.val < termLen s₀.t.scope)
    (hwork : TermsPhysOK work.terms ∧ TermNamesIn work.terms batch.env.names ∧ TermsCellsEq work.terms s₀.t ∧
      work.env = batch.env ∧
      StorePhysOK work.store work.terms.scope batch.env.names ∧ StorePoolEntryOK s₀ g.rows work.store ∧
      work.jobs = batch.jobs ∧ work.order = batch.order)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcatch : WorkerCatchRepliesOK q)
    (hrun : (Leap.Host.Generated.Body.Kernel.parse.Work.run work).run q = .ok ((outcome, clean), rest)) :
    WorkerOutcomeOK s₀ g.rows batch outcome := by
  sorry

/-- Seam C0b: combines `work_run_outcome` (C0a), `Seam B`, `Flush.dispatch_batch_phys_frame`,
`Flush.settle_batch_sound`, and `Flush.clique_complete_sound` to discharge `k.FlushOK` and exact
arena preservation on `.Ok ()` for the derived `flush` core on any slice `q₂` of `cursorFor owner inner` with
arbitrary suffix `rest` (covering `flush`, `checkpoint`, `commitCp`, and all three query arms). -/
theorem dispatch_bodyEq_worker_entries {b : BuildIdentity} {pref : RustPrefix}
    {σ : ConcurrentRuntime} {idx : Nat} (hidx : idx < pref.length)
    {inp inp' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q₁ q₂ rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hconc : ExecToConcurrent b pref σ)
    (hrep : Rep inp k g ctr) (hinv : Model.Inv k)
    (hbody : ∃ (owner : Leap.Host.Occurrence.Activation σ.p)
      (prior inner later : List (Leap.Host.Occurrence.Label sessionABI σ.p))
      (args : SessionArgs (pref[idx]'hidx).call)
      (out : SessionWriteback (pref[idx]'hidx).call args (pref[idx]'hidx).ret),
      σ.log = prior ++ ⟨owner, .enterABI (pref[idx]'hidx).call args⟩ ::
        (inner ++ ⟨owner, .leaveABI (pref[idx]'hidx).call args (pref[idx]'hidx).ret out⟩ :: later) ∧
      Leap.Host.Occurrence.cursorFor owner inner = q₁ ++ q₂ ∧
      (Leap.Host.Generated.Body.Kernel.parse.Input.flush inp).run q₂ = .ok ((r, inp'), rest)) :
    r = .Ok () → k.FlushOK ∧ ArenasExtend inp inp' ∧ ArenasExtend inp' inp ∧ inp'.jobs.val = [] := by
  sorry

/-- Seam C1: combines `dispatch_bodyEq_worker_entries` with `Flush.settle_batch_phys_frame` and
`Flush.settle_batch_sound` to lift the `flush` core on any slice `q₂` of `cursorFor owner inner` (with
arbitrary suffix `rest`) to `Model.Step.flush` / `flushRefused` and `Rep` / `RepFailed`. -/
theorem flush_bodyEq_worker_deliveries {b : BuildIdentity} {pref : RustPrefix}
    {σ : ConcurrentRuntime} {idx : Nat} (hidx : idx < pref.length)
    {inp inp' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q₁ q₂ rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hconc : ExecToConcurrent b pref σ)
    (hrep : Rep inp k g ctr) (hinv : Model.Inv k)
    (hbody : ∃ (owner : Leap.Host.Occurrence.Activation σ.p)
      (prior inner later : List (Leap.Host.Occurrence.Label sessionABI σ.p))
      (args : SessionArgs (pref[idx]'hidx).call)
      (out : SessionWriteback (pref[idx]'hidx).call args (pref[idx]'hidx).ret),
      σ.log = prior ++ ⟨owner, .enterABI (pref[idx]'hidx).call args⟩ ::
        (inner ++ ⟨owner, .leaveABI (pref[idx]'hidx).call args (pref[idx]'hidx).ret out⟩ :: later) ∧
      Leap.Host.Occurrence.cursorFor owner inner = q₁ ++ q₂ ∧
      (Leap.Host.Generated.Body.Kernel.parse.Input.flush inp).run q₂ = .ok ((r, inp'), rest)) :
    ∃ k' g',
      Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend inp inp' ∧
      (r = .Ok () → k' = k.flushed ∧ ArenasExtend inp' inp ∧
        inp'.jobs.val = [] ∧ Rep inp' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed inp' k' g' ctr) := by
  sorry

/-- On a poisoned input (`RepFailed`), the `flush` core short-circuits at `transaction_ready` without
reading any cursor entries or mutating `inp`. -/
theorem flush_body_failed_sim {inp inp' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hfail : RepFailed inp k g ctr)
    (hcore : (Leap.Host.Generated.Body.Kernel.parse.Input.flush inp).run q = .ok ((r, inp'), rest)) :
    (∃ err, r = .Err err) ∧ inp' = inp ∧ rest = q := by
  sorry

/-! #### Declare cursor bridges and effectful `BodyEq` core-lifting corollaries -/

/-- Body-level deferred `install` simulation (the `install` core): replaces the opaque
`limits.Limits.declaring` call with the cursor-supplied `Limits` value (which `RepJobs` leaves
unconstrained), establishing the same post-state as `Declare.install_deferred_sim`. -/
theorem install_body_deferred_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm fp : Bool}
    {d : Model.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInstallInput s rawRow val isThm d)
    (hfp : fp = true → isThm = true)
    (hnotImm : ¬ Model.Immediate d)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcall : (Leap.Host.Generated.Body.Kernel.parse.Input.install s rawRow val isThm fp).run q =
      .ok ((r, s'), rest)) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ sp rs g',
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries d rs ∧
        Rep s' { k with entries := k.entries ++ [⟨d, rs, false, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  sorry

/-- Layered-side bridge from the `declare` core on `.Inductive block` to the 11-function
`save_decls` reply chain (`Inductive.declareReply`): under `Rep` (which carries `InputUnpacked`,
`ViewsIdle` with `views.owners.base = none`, and `freshBase` with `scope.hints.packed = none`, so
all mapped-page `Pages.get` / `OnceLock` / `Mutex` paths are dead), witnesses `reply` at the single
environment where `save_decls` runs (and `deviceReply` elsewhere), avoiding any `ArcGetMutIsModel`
premise. -/
theorem declare_body_inductive_to_declareReply {inp inp' : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep inp k g ctr)
    (hcore : (Leap.Host.Generated.Body.Kernel.declaration.Input.declare inp (.Inductive block)).run q = .ok ((r, inp'), rest))
    (hq : Leap.Host.Transfer.CursorContractsOK q) :
    ∃ reply : env.Environment → DeclMapReply,
      (∀ ev, ArcReplyOK ev.decls (reply ev)) ∧
      declareReply reply inp (.Inductive block) = .ok (r, inp') := by
  sorry

/-- Body-level `newInput` simulation (the `Input::new` core): under `CursorContractsOK q`
(no `ArcGetMutIsModel`), a newly created `parse.Input` satisfies `Rep s Model.K.init` and
`meaningOfInput s = defaultMeaning`. -/
theorem inputNew_body_rep_sim {threads : NonZeroUsize} {s : parse.Input}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcore : (Leap.Host.Generated.Body.Kernel.parse.Input.new threads).run q = .ok (s, rest)) :
    Rep s Model.K.init ⟨fun _ => none, []⟩ 0 ∧ meaningOfInput s = defaultMeaning := by
  sorry

/-- On a poisoned input (`RepFailed`), the `declare` core short-circuits at `transaction_ready` without
mutating `inp`. -/
theorem declare_body_failed_sim {inp inp' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : declaration.Declaration} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hfail : RepFailed inp k g ctr)
    (hcore : (Leap.Host.Generated.Body.Kernel.declaration.Input.declare inp d).run q = .ok ((r, inp'), rest)) :
    (∃ err, r = .Err err) ∧ inp' = inp := by
  sorry

/-- The non-inductive `declare` core simulation under `Rep` and `CursorContractsOK q`
(bridging `identical_redeclaration`, `install_immediate`, `install_body_deferred_sim`,
`mutual_definition_block`, and `quotient_declare` without `ArcGetMutIsModel`). -/
theorem declare_body_nonInductive_sim {inp inp' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep inp k g ctr) (hinv : Model.Inv k) (hsq : StandardQuots k.entries)
    (hnotInd : ∀ blk, raw ≠ .Inductive blk)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcore : (Leap.Host.Generated.Body.Kernel.declaration.Input.declare inp raw).run q = .ok ((r, inp'), rest)) :
    ArenasExtend inp inp' ∧
    (r = .Ok () →
      ∃ d k' g',
        DenotesDeclaration inp raw d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧
        Rep inp' k' g' ctr) ∧
    (∀ err, r = .Err err →
      ∃ k' g', (∃ d, Model.Step k (.declare d) .err k') ∧
        (k'.failed = false → Rep inp' k' g' ctr) ∧
        (k'.failed = true → RepFailed inp' k' g' ctr)) := by
  sorry

/-- The `checkpoint` core decomposition: splits the `checkpoint` core into `transaction_ready`,
the `flush` core on a prefix of `q`, a single `.draw_parse_transaction_Input_checkpoint` reply `drawAns`,
and the `checkpoint_after_flush` core. -/
theorem checkpoint_body_decompose {inp inp' : parse.Input}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hcore : (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint inp).run q = .ok ((r, inp'), rest)) :
    (inp.transaction_failed = true ∧ (∃ err, r = .Err err) ∧ inp' = inp ∧ rest = q) ∨
    (inp.transaction_failed = false ∧
      ∃ rFlush inp₁ q₁,
        (Leap.Host.Generated.Body.Kernel.parse.Input.flush inp).run q = .ok ((rFlush, inp₁), q₁) ∧
        match rFlush with
        | .Err err => r = .Err err ∧ inp' = inp₁ ∧ rest = q₁
        | .Ok () =>
            ∃ a drawAns ticket q₂,
              q₁ = ⟨.draw_parse_transaction_Input_checkpoint, a, drawAns, ticket⟩ :: q₂ ∧
              (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint_after_flush inp₁ drawAns).run q₂ =
                .ok ((r, inp'), rest)) := by
  sorry

/-- The `checkpoint_after_flush` core simulation on a flushed unpoisoned input (`s.jobs.val = []`) under
`CursorContractsOK q`: when `drawAns = some owner` with `ctr < owner.val`, opens the checkpoint
mark and advances `ctr` to `owner.val`; when `drawAns = none` (exhausted), refuses without
poisoning. -/
theorem checkpointAfterFlush_body_rep_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {drawAns : Option U64} {tid : TokenId}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep s k g ctr) (hquiesc : s.jobs.val = [])
    (hown : ∀ owner, drawAns = some owner → ctr < owner.val)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcore : (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s drawAns).run q =
      .ok ((r, s'), rest)) :
    ArenasExtend s s' ∧
    (∀ cp, r = .Ok cp →
      ∃ e0,
        let m : SavedMark := ⟨s', cp, tid, e0, g.rows⟩
        drawAns = some cp.owner ∧
        ArenasExtend s' s ∧
        Rep s' { k with marks := k.entries.length :: k.marks } { g with marks := m :: g.marks }
          cp.owner.val) ∧
    (∀ err, r = .Err err → Rep s' k g ctr ∧ ArenasExtend s' s) := by
  sorry

/-- The `commit_checkpoint` core simulation after `owns_checkpoint` and the `flush` core: on an unowned input it
refuses at `owns_checkpoint`, and on a poisoned one inside `flush` at `transaction_ready`, both without mutating `s`;
otherwise, on an owned innermost mark `m`, flushes via the
`flush` core and closes the journal frame under `CursorContractsOK`, restoring `Rep` at `krest`. With no view open the
module-closing check reads only `views.current` and does not refuse. -/
theorem commit_body_decompose {inp inp' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hview : inp.views.current = none)
    (hcore : (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.commit_checkpoint inp cp).run q = .ok ((r, inp'), rest)) :
    ((inp.transaction_failed = true ∨ inp.transaction ≠ some cp.owner) ∧
      (∃ err, r = .Err err) ∧ inp' = inp ∧ rest = q) ∨
    (inp.transaction_failed = false ∧ inp.transaction = some cp.owner ∧
      ∃ rFlush inp₁ q₁,
        (Leap.Host.Generated.Body.Kernel.parse.Input.flush inp).run q = .ok ((rFlush, inp₁), q₁) ∧
        match rFlush with
        | .Err err => r = .Err err ∧ inp' = inp₁ ∧ rest = q₁
        | .Ok () =>
            ∀ m mrest cut krest,
              Rep inp₁ { k with marks := cut :: krest } ⟨g.rows, m :: mrest⟩ ctr →
              inp₁.jobs.val = [] → m.cp = cp →
              Leap.Host.Transfer.CursorContractsOK q₁ →
              r = .Ok () ∧ ArenasExtend inp₁ inp' ∧
                Rep inp' { k with marks := krest } ⟨g.rows, mrest⟩ ctr) := by
  sorry

/-- The `rollback` core simulation on an owned innermost checkpoint `m` (from either `Rep`
or `RepFailed`) under `CursorContractsOK q` (without `ArcGetMutIsModel`). -/
theorem rollback_body_owned_sim {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {restMarks : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: restMarks⟩ ctr)
    (hc : RepCachesFailed s)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcore : (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.rollback s m.cp).run q = .ok ((.Ok (), s'), rest)) :
    Rep s' ⟨k.entries.take cut, krest, false⟩ ⟨m.rowsC, restMarks⟩ ctr ∧
    ArenasExtend m.inpC s' ∧ ArenasExtend s' m.inpC := by
  sorry

/-- The `rollback` core on a non-owned checkpoint returns `.Err` without mutating `s`. -/
theorem rollback_body_wrong_owner_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint} {err : error_ast.Error error.Diagnostic}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hm : RepMarks s k g ctr)
    (hnot : ∀ m restMarks, g.marks = m :: restMarks → m.cp.owner ≠ cp.owner)
    (hcore : (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.rollback s cp).run q = .ok ((.Err err, s'), rest)) :
    s' = s := by
  sorry

/-- Body-level query core decomposition: the query first validates its name and term handles (`query.rs:54-66`) and
refuses an invalid one with the input and cursor unchanged; otherwise it splits into `transaction_ready`, the `flush`
core on a prefix of `q`, and the `query_loop0_loop0` core (discharged by Seam B4 `queryLoop_body_sim`). -/
theorem query_body_decompose {inp inp' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {query : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep inp k g ctr) (hinv : Model.Inv k)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcore : (Leap.Host.Generated.Body.Kernel.parse.query.Input.query inp params query n).run q =
      .ok ((r, inp'), rest)) :
    (∃ err, r = .Err err ∧ inp' = inp ∧ rest = q) ∨
    ∃ rFlush inp₁ q₁,
      (Leap.Host.Generated.Body.Kernel.parse.Input.flush inp).run q = .ok ((rFlush, inp₁), q₁) ∧
      match rFlush with
      | .Err err => r = .Err err ∧ inp' = inp₁ ∧ rest = q₁
      | .Ok () =>
          Rep inp₁ k.flushed g ctr → inp₁.jobs.val = [] →
          ArenasExtend inp₁ inp' ∧ inp'.env = inp₁.env ∧ Rep inp' k.flushed g ctr ∧
          (match query, r with
            | .Whnf e, .Ok (.Term res) =>
                ∃ ps tm resTm,
                  List.Forall₂ (DenotesName inp') params.val ps ∧ ps.Nodup ∧
                  DenotesTerm inp' e tm ∧ DenotesTerm inp' res resTm ∧
                  Model.Answers k.flushed.entries (.whnf ps tm n.val) (.term resTm)
            | .Infer e, .Ok (.Term res) =>
                ∃ ps tm resTm,
                  List.Forall₂ (DenotesName inp') params.val ps ∧ ps.Nodup ∧
                  DenotesTerm inp' e tm ∧ DenotesTerm inp' res resTm ∧
                  Model.Answers k.flushed.entries (.infer ps tm n.val) (.term resTm)
            | .DefEq a b, .Ok (.DefEq eq) =>
                ∃ ps ta tb,
                  List.Forall₂ (DenotesName inp') params.val ps ∧ ps.Nodup ∧
                  DenotesTerm inp' a ta ∧ DenotesTerm inp' b tb ∧
                  Model.Answers k.flushed.entries (.defEq ps ta tb n.val) (.flag eq)
            | _, .Ok _ => False
            | _, .Err _ => True) := by
  sorry

/-- Combined post-step witness of one simulated `CallEvent` together with updated
`ConcurrentDrawTracking` at `idx + 1` for the inductive trace step. -/
def StepSimTrackPost (σ : ConcurrentRuntime) (idx : Nat) (st : HostState) (ev : CallEvent)
    (msPre msPost : InputId → Meaning)
    (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : InputId → Nat) : Prop :=
  ∃ (k' : InputId → Model.K) (g' : InputId → RepGhost)
    (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat)
    (drawPos' leavePos' : Nat → Nat) (drawInput' : Nat → InputId),
    StepSimStep st ev msPre msPost k g tids ownerOf ctr k' g' tids' ownerOf' ctr' ∧
    ConcurrentDrawTracking σ (idx + 1) ev.post ownerOf' ctr' drawPos' leavePos' drawInput'

/-- Concurrent core-lifting lemma for `newInput` (the `Input::new` core on `σ.replay`). -/
theorem bodyEq_newInput_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {threads : NonZeroUsize}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .newInput threads)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for `declare` (the `declare` core on `σ.replay`, combining
`install_body_deferred_sim`, `declare_body_inductive_to_declareReply`, `Inductive.declare_body_sim`,
and `Declare.{identical_redeclaration_sound,install_immediate_sim,mutual_definition_block_sim,
quotient_declare_sim}`). -/
theorem bodyEq_declare_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {d : declaration.Declaration}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .declare iid d)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for `flush` (the `flush` core on `σ.replay` via Seam C). -/
theorem bodyEq_flush_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .flush iid)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for `checkpoint` (the `checkpoint` core on `σ.replay` via Seams A & C),
extending `ConcurrentDrawTracking` to `idx + 1`. -/
theorem bodyEq_checkpoint_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {drawPos leavePos : Nat → Nat} {drawInput : Nat → InputId}
    {iid : InputId}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .checkpoint iid)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (htrack : ConcurrentDrawTracking σ idx (endState (pref.take idx)) ownerOf ctr drawPos leavePos drawInput)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimTrackPost σ idx (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for `commitCp` (the `commit_checkpoint` core on `σ.replay` via Seam C). -/
theorem bodyEq_commit_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {tid : TokenId}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .commitCp iid tid)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for `rollbackCp` (the `rollback` core on `σ.replay`). -/
theorem bodyEq_rollback_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {tid : TokenId}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .rollbackCp iid tid)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for the three query arms (the `whnf_under`, `infer_under`, `is_def_eq_under` cores
on `σ.replay` via Seam C). -/
theorem bodyEq_query_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : match (pref[idx]'hidx).call with
      | .whnfUnder .. | .inferUnder .. | .defEqUnder .. => True
      | _ => False)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Full single-step concurrent simulation at index `idx < pref.length` of `ExecToConcurrent b pref σ`:
dispatches lifted arms via `ExecToConcurrent.to_bodyEq` + `bodyEq_pure_to_sourceEq` + `stepGraph_sim`
and effectful arms via Seams A–C above, carrying `ConcurrentDrawTracking` forward to `idx + 1`. -/
theorem execToConcurrent_step_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {drawPos leavePos : Nat → Nat} {drawInput : Nat → InputId}
    (hconc : ExecToConcurrent b pref σ)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (htrack : ConcurrentDrawTracking σ idx (endState (pref.take idx)) ownerOf ctr drawPos leavePos drawInput)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimTrackPost σ idx (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-! #### Checkpoint-history tracking for `Readable.restored` -/

/-- Links every open `SavedMark` in `(g iid).marks` at prefix index `i` back to the exact earlier
`Ok` `checkpoint` event `j < i` in `tr` that created it, with `meaningOfInput m.inpC = ms j iid`. -/
def MarksMatchTranscript (tr : Transcript) (ms : Nat → InputId → Meaning)
    (g : InputId → RepGhost) (i : Nat) : Prop :=
  ∀ iid m, m ∈ (g iid).marks →
    ∃ j < i, tr[j]? = some ⟨.checkpoint iid, .Ok m.tokenId⟩ ∧
      meaningOfInput m.inpC = ms j iid

/-- Every retained frame keeps or advances the host's checkpoint event counter. -/
theorem retainedFrame_nextTokenEvent_le {ev : CallEvent} {w : ArmWitness ev.call}
    (h : RetainedFrame ev w) : ev.pre.nextTokenEvent ≤ ev.post.nextTokenEvent := by
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  change pre.nextTokenEvent ≤ post.nextTokenEvent
  cases c with
  | newInput => obtain ⟨-, -, -, -, h, -⟩ := h; exact h.ge
  | strName | whnfUnder | inferUnder | defEqUnder =>
    obtain ⟨⟨inp, inp'⟩, _⟩ := w; obtain ⟨-, -, -, -, h, -⟩ := h; exact h.ge
  | numName | level | node | flush | viewOp | releaseMem | takeRelease =>
    obtain ⟨inp, inp'⟩ := w; obtain ⟨-, -, -, -, h, -⟩ := h; exact h.ge
  | inspect => obtain ⟨-, -, -, -, h, -⟩ := h; exact h.ge
  | declare => obtain ⟨inp, inp'⟩ := w; obtain ⟨-, -, -, -, -, -, h, -⟩ := h; exact h.ge
  | commitCp | rollbackCp =>
    obtain ⟨inp, inp', cp⟩ := w; obtain ⟨-, -, -, -, -, -, h, -⟩ := h; exact h.ge
  | checkpoint =>
    obtain ⟨inp, inp', rawRet⟩ := w
    obtain ⟨-, hm⟩ := h
    cases rawRet <;> cases ret
    · obtain ⟨-, -, -, -, h, -⟩ := hm; omega
    · exact hm.elim
    · exact hm.elim
    · obtain ⟨-, -, -, -, h, -⟩ := hm; exact h.ge

/-- An `Ok` checkpoint returns the token of the current checkpoint event and advances the counter. -/
theorem retainedFrame_checkpoint_ok {ev : CallEvent} {w : ArmWitness ev.call} {iid : InputId}
    {tid : TokenId} (heq : (⟨ev.call, ev.ret⟩ : Event) = ⟨.checkpoint iid, .Ok tid⟩)
    (h : RetainedFrame ev w) :
    tid = (ev.pre.nextTokenEvent, 0) ∧ ev.post.nextTokenEvent = ev.pre.nextTokenEvent + 1 := by
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  simp only [Event.mk.injEq] at heq
  obtain ⟨rfl, hret⟩ := heq
  obtain rfl := eq_of_heq hret
  obtain ⟨inp, inp', rawRet⟩ := w
  obtain ⟨-, hm⟩ := h
  cases rawRet with
  | Ok cp => obtain ⟨h1, -, -, -, h2, -⟩ := hm; exact ⟨h1, h2⟩
  | Err _ => exact hm.elim

/-- Along an `ExecToConcurrent` prefix the host's checkpoint event counter never decreases. -/
theorem execToConcurrent_nextTokenEvent_mono {b : BuildIdentity} {pref : RustPrefix}
    {σ : ConcurrentRuntime} (hconc : ExecToConcurrent b pref σ) {a c : Nat} (hac : a ≤ c)
    (hc : c ≤ pref.length) :
    (endState (pref.take a)).nextTokenEvent ≤ (endState (pref.take c)).nextTokenEvent := by
  induction c, hac using Nat.le_induction with
  | base => exact le_rfl
  | succ c hac ih =>
    have hk : c < pref.length := by omega
    obtain ⟨w, -, hframe, hret, -⟩ := hconc.to_bodyEq hk
    have h1 := retainedFrame_nextTokenEvent_le hret
    rw [endState_take_succ hk]
    have h2 := hframe.2.2.2.1
    omega

/-- Distinct `Ok` `checkpoint` events in a `ExecToConcurrent` transcript return distinct `TokenId`s
(because `nextTokenEvent` strictly increases on each `Ok` `checkpoint` and `tid = (nextTokenEvent, 0)`). -/
theorem checkpoint_token_unique {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hconc : ExecToConcurrent b pref σ) :
    let tr : Transcript := pref.map fun ev => ⟨ev.call, ev.ret⟩
    ∀ (j₁ j₂ : Nat) iid₁ iid₂ tid,
      tr[j₁]? = some (⟨.checkpoint iid₁, .Ok tid⟩ : Event) →
      tr[j₂]? = some (⟨.checkpoint iid₂, .Ok tid⟩ : Event) →
      j₁ = j₂ := by
  intro tr
  have hpt : ∀ j iid tid, tr[j]? = some (⟨.checkpoint iid, .Ok tid⟩ : Event) →
      ∃ hj : j < pref.length,
        tid = ((endState (pref.take j)).nextTokenEvent, 0) ∧
        (endState (pref.take (j + 1))).nextTokenEvent =
          (endState (pref.take j)).nextTokenEvent + 1 := by
    intro j iid tid h
    simp only [tr, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨ev, hev, heq⟩ := h
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hev
    refine ⟨hj, ?_⟩
    obtain ⟨w, -, hframe, hret, -⟩ := hconc.to_bodyEq hj
    have hpre := hframe.2.2.2.1
    rw [endState_take_succ hj, ← hpre]
    exact retainedFrame_checkpoint_ok heq hret
  intro j₁ j₂ iid₁ iid₂ tid h₁ h₂
  obtain ⟨hj₁, ht₁, hs₁⟩ := hpt j₁ iid₁ tid h₁
  obtain ⟨hj₂, ht₂, hs₂⟩ := hpt j₂ iid₂ tid h₂
  have hN : (endState (pref.take j₁)).nextTokenEvent = (endState (pref.take j₂)).nextTokenEvent :=
    congrArg Prod.fst (ht₁.symm.trans ht₂)
  rcases Nat.lt_trichotomy j₁ j₂ with hlt | heq | hlt
  · have := execToConcurrent_nextTokenEvent_mono hconc (a := j₁ + 1) (c := j₂) hlt (by omega)
    omega
  · exact heq
  · have := execToConcurrent_nextTokenEvent_mono hconc (a := j₂ + 1) (c := j₁) hlt (by omega)
    omega

/-- Discharges `Readable.restored` at step `i` from `MarksMatchTranscript`, `checkpoint_token_unique`,
and `StepSimPost`'s rollback witness (`ms (i + 1) iid = meaningOfInput m.inpC`). -/
theorem readable_restored_of_marks {tr : Transcript} {ms : Nat → InputId → Meaning}
    {g : InputId → RepGhost} {i j : Nat} {ev : Event} {iid : InputId} {tid : TokenId}
    {m : SavedMark} {rest : List SavedMark}
    (huniq : ∀ (j₁ j₂ : Nat) iid₁ iid₂ t,
      tr[j₁]? = some (⟨.checkpoint iid₁, .Ok t⟩ : Event) →
      tr[j₂]? = some (⟨.checkpoint iid₂, .Ok t⟩ : Event) → j₁ = j₂)
    (hmarks : MarksMatchTranscript tr ms g i)
    (hev : ev = ⟨.rollbackCp iid tid, .Ok ()⟩)
    (hroll : ev.RollsBackTo tr j)
    (hhead : (g iid).marks = m :: rest) (htid : m.tokenId = tid)
    (hpost : ms (i + 1) iid = meaningOfInput m.inpC) :
    ms (i + 1) ev.input = ms j ev.input := by
  subst hev
  obtain ⟨j', -, hj', hmean⟩ := hmarks iid m (by rw [hhead]; exact List.mem_cons_self ..)
  obtain ⟨⟨c, r⟩, hcp, hmatch⟩ := hroll
  cases c with
  | checkpoint iid' =>
    cases r with
    | Ok tid' =>
      obtain ⟨rfl, rfl⟩ := hmatch
      obtain rfl := huniq j j' iid' iid' tid' hcp (by rw [hj', htid])
      change ms (i + 1) iid' = ms j iid'
      rw [hpost, hmean]
    | Err _ => exact hmatch.elim
  | _ => exact hmatch.elim

/-- `ModelEventSim` at index `i` depends only on `ms i iid` and `ms (i + 1) iid`. -/
theorem modelEventSim_congr {ms₁ ms₂ : Nat → InputId → Meaning} {iid : InputId} {i : Nat}
    {ev : Event} {k k' : Model.K} {tids tids' : List TokenId}
    (h₀ : ms₁ i iid = ms₂ i iid) (h₁ : ms₁ (i + 1) iid = ms₂ (i + 1) iid)
    (hsim : ModelEventSim ms₁ iid i ev k k' tids tids') :
    ModelEventSim ms₂ iid i ev k k' tids tids' := by
  unfold ModelEventSim at hsim ⊢
  rw [← h₀, ← h₁]
  exact hsim

/-- `StepSimStep` preserves `MeaningMatchesState` from `st` / `msPre` to `ev.post` / `stepMeaningPost`. -/
theorem meaningMatchesState_step {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k k' : InputId → Model.K} {g g' : InputId → RepGhost}
    {tids tids' : InputId → List TokenId} {ownerOf ownerOf' : Nat → U64}
    {ctr ctr' : InputId → Nat}
    (hms : MeaningMatchesState st msPre)
    (hnext : st.nextInputId ≤ ev.post.nextInputId)
    (hstep : StepSimStep st ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr k' g' tids' ownerOf' ctr') :
    MeaningMatchesState ev.post (stepMeaningPost msPre ev.post) := by
  sorry

/-- `StepSimStep` preserves `MarksMatchTranscript` from prefix index `i` to `i + 1`. -/
theorem marksMatchTranscript_step {tr : Transcript} {ms : Nat → InputId → Meaning}
    {st : HostState} {ev : CallEvent} {i : Nat}
    {k k' : InputId → Model.K} {g g' : InputId → RepGhost}
    {tids tids' : InputId → List TokenId} {ownerOf ownerOf' : Nat → U64}
    {ctr ctr' : InputId → Nat}
    (htr : tr[i]? = some ⟨ev.call, ev.ret⟩)
    (hmarks : MarksMatchTranscript tr ms g i)
    (hstep : StepSimStep st ev (ms i) (ms (i + 1))
      k g tids ownerOf ctr k' g' tids' ownerOf' ctr') :
    MarksMatchTranscript tr ms g' (i + 1) := by
  sorry

/-- Prefix induction invariant for `execToConcurrent_trace_sim`: carries `(HostSim,
ConcurrentDrawTracking, MeaningMatchesState, MarksMatchTranscript)`, per-step `StepReadable`, and
`ModelEventSim` across every prefix `0 .. n ≤ pref.length` via `execToConcurrent_step_sim`. -/
theorem execToConcurrent_prefix_inv {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hconc : ExecToConcurrent b pref σ) (n : Nat) (hn : n ≤ pref.length) :
    let tr : Transcript := pref.map fun ev => ⟨ev.call, ev.ret⟩
    let ms := meaningAt (fun i => endState (pref.take i))
    ∃ (k : Nat → InputId → Model.K) (g : Nat → InputId → RepGhost)
      (tids : Nat → InputId → List TokenId) (ownerOf : Nat → Nat → U64)
      (ctr : Nat → InputId → Nat) (drawPos leavePos : Nat → Nat) (drawInput : Nat → InputId),
      (∀ iid, k 0 iid = Model.K.init ∧ tids 0 iid = []) ∧
      HostSim (endState (pref.take n)) (k n) (g n) (tids n) (ownerOf n) (ctr n) ∧
      ConcurrentDrawTracking σ n (endState (pref.take n)) (ownerOf n) (ctr n) drawPos leavePos drawInput ∧
      (∀ i ≤ n, MeaningMatchesState (endState (pref.take i)) (ms i)) ∧
      MarksMatchTranscript tr ms (g n) n ∧
      (∀ i (hi : i < n) ev, tr[i]? = some ev →
        StepReadable (ms i) (ms (i + 1)) ev ∧
        (∀ iid, ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) ∧
        (∀ j, ev.RollsBackTo tr j → ms (i + 1) ev.input = ms j ev.input)) := by
  sorry

/-- Full trace simulation for any `ExecPinnedConcurrent b pref`: constructs the freeze-on-drop
meaning sequence `ms := meaningAt (fun i => endState (pref.take i))` together with per-input
`Model.K` and `TokenId` trajectories satisfying `Readable tr ms` and `ModelEventSim` at every
event index. -/
theorem execToConcurrent_trace_sim {b : BuildIdentity} {pref : RustPrefix}
    (hrun : ExecPinnedConcurrent b pref) :
    let tr : Transcript := pref.map fun ev => ⟨ev.call, ev.ret⟩
    let ms := meaningAt (fun i => endState (pref.take i))
    Readable tr ms ∧
    ∃ (k : Nat → InputId → Model.K) (tids : Nat → InputId → List TokenId),
      (∀ iid, k 0 iid = Model.K.init ∧ tids 0 iid = []) ∧
      (∀ i ev iid, tr[i]? = some ev →
        ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) := by
  sorry

end Layered.Stateful
