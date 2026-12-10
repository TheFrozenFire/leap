import Layered.Stateful.StepSim
import LeapRefinement.Host.Generated.Bodies
import LeapRefinement.Host.Transfer.Exclusive
import LeapRefinement.Host.RunDraws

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
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  cases c with
  | inspect iid op =>
    cases op <;> first | exact (hpure : False).elim | exact liftCore_ok hbody
  | takeRelease iid =>
    obtain ⟨inp, inp'⟩ := w
    exact liftCore_ok hbody
  | _ => exact (hpure : False).elim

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

/-- A returning consuming bind returns through both halves. -/
theorem bindCore_ok {α β : Type} {f : Leap.Host.Core Leap.Host.Generated.signature α}
    {g : α → Leap.Host.Core Leap.Host.Generated.signature β} {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    {v : β} (h : Leap.Host.bindCore f g q = .ok (v, rest)) : ∃ x mid, f q = .ok (x, mid) ∧ g x mid = .ok (v, rest) := by
  unfold Leap.Host.bindCore at h
  obtain ⟨⟨x, mid⟩, h1, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact ⟨x, mid, h1, h2⟩

/-- A lifted body returns its value and reads no reply. -/
theorem body_lift_ok {α : Type} {v : Result α} {q rest : Leap.Host.Cursor Leap.Host.Generated.signature} {x : α}
    (h : (Leap.Host.Occurrence.Body.lift v).eval (Leap.Host.Occurrence.Body.lift v).entry q = .ok (x, rest)) :
    v = .ok x ∧ rest = q := by
  have h' : Leap.Host.liftCore (σ := Leap.Host.Generated.signature) v q = .ok (x, rest) := by
    rw [← Leap.Host.Occurrence.Body.lift_eval]; exact h
  unfold Leap.Host.liftCore at h'
  obtain ⟨y, hy, he⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h'
  cases Prod.mk.inj (Result.ok_injective he) with
  | intro h1 h2 => subst h1; subst h2; exact ⟨hy, rfl⟩

/-- A read body takes exactly the next reply, at its site and argument. -/
theorem body_read_ok {k : Leap.Host.Generated.Site} {arg : Leap.Host.Generated.Arg k}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature} {v : Leap.Host.Generated.Reply k}
    (h : (Leap.Host.Occurrence.Body.read k arg).eval (Leap.Host.Occurrence.Body.read k arg).entry q = .ok (v, rest)) :
    ∃ t, q = ⟨k, arg, v, t⟩ :: rest := by
  have h' : Leap.Host.takeReply (σ := Leap.Host.Generated.signature) k arg q = .ok (v, rest) := by
    rw [← Leap.Host.Occurrence.Body.read_eval]; exact h
  exact (Leap.Host.takeReply_ok_iff k arg v q rest).1 h'

/-- The `checkpoint` core decomposition: the `flush` core on a prefix of `q`, then on `Ok` one checkpoint counter
update (`.atomicUpdate`) whose reply denotes the drawn identity `drawAns`, then the `checkpoint_after_flush` core. -/
theorem checkpoint_body_decompose {inp inp' : parse.Input}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hcore : (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint inp).run q = .ok ((r, inp'), rest)) :
    ∃ rFlush inp₁ q₁,
      (Leap.Host.Generated.Body.Kernel.parse.Input.flush inp).run q = .ok ((rFlush, inp₁), q₁) ∧
      match rFlush with
      | .Err err => r = .Err err ∧ inp' = inp₁ ∧ rest = q₁
      | .Ok () =>
          ∃ a v ticket q₂ drawAns,
            q₁ = ⟨.atomicUpdate, a, v, ticket⟩ :: q₂ ∧
            Leap.Host.replyDraw v = drawAns.map (fun o : U64 => (⟨o.bv⟩ : UInt64)) ∧
            (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint_after_flush inp₁ drawAns).run q₂ =
              .ok ((r, inp'), rest) := by
  unfold Leap.Host.Occurrence.Body.run at hcore
  unfold Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint at hcore
  rw [Leap.Host.Occurrence.Body.bind_eval_ok_iff] at hcore
  obtain ⟨⟨rFlush, inp₁⟩, q₁, hflush, hcont⟩ := bindCore_ok hcore
  refine ⟨rFlush, inp₁, q₁, hflush, ?_⟩
  cases rFlush with
  | Ok u =>
    dsimp only at hcont
    rw [Leap.Host.Occurrence.Body.bind_eval_ok_iff] at hcont
    obtain ⟨a2, m1, hcp, h2⟩ := bindCore_ok hcont
    obtain ⟨-, rfl⟩ := body_lift_ok hcp
    rw [Leap.Host.Occurrence.Body.bind_eval_ok_iff] at h2
    obtain ⟨a3, m2, hnext, haf⟩ := bindCore_ok h2
    obtain ⟨v, m3, hread, hmap⟩ := bindCore_ok ((Leap.Host.Occurrence.Body.bind_eval_ok_iff _ _).mp hnext)
    obtain ⟨ticket, rfl⟩ := body_read_ok hread
    obtain ⟨hval, rfl⟩ := body_lift_ok hmap
    refine ⟨_, v, ticket, _, a3, rfl, ?_, haf⟩
    cases v with
    | Ok x =>
      simp [core.result.Result.ok, core.option.Option.map,
        parse.transaction.next_checkpoint.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once] at hval
      subst hval
      simp only [Leap.Host.replyDraw, Option.map_some]
      congr 1
    | Err y =>
      simp [core.result.Result.ok, core.option.Option.map] at hval
      subst hval
      rfl
  | Err err =>
    dsimp only at hcont
    obtain ⟨hv, rfl⟩ := body_lift_ok hcont
    cases Prod.mk.inj (Result.ok_injective hv) with
    | intro h1 h2 => exact ⟨h1.symm, h2.symm, rfl⟩

/-- A successful `checkpoint_after_flush` core returns the drawn identity as the checkpoint's owner. -/
theorem checkpointAfterFlush_ok_owner {s s' : parse.Input} {drawAns : Option U64}
    {cp : parse.transaction.Checkpoint} {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hcore : (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s drawAns).run q =
      .ok ((.Ok cp, s'), rest)) :
    drawAns = some cp.owner := by
  unfold Leap.Host.Occurrence.Body.run at hcore
  unfold Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint_after_flush at hcore
  rw [Leap.Host.Occurrence.Body.bind_eval_ok_iff] at hcore
  obtain ⟨a, mid, h1, h2⟩ := bindCore_ok hcore
  have hor := (body_lift_ok h1).1
  cases a with
  | Ok val =>
    have hdraw : drawAns = some val := by
      cases drawAns with
      | none => simp [core.option.Option.ok_or] at hor
      | some v => simp [core.option.Option.ok_or] at hor; rw [hor]
    rw [hdraw]
    dsimp only at h2
    rw [Leap.Host.Occurrence.Body.bind_eval_ok_iff] at h2
    obtain ⟨t, m2, -, h3⟩ := bindCore_ok h2
    rw [Leap.Host.Occurrence.Body.bind_eval_ok_iff] at h3
    obtain ⟨⟨r1, e⟩, m3, -, h4⟩ := bindCore_ok h3
    have h5 := (body_lift_ok h4).1
    have owner_of : ∀ {x : core.result.Result parse.transaction.Checkpoint
        (error_ast.Error error.Diagnostic) × parse.Input}, Result.ok x = Result.ok (.Ok cp, s') →
        (match x.1 with | .Ok c => some c.owner | .Err _ => none) = some cp.owner :=
      fun h => by rw [Result.ok_injective h]
    cases r1 with
    | Ok val1 =>
      obtain ⟨_, -, h5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
      obtain ⟨_, -, h5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
      obtain ⟨_, -, h5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
      obtain ⟨⟨_, _⟩, -, h5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
      obtain ⟨⟨_, _⟩, -, h5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
      obtain ⟨_, -, h5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
      obtain ⟨_, -, h5⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h5
      simpa using owner_of h5
    | Err err =>
      have h6 := owner_of h5
      simp at h6
  | Err err =>
    dsimp only at h2
    have h3 := (body_lift_ok h2).1
    obtain ⟨_, -, h4⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h3
    have h6 := congrArg (fun x : core.result.Result parse.transaction.Checkpoint
        (error_ast.Error error.Diagnostic) × parse.Input =>
        match x.1 with | .Ok _ => true | .Err _ => false) (Result.ok_injective h4)
    simp at h6

theorem u64_toUInt64 (v : U64) : (⟨v.bv⟩ : UInt64) = UInt64.ofNat v.val := by
  apply UInt64.toBitVec_inj.mp
  simp [UInt64.ofNat]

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
  obtain ⟨-, -, hstep⟩ := hconc
  obtain ⟨-, owner, prior, inner, later, args, out, hlog, hlen, hret'⟩ := hstep idx hidx
  have hbody := sessionEntry_replay_bodyEq (pref[idx]'hidx) args out (σ.pinned.abi _ _)
    (hlog ▸ σ.replay) σ.start.act
  generalize pref[idx]'hidx = ev at hcall hret htok args out hbody hret' hlog hlen ⊢
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  change c = .checkpoint iid at hcall
  subst hcall
  change ret = .Ok tid at hret
  subst hret
  obtain ⟨inp', raw⟩ := out
  obtain ⟨-, hm⟩ := hret'
  rcases raw with cp' | e
  rotate_left
  · exact hm.elim
  obtain ⟨-, -, -, htoks, -⟩ := hm
  have hcp : cp' = cp := by
    have h := htoks tid
    simp only [↓reduceIte] at h
    change post.tokens tid = some cp at htok
    rw [htok] at h
    exact (Option.some.inj h).symm
  subst hcp
  have hcore : (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint args).run
      (Leap.Host.Occurrence.cursorFor owner inner) = .ok ((.Ok cp', inp'), []) := hbody
  obtain ⟨rFlush, inp₁, q₁, hflush, hm⟩ := checkpoint_body_decompose hcore
  rcases rFlush with u | err
  rotate_left
  · cases hm.1
  obtain ⟨a, v, ticket, q₂, drawAns, hq₁, hrd, haf⟩ := hm
  have hown := checkpointAfterFlush_ok_owner haf
  obtain ⟨used, hq, -⟩ := Leap.Host.Generated.Body.Kernel.parse.Input.flush.recovers args _ _ _ hflush
  have hmem : (⟨.atomicUpdate, a, v, ticket⟩ :
      Leap.Host.ReplyAt Leap.Host.Generated.signature) ∈ Leap.Host.Occurrence.cursorFor owner inner := by
    rw [hq, hq₁]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨l, hl, hdir⟩ := List.mem_filterMap.mp hmem
  obtain ⟨j, hj, hjl⟩ := List.mem_iff_getElem.mp hl
  obtain ⟨lact, lobs⟩ := l
  unfold Leap.Host.Occurrence.directReply at hdir
  cases lobs with
  | returnSite rr =>
    simp only at hdir
    split at hdir
    · rename_i hact
      obtain rfl := Option.some.inj hdir
      subst hact
      refine ⟨prior.length + 1 + j, prior.length + 1 + inner.length, lact,
        ⟨⟨lact.lane, lact.ticket, ⟨ticket⟩, a⟩,
          Leap.Host.replyDraw v⟩,
        args, (inp', .Ok cp'), ?_, rfl, ?_, ?_, ?_, by omega, ?_⟩
      · rw [hlog, List.map_append, List.map_cons, List.map_append,
          List.getElem?_append_right (by simp only [List.length_map]; omega),
          List.length_map, show prior.length + 1 + j - prior.length = j + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_append_left (by simpa using hj), List.getElem?_map,
          List.getElem?_eq_getElem hj, hjl]
        rfl
      · change Leap.Host.replyDraw v = _
        rw [hrd, hown, Option.map_some, u64_toUInt64]
      · rw [hlog, List.getElem?_append_right (by omega), show prior.length + 1 + inner.length - prior.length =
          inner.length + 1 by omega, List.getElem?_cons_succ, List.getElem?_append_right (by omega),
          Nat.sub_self, List.getElem?_cons_zero]
      · have hsplit := hlog
        rw [show ∀ (x y : Leap.Host.Occurrence.Label sessionABI σ.p) (l₁ l₂ : List (Leap.Host.Occurrence.Label sessionABI σ.p)),
            prior ++ x :: (l₁ ++ y :: l₂) = (prior ++ x :: l₁) ++ y :: l₂ from fun _ _ _ _ => by simp] at hsplit
        rw [hsplit, List.take_left' (by simp; omega)]
        exact hlen
      · rw [hlog]; simp; omega
    · cases hdir
  | _ => cases hdir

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
  intro oid hoid heq
  obtain ⟨_, r', _, _, _, _, hr', -, hans', -⟩ := htrack.drawRecord oid hoid
  have run := σ.replay.draws
  rw [σ.start.draws] at run
  rcases Nat.lt_or_gt_of_ne (hfresh oid hoid) with h | h
  · exact Leap.Host.DrawReplay.ordered_return_owners_ne run h hr' hret hans' hans (by rw [heq])
  · exact Leap.Host.DrawReplay.ordered_return_owners_ne run h hret hr' hans hans' (by rw [heq])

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
arena preservation on `.Ok ()` for the derived `flush` core on any slice `q₂` of `Leap.Host.Occurrence.cursorFor owner inner` with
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
`Flush.settle_batch_sound` to lift the `flush` core on any slice `q₂` of `Leap.Host.Occurrence.cursorFor owner inner` (with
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

/-- Concurrent core-lifting lemma for the four builder arms (`strName`, `numName`, `level`, `node`)
directly on `σ.replay` (preserving replay and page-cell provenance; superseded by `SimpleStep` once
W3's pure tables land). -/
theorem bodyEq_builders_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : match (pref[idx]'hidx).call with
      | .strName .. | .numName .. | .level .. | .node .. => True
      | _ => False)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for the inspection arm (`inspect`) directly on `σ.replay`
(preserving replay and page-cell provenance; superseded by `SimpleStep` once W3's pure tables land). -/
theorem bodyEq_inspect_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hconc : ExecToConcurrent b pref σ)
    {iid : InputId} {op : InspectOp} (hcall : (pref[idx]'hidx).call = .inspect iid op)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for the view-op arm (`viewOp`) directly on `σ.replay`
(preserving replay and page-cell provenance; superseded by `SimpleStep` once W3's pure tables land). -/
theorem bodyEq_viewOp_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hconc : ExecToConcurrent b pref σ)
    {iid : InputId} {op : ViewCallOp} (hcall : (pref[idx]'hidx).call = .viewOp iid op)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for `releaseMem` directly on `σ.replay`
(preserving replay and page-cell provenance; superseded by `SimpleStep` once W3's pure tables land). -/
theorem bodyEq_releaseMem_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hconc : ExecToConcurrent b pref σ)
    {iid : InputId} (hcall : (pref[idx]'hidx).call = .releaseMem iid)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Every non-checkpoint retained frame keeps the host's checkpoint event counter unchanged. -/
theorem retainedFrame_nextTokenEvent_eq {ev : CallEvent} {w : ArmWitness ev.call}
    (h : RetainedFrame ev w) (hnotCp : ∀ iid, ev.call ≠ .checkpoint iid) :
    ev.post.nextTokenEvent = ev.pre.nextTokenEvent := by
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  change post.nextTokenEvent = pre.nextTokenEvent
  cases c with
  | newInput => obtain ⟨-, -, -, -, h, -⟩ := h; exact h
  | strName | whnfUnder | inferUnder | defEqUnder =>
    obtain ⟨⟨_, _⟩, _⟩ := w; obtain ⟨-, -, -, -, h, -⟩ := h; exact h
  | numName | level | node | flush | viewOp | releaseMem | takeRelease =>
    obtain ⟨_, _⟩ := w; obtain ⟨-, -, -, -, h, -⟩ := h; exact h
  | inspect => obtain ⟨-, -, -, -, h, -⟩ := h; exact h
  | declare => obtain ⟨_, _⟩ := w; obtain ⟨-, -, -, -, -, -, h, -⟩ := h; exact h
  | commitCp | rollbackCp =>
    obtain ⟨_, _, _⟩ := w; obtain ⟨-, -, -, -, -, -, h, -⟩ := h; exact h
  | checkpoint iid => exact absurd rfl (hnotCp iid)

/-- Full single-step concurrent simulation at index `idx < pref.length` of `ExecToConcurrent b pref σ`:
dispatches the pure `takeRelease` arm through `bodyEq_pure_to_sourceEq` + `stepGraph_sim_memory`, and
every other arm directly to its replay-preserving `bodyEq_*_sim` leaf, carrying `ConcurrentDrawTracking`
forward to `idx + 1`. -/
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
  have hnte_eq : ∀ (hnotCp : ∀ iid, (pref[idx]'hidx).call ≠ .checkpoint iid),
      (pref[idx]'hidx).post.nextTokenEvent = (endState (pref.take idx)).nextTokenEvent := by
    intro hnotCp
    obtain ⟨w, -, hframe, hret, -⟩ := hconc.to_bodyEq hidx
    rw [← hframe.2.2.2.1]
    exact retainedFrame_nextTokenEvent_eq hret hnotCp
  have liftPost : (∀ iid, (pref[idx]'hidx).call ≠ .checkpoint iid) →
      StepSimPost (endState (pref.take idx)) (pref[idx]'hidx) msPre
        (stepMeaningPost msPre (pref[idx]'hidx).post) k g tids ownerOf ctr →
      StepSimTrackPost σ idx (endState (pref.take idx)) (pref[idx]'hidx) msPre
        (stepMeaningPost msPre (pref[idx]'hidx).post) k g tids ownerOf ctr := by
    intro hnotCp ⟨k', g', tids', ownerOf', ctr', hstep⟩
    have hctrEq : ctr' = ctr := by
      funext iid
      exact hstep.2.2.1 iid fun tid heq => hnotCp iid (by simpa using congrArg Event.call heq)
    subst hctrEq
    exact ⟨k', g', tids', ownerOf', ctr', drawPos, leavePos, drawInput, hstep,
      concurrentDrawTracking_mono htrack (Nat.le_succ idx) (hnte_eq hnotCp) hstep.2.2.2.1⟩
  match hc : (pref[idx]'hidx).call with
  | .newInput threads =>
    exact liftPost (fun _ h => by rw [hc] at h; cases h) (bodyEq_newInput_sim hidx hconc hc hsim hms)
  | .declare iid d =>
    exact liftPost (fun _ h => by rw [hc] at h; cases h) (bodyEq_declare_sim hidx hconc hc hsim hms)
  | .flush iid =>
    exact liftPost (fun _ h => by rw [hc] at h; cases h) (bodyEq_flush_sim hidx hconc hc hsim hms)
  | .checkpoint iid =>
    exact bodyEq_checkpoint_sim hidx hconc hc hsim htrack hms
  | .commitCp iid tid =>
    exact liftPost (fun _ h => by rw [hc] at h; cases h) (bodyEq_commit_sim hidx hconc hc hsim hms)
  | .rollbackCp iid tid =>
    exact liftPost (fun _ h => by rw [hc] at h; cases h) (bodyEq_rollback_sim hidx hconc hc hsim hms)
  | .whnfUnder .. | .inferUnder .. | .defEqUnder .. =>
    exact liftPost (fun _ h => by rw [hc] at h; cases h)
      (bodyEq_query_sim hidx hconc (by rw [hc]; trivial) hsim hms)
  | .strName .. | .numName .. | .level .. | .node .. =>
    exact liftPost (fun _ h => by rw [hc] at h; cases h)
      (bodyEq_builders_sim hidx hconc (by rw [hc]; trivial) hsim hms)
  | .inspect iid op =>
    exact liftPost (fun _ h => by rw [hc] at h; cases h) (bodyEq_inspect_sim hidx hconc hc hsim hms)
  | .viewOp iid op =>
    exact liftPost (fun _ h => by rw [hc] at h; cases h) (bodyEq_viewOp_sim hidx hconc hc hsim hms)
  | .releaseMem iid =>
    exact liftPost (fun _ h => by rw [hc] at h; cases h) (bodyEq_releaseMem_sim hidx hconc hc hsim hms)
  | .takeRelease iid =>
    have hStepGraph : StepGraph (endState (pref.take idx)) (pref[idx]'hidx) := by
      obtain ⟨w, q, hframe, hret, hbody⟩ := hconc.to_bodyEq hidx
      rw [stepGraph_iff_retained]
      exact ⟨hframe, w, hret, bodyEq_pure_to_sourceEq (by rw [hc]; trivial) hbody⟩
    exact liftPost (fun _ h => by rw [hc] at h; cases h)
      (stepGraph_sim_memory (by rw [hc]; trivial) hsim hms hStepGraph)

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

/-- Every retained frame keeps or advances the host's input ID counter. -/
theorem retainedFrame_nextInputId_le {ev : CallEvent} {w : ArmWitness ev.call}
    (h : RetainedFrame ev w) : ev.pre.nextInputId ≤ ev.post.nextInputId := by
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  change pre.nextInputId ≤ post.nextInputId
  cases c with
  | newInput => obtain ⟨-, -, h, -⟩ := h; rw [h]; exact Nat.le_succ _
  | strName | whnfUnder | inferUnder | defEqUnder =>
    obtain ⟨⟨_, _⟩, _⟩ := w; obtain ⟨-, -, h, -⟩ := h; exact h.ge
  | numName | level | node | flush | viewOp | releaseMem | takeRelease =>
    obtain ⟨_, _⟩ := w; obtain ⟨-, -, h, -⟩ := h; exact h.ge
  | inspect => obtain ⟨-, -, h, -⟩ := h; exact h.ge
  | declare => obtain ⟨_, _⟩ := w; obtain ⟨-, -, -, -, h, -⟩ := h; exact h.ge
  | commitCp | rollbackCp =>
    obtain ⟨_, _, _⟩ := w; obtain ⟨-, -, -, -, h, -⟩ := h; exact h.ge
  | checkpoint =>
    obtain ⟨_, _, rawRet⟩ := w
    obtain ⟨-, hm⟩ := h
    cases rawRet <;> cases ret
    · obtain ⟨-, -, h, -⟩ := hm; exact h.ge
    · exact hm.elim
    · exact hm.elim
    · obtain ⟨-, -, h, -⟩ := hm; exact h.ge

/-- `ModelEventSim` at index `i` depends only on `ms i iid` and `ms (i + 1) iid`. -/
theorem modelEventSim_congr {ms₁ ms₂ : Nat → InputId → Meaning} {iid : InputId} {i : Nat}
    {ev : Event} {k k' : Model.K} {tids tids' : List TokenId}
    (h₀ : ms₁ i iid = ms₂ i iid) (h₁ : ms₁ (i + 1) iid = ms₂ (i + 1) iid)
    (hsim : ModelEventSim ms₁ iid i ev k k' tids tids') :
    ModelEventSim ms₂ iid i ev k k' tids tids' := by
  unfold ModelEventSim at hsim ⊢
  by_cases hne : Leap.Statement.Call.targetInput ev.call ≠ some iid
  · rw [ite_eq_left_iff.mpr (fun h => absurd hne h)] at hsim ⊢; exact hsim
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hsim ⊢
    rcases ev with ⟨c, ret⟩
    cases c with
    | declare _ raw =>
      cases ret with
      | Ok _ => rwa [← h₀]
      | Err _ => exact hsim
    | whnfUnder _ _ _ _ =>
      cases ret with
      | Ok _ => rwa [← h₁]
      | Err _ => exact hsim
    | inferUnder _ _ _ _ =>
      cases ret with
      | Ok _ => rwa [← h₁]
      | Err _ => exact hsim
    | defEqUnder _ _ _ _ _ =>
      cases ret with
      | Ok _ => rwa [← h₁]
      | Err _ => exact hsim
    | inspect _ op =>
      cases op with
      | getDecl _ =>
        cases ret with
        | Ok _ => rwa [← h₁]
        | Err _ => exact hsim
      | _ => exact hsim
    | flush _ => cases ret <;> exact hsim
    | checkpoint _ => cases ret <;> exact hsim
    | commitCp _ _ => cases ret <;> exact hsim
    | rollbackCp _ _ => cases ret <;> exact hsim
    | _ => exact hsim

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
  refine ⟨fun iid inp hinp => by simp [stepMeaningPost, hinp],
    fun iid hle => by
      have hnone := (hstep.1.freshInputs iid hle).1
      simp only [stepMeaningPost, hnone]
      exact hms.2.1 iid (hnext.trans hle),
    fun iid => ?_⟩
  simp only [stepMeaningPost]
  cases hinp : ev.post.inputs iid with
  | none => exact hms.2.2 iid
  | some inp =>
    have hlive := hstep.1.liveInv iid inp hinp
    cases hf : (k' iid).failed with
    | true =>
      rw [hf] at hlive
      exact meaningOfInput_base hlive.2.2.1
    | false =>
      rw [hf] at hlive
      exact meaningOfInput_base hlive.2.2.1.core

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
  intro iid m hm
  have hmk := hstep.2.2.2.2.2.2.1
  have hoth := hstep.2.2.2.2.2.2.2
  have fromOld : m ∈ (g iid).marks →
      ∃ j < i + 1, tr[j]? = some ⟨.checkpoint iid, .Ok m.tokenId⟩ ∧
        meaningOfInput m.inpC = ms j iid := by
    intro hold
    obtain ⟨j, hj, htrj, hmj⟩ := hmarks iid m hold
    exact ⟨j, Nat.lt_succ_of_lt hj, htrj, hmj⟩
  rcases ev with ⟨c, pre, ret, post, obs⟩
  cases c with
  | checkpoint iid' =>
    cases ret with
    | Ok tid =>
      by_cases heq : iid' = iid
      · subst heq
        obtain ⟨m₀, hcons, htid, hmean⟩ := hmk
        rw [hcons] at hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact ⟨i, Nat.lt_succ_self i, by simpa [htid] using htr, hmean⟩
        · exact fromOld hrest
      · exact fromOld (by rw [← hoth iid (by simpa [Event.input, Call.targetInput] using heq)]; exact hm)
    | Err _ => exact fromOld (by rw [← hmk iid]; exact hm)
  | rollbackCp iid' tid =>
    cases ret with
    | Ok u =>
      cases u
      by_cases heq : iid' = iid
      · subst heq
        obtain ⟨m₀, rest, hcons, hrest, -, -⟩ := hmk
        exact fromOld (by rw [hcons]; exact List.mem_cons_of_mem _ (hrest ▸ hm))
      · exact fromOld (by rw [← hoth iid (by simpa [Event.input, Call.targetInput] using heq)]; exact hm)
    | Err _ => exact fromOld (by rw [← hmk iid]; exact hm)
  | commitCp iid' tid =>
    cases ret with
    | Ok u =>
      cases u
      by_cases heq : iid' = iid
      · subst heq
        obtain ⟨m₀, rest, hcons, hrest⟩ := hmk
        exact fromOld (by rw [hcons]; exact List.mem_cons_of_mem _ (hrest ▸ hm))
      · exact fromOld (by rw [← hoth iid (by simpa [Event.input, Call.targetInput] using heq)]; exact hm)
    | Err _ => exact fromOld (by rw [← hmk iid]; exact hm)
  | _ => exact fromOld (by rw [← hmk iid]; exact hm)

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
  induction n with
  | zero =>
    refine ⟨fun _ _ => Model.K.init, fun _ _ => ⟨fun _ => none, []⟩, fun _ _ => [],
      fun _ _ => 0#u64, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, (fun _ _ hm => by cases hm), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    · simpa [endState] using hostSim_empty
    · simpa [endState] using concurrentDrawTracking_empty σ
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      exact ⟨fun _ _ h => by simp [endState, HostState.empty] at h,
        fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  | succ n ih =>
    have hidx : n < pref.length := by omega
    obtain ⟨k, g, tids, ownerOf, ctr, drawPos, leavePos, drawInput,
      hinit, hsim, htrack, hmatch, hmarks, hsteps⟩ := ih (by omega)
    let tr : Transcript := pref.map fun ev => ⟨ev.call, ev.ret⟩
    let ms := meaningAt (fun i => endState (pref.take i))
    obtain ⟨k', g', tids', ownerOf', ctr', drawPos', leavePos', drawInput', hstep, htrack'⟩ :=
      execToConcurrent_step_sim hidx hconc hsim htrack (hmatch n le_rfl)
    have hsucc : endState (pref.take (n + 1)) = (pref[n]'hidx).post := endState_take_succ hidx
    have hmsSucc : stepMeaningPost (ms n) (pref[n]'hidx).post = ms (n + 1) := by
      funext iid
      simp only [ms, meaningAt, stepMeaningPost, hsucc]
    have htrN : tr[n]? = some ⟨(pref[n]'hidx).call, (pref[n]'hidx).ret⟩ := by
      simp [tr, hidx]
    have hnext : (endState (pref.take n)).nextInputId ≤ (pref[n]'hidx).post.nextInputId := by
      obtain ⟨w, -, hframe, hret, -⟩ := hconc.to_bodyEq hidx
      rw [← hframe.2.1]
      exact retainedFrame_nextInputId_le hret
    have hstepM : StepSimStep (endState (pref.take n)) (pref[n]'hidx) (ms n) (ms (n + 1))
        (k n) (g n) (tids n) (ownerOf n) (ctr n) k' g' tids' ownerOf' ctr' := by
      rw [← hmsSucc]; exact hstep
    refine ⟨fun t => if t ≤ n then k t else k',
      fun t => if t ≤ n then g t else g',
      fun t => if t ≤ n then tids t else tids',
      fun t => if t ≤ n then ownerOf t else ownerOf',
      fun t => if t ≤ n then ctr t else ctr',
      drawPos', leavePos', drawInput',
      fun iid => by simpa using hinit iid,
      by simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte, hsucc]; exact hstep.1,
      by simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte, hsucc]; exact htrack',
      ?_,
      by simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte]; exact marksMatchTranscript_step htrN hmarks hstepM,
      ?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le hi with hlt | heq
      · exact hmatch i (Nat.lt_succ_iff.mp hlt)
      · subst i
        change MeaningMatchesState (endState (pref.take (n + 1))) (ms (n + 1))
        rw [hsucc, ← hmsSucc]
        exact meaningMatchesState_step (hmatch n le_rfl) hnext hstep
    · intro i hi ev hev
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
      · obtain ⟨hr, hm, hrb⟩ := hsteps i hlt ev hev
        refine ⟨hr, fun iid => ?_, hrb⟩
        simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ↓reduceIte]
        exact hm iid
      · subst i
        obtain rfl : ev = ⟨(pref[n]'hidx).call, (pref[n]'hidx).ret⟩ :=
          Option.some.inj (hev.symm.trans htrN)
        refine ⟨hstepM.2.2.2.2.2.1, fun iid => ?_, ?_⟩
        · simp only [le_rfl, show ¬ (n + 1 ≤ n) by omega, ↓reduceIte]
          exact modelEventSim_congr (by simp [ms]) (by simp [ms]) (hstepM.2.2.2.2.1 n iid)
        · intro j hroll
          have hmk := hstepM.2.2.2.2.2.2.1
          generalize hEv : pref[n]'hidx = evC at hmk hroll ⊢
          rcases evC with ⟨c, pre, ret, post, obs⟩
          cases c with
          | rollbackCp iid' tid =>
            cases ret with
            | Ok u =>
              cases u
              obtain ⟨m, rest, hhead, -, htid, hpost⟩ := hmk
              exact readable_restored_of_marks (checkpoint_token_unique hconc) hmarks rfl hroll hhead htid hpost
            | Err _ => exact False.elim hroll
          | _ => exact False.elim hroll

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
  obtain ⟨σ, hconc⟩ := hrun
  obtain ⟨k, g, tids, ownerOf, ctr, drawPos, leavePos, drawInput,
    hinit, -, -, hmatch, -, hsteps⟩ := execToConcurrent_prefix_inv hconc pref.length le_rfl
  have htrLen : (pref.map fun ev => (⟨ev.call, ev.ret⟩ : Event)).length = pref.length :=
    List.length_map ..
  have hbase : ∀ i iid,
      (meaningAt (fun t => endState (pref.take t)) i iid).name 0#u32 = some .anonymous ∧
      (meaningAt (fun t => endState (pref.take t)) i iid).level 0#u32 = some .zero := by
    intro i iid
    by_cases hi : i ≤ pref.length
    · exact (hmatch i hi).2.2 iid
    · have hgt : pref.length ≤ i := by omega
      clear hi
      induction i, hgt using Nat.le_induction with
      | base => exact (hmatch pref.length le_rfl).2.2 iid
      | succ m hm ih =>
        have htk : pref.take (m + 1) = pref.take pref.length := by
          rw [List.take_of_length_le (by omega), List.take_length]
        cases hinp : (endState (pref.take pref.length)).inputs iid with
        | none =>
          simp only [meaningAt, htk, hinp]
          exact ih
        | some inp =>
          simp only [meaningAt, htk, hinp]
          rw [← (hmatch pref.length le_rfl).1 iid inp hinp]
          exact (hmatch pref.length le_rfl).2.2 iid
  have hgetLt : ∀ {i ev}, (pref.map fun ev => (⟨ev.call, ev.ret⟩ : Event))[i]? = some ev →
      i < pref.length := by
    intro i ev h
    have := (List.getElem?_eq_some_iff.mp h).1
    omega
  refine ⟨⟨hbase,
    fun i ev h => (hsteps i (hgetLt h) ev h).1.built,
    fun i ev h => (hsteps i (hgetLt h) ev h).1.inspected,
    fun i ev iid h hno => (hsteps i (hgetLt h) ev h).1.kept iid hno,
    fun i ev iid h hne => (hsteps i (hgetLt h) ev h).1.otherInput iid hne,
    fun i j ev h hroll => (hsteps i (hgetLt h) ev h).2.2 j hroll,
    fun i ev h => (hsteps i (hgetLt h) ev h).1.declared⟩,
    k, tids, hinit, fun i ev iid h => (hsteps i (hgetLt h) ev h).2.1 iid⟩

end Layered.Stateful
