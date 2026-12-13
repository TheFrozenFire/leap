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
- the checkpoint draw: `ConcurrentDrawTracking`, `checkpoint_body_decompose`, `checkpointAfterFlush_ok_owner`,
  `checkpoint_bodyEq_extract_draw`, `concurrent_owner_fresh`;
- the polled budget: `budget_beat_ok_no_abort`, `budget_finish_ok`;
- checkpoint-history and meaning-step helpers used by `PureSim`.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check
  Layered.Session
open Leap.Refinement.Terms (termLen)
open Leap.Host.Transfer (ArcReplyOK)

/-- A derived body run from its entry on a reply cursor. -/
noncomputable abbrev _root_.Leap.Host.Occurrence.Body.run {σ : Leap.Host.Signature} {α : Type}
    (b : Leap.Host.Occurrence.Body σ α) : Leap.Host.Core σ α :=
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
    (h : (Leap.Host.Occurrence.Body.read (σ := Leap.Host.Generated.signature) k arg).eval
      (Leap.Host.Occurrence.Body.read (σ := Leap.Host.Generated.signature) k arg).entry q = .ok (v, rest)) :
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

/-! #### Declare cursor bridges and effectful `BodyEq` core-lifting corollaries -/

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


end Layered.Stateful
