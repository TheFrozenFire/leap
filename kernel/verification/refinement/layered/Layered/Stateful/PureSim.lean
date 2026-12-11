import Layered.Stateful.StepSim
import Layered.Stateful.Flush
import LeapRefinement.Host.Twin.Program
import LeapRefinement.Host.PureRun
import LeapRefinement.Statement.AnswerSim

/-!
# Layer (A): one step of the simple host simulates one model step

`stateful-layer-end.md` §1.3 (A). A run of the simple host (`SimpleHost.RunsOf pureSessionProgram tr`) is a chain of
`SimpleStep`s; each runs its call's entry body on a reply cursor that obeys the rules. This file states, per public
call, that such a step carries the simulation relation of `StepSim` (`HostSim`, the meaning maps, the model step)
from the step's pre-state to its post-state, and folds the steps into the inputs of `SoundTranscript`.

The simple host knows the public handles only (`SimpleState`). The simulation relation is stated over any host state
that projects onto them (`HostState.toSimple`); the step returns a host state projecting onto the post-state. The
owners of the checkpoint events come from the draws (`DrawOwners`), whose freshness the reply rules give.

The milestone 3 and 4 simulations are applied through their pure-run forms (`declare_body_simP`, `flush_simP`,
`checkpoint_simP`, `commit_checkpoint_owned_simP`, the query `…P`): the same conclusions as the source theorems, over
the entry's body run on a legal cursor (`bodyAt`, `AllReplies (LegalReply c o)`). A body that reaches the cancellation
poll has no source equation on a legal cursor (`stateful-layer-plan.md` §4 row 5), so each is proved by replaying the
source proof against the evaluator's knot contracts and the run-level contract of `positive`'s budget beat.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check Layered.Session
open Leap.Host Leap.Host.PureRun
open Leap.Host.Transfer (ArcReplyOK)

/-- The public handles of a host state. -/
def _root_.Leap.EndStatement.HostState.toSimple (st : HostState) : SimpleState :=
  ⟨st.inputs, st.nextInputId, st.tokens, st.nextTokenEvent⟩

/-- The owner of each of the first `n` checkpoint events is the owner of a recorded draw. -/
def DrawOwners (draws : Draws) (n : Nat) (ownerOf : Nat → U64) : Prop :=
  ∀ oid, oid < n → ∃ iid, (iid, ownerOf oid) ∈ draws

/-- end §1.3 (A), one step of the simple host from `pre` with `draws` to `post` with `draws'` for the event `ev`:
from every host state projecting onto `pre` that carries the simulation relation, the meaning map and the draws'
owners, some host state projecting onto `post` carries them after the model step (`StepSimStep`). -/
def SimpleStepSim (draws : Draws) (pre : SimpleState) (ev : Event) (post : SimpleState) (draws' : Draws)
    (msPre : InputId → Meaning) (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : InputId → Nat) : Prop :=
  ∀ hpre : HostState, hpre.toSimple = pre → HostSim hpre k g tids ownerOf ctr →
    MeaningMatchesState hpre msPre → DrawOwners draws hpre.nextTokenEvent ownerOf →
    ∃ (hpost : HostState) (obs : HostObs ev.call) (k' : InputId → Model.K) (g' : InputId → RepGhost)
      (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat),
      hpost.toSimple = post ∧
      StepSimStep hpre ⟨ev.call, hpre, ev.ret, hpost, obs⟩ msPre (stepMeaningPost msPre hpost)
        k g tids ownerOf ctr k' g' tids' ownerOf' ctr' ∧
      DrawOwners draws' hpost.nextTokenEvent ownerOf'

/-! ### Milestone 3 and 4 simulations over pure runs -/

/-- m1a §6, m3-inductive §1, end §1.3 (A): `declare_body_sim` for the public declare's body run on a legal cursor. -/
theorem declare_body_simP {c : PureClosures} {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hq : AllReplies (LegalReply c o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.declaration.Input.declare s raw) q = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
          Model.Step k (.declare d) .ok k' ∧ Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.Step k (.declare d) .err k') ∧
        k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  sorry

/-- rep §4, frame §4, end §1.3 (A): `flush_sim` for the flush body run on a legal cursor. The workers' runs are the
pool sub-runs the cursor's `waitOk` replies carry, so no worker contract is assumed. -/
theorem flush_simP {c : PureClosures} {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hq : AllReplies (LegalReply c o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.Input.flush s) q = .ok (r, s')) :
    ∃ k' g',
      Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → k' = k.flushed ∧ g' = g ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ Rep s' k' g ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  sorry

/-- rep §2, end §1.3 (A): `checkpoint_sim` for the checkpoint body run on a legal cursor. -/
theorem checkpoint_simP {c : PureClosures} {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    {tid : TokenId}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hown : ∀ cp, r = .Ok cp → ctr < cp.owner.val)
    (hq : AllReplies (LegalReply c o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint s) q = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ cp, r = .Ok cp →
        ∃ e0,
          let m : SavedMark := ⟨s', cp, tid, e0, g.rows⟩
          k' = { k.flushed with marks := k.entries.length :: k.marks } ∧
          g' = { g with marks := m :: g.marks } ∧
          Model.Step k .checkpoint .ok k' ∧
          ArenasExtend s' s ∧
          Rep s' k' g' cp.owner.val) ∧
      (∀ err, r = .Err err →
        Model.Step k .checkpoint .err k' ∧
        (k'.failed = false → Rep s' k' g' ctr) ∧
        (k'.failed = true → RepFailed s' k' g' ctr)) := by
  sorry

/-- rep §2, end §1.3 (A): `commit_checkpoint_owned_sim` for the commit body run on a legal cursor. -/
theorem commit_checkpoint_owned_simP {c : PureClosures} {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hinv : Model.Inv { k with marks := cut :: krest })
    (hq : AllReplies (LegalReply c o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint s m.cp) q =
      .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        k' = { k.flushed with marks := krest } ∧
        g' = ⟨rows, rest⟩ ∧
        Model.Step { k with marks := cut :: krest } .commit .ok k' ∧
        Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        Model.Step { k with marks := cut :: krest } .commit .err k' ∧
        k'.failed = true ∧ RepFailed s' k' g' ctr) := by
  sorry

/-! ### The per-call steps -/

/-- end §1.3 (A), m1a §6, m3-inductive: a `declare` step from the pure-run declare simulation. The bookkeeping of the step around the pure-run simulation `declare_body_simP`, which it takes as an argument: the
entry's run is the body's run on the step's cursor, the cursor is legal (`SimpleReplies.allLegal`), the target input
is represented (`HostSim.liveInv`), and the post-state's host state, meaning map and owners follow. -/
theorem simple_declare_step_of_P {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {d : declaration.Declaration}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .declare iid d)
    (hP : type_of% @declare_body_simP) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A), rep §4: a `flush` step from the pure-run flush simulation. The bookkeeping of the step around the pure-run simulation `flush_simP`, which it takes as an argument: the
entry's run is the body's run on the step's cursor, the cursor is legal (`SimpleReplies.allLegal`), the target input
is represented (`HostSim.liveInv`), and the post-state's host state, meaning map and owners follow. -/
theorem simple_flush_step_of_P {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .flush iid)
    (hP : type_of% @flush_simP) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A), rep §2: a `checkpoint` step from the pure-run checkpoint simulation; the owner's freshness is the draw's (`FreshDraw`, `DrawOwners`). The bookkeeping of the step around the pure-run simulation `checkpoint_simP`, which it takes as an argument: the
entry's run is the body's run on the step's cursor, the cursor is legal (`SimpleReplies.allLegal`), the target input
is represented (`HostSim.liveInv`), and the post-state's host state, meaning map and owners follow. -/
theorem simple_checkpoint_step_of_P {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .checkpoint iid)
    (hP : type_of% @checkpoint_simP) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A), rep §2: a `commitCp` step from the pure-run commit simulation. The bookkeeping of the step around the pure-run simulation `commit_checkpoint_owned_simP`, which it takes as an argument: the
entry's run is the body's run on the step's cursor, the cursor is legal (`SimpleReplies.allLegal`), the target input
is represented (`HostSim.liveInv`), and the post-state's host state, meaning map and owners follow. -/
theorem simple_commit_step_of_P {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {tid : TokenId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .commitCp iid tid)
    (hP : type_of% @commit_checkpoint_owned_simP) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry


/-- end §1.3 (A), m1a §6, m3-inductive: a `declare` step of the simple host. -/
theorem simple_declare_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {d : declaration.Declaration}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .declare iid d) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr :=
  simple_declare_step_of_P hstep hcall declare_body_simP

/-- end §1.3 (A), rep §4: a `flush` step of the simple host. -/
theorem simple_flush_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .flush iid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr :=
  simple_flush_step_of_P hstep hcall flush_simP

/-- end §1.3 (A), rep §2: a `checkpoint` step of the simple host; the owner's freshness is the draw's (`FreshDraw`). -/
theorem simple_checkpoint_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .checkpoint iid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr :=
  simple_checkpoint_step_of_P hstep hcall checkpoint_simP

/-- end §1.3 (A), rep §2: a `commitCp` step of the simple host. -/
theorem simple_commit_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {tid : TokenId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .commitCp iid tid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr :=
  simple_commit_step_of_P hstep hcall commit_checkpoint_owned_simP

/-- end §1.3 (A), rep §2: a `rollbackCp` step of the simple host. -/
theorem simple_rollback_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {tid : TokenId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .rollbackCp iid tid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A), m1a §6.5: a query step (`whnfUnder`, `inferUnder`, `defEqUnder`) of the simple host. -/
theorem simple_query_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : match ev.call with | .whnfUnder .. | .inferUnder .. | .defEqUnder .. => True | _ => False) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A): a `newInput` step of the simple host. -/
theorem simple_newInput_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {threads : NonZeroUsize}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .newInput threads) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A): a step of one of the other calls (the builders, `inspect`, `viewOp`, `releaseMem`, `takeRelease`)
of the simple host. -/
theorem simple_other_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : match ev.call with
      | .strName .. | .numName .. | .level .. | .node ..
      | .inspect .. | .viewOp .. | .releaseMem _ | .takeRelease _ => True
      | _ => False) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A): every step of the simple host simulates its model step. -/
theorem simple_step_sim {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws') :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  match hc : ev.call with
  | .declare _ _ => exact simple_declare_step hstep hc
  | .flush _ => exact simple_flush_step hstep hc
  | .checkpoint _ => exact simple_checkpoint_step hstep hc
  | .commitCp _ _ => exact simple_commit_step hstep hc
  | .rollbackCp _ _ => exact simple_rollback_step hstep hc
  | .newInput _ => exact simple_newInput_step hstep hc
  | .whnfUnder .. | .inferUnder .. | .defEqUnder .. => exact simple_query_step hstep (by rw [hc]; trivial)
  | .strName .. | .numName .. | .level .. | .node .. | .inspect .. | .viewOp .. | .releaseMem _ | .takeRelease _ =>
    exact simple_other_step hstep (by rw [hc]; trivial)

/-- Caller drops between two steps keep the simulation relation: a host state projecting onto the state before the
drops has one projecting onto the state after them, with the same relation, meaning map and owners. -/
theorem simple_afterDrops_sim {st pre : SimpleState} {draws : Draws} {hst : HostState}
    {ms : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hdrops : SimpleState.AfterDrops st pre) (hproj : hst.toSimple = st)
    (hsim : HostSim hst k g tids ownerOf ctr) (hms : MeaningMatchesState hst ms)
    (hown : DrawOwners draws hst.nextTokenEvent ownerOf) :
    ∃ hpre : HostState, hpre.toSimple = pre ∧ HostSim hpre k g tids ownerOf ctr ∧
      MeaningMatchesState hpre ms ∧ DrawOwners draws hpre.nextTokenEvent ownerOf := by
  sorry

/-- end §1.3 (A): a run of the simple host gives the meaning sequence and the per-input model trajectories that
`pure_kernel_sound` assembles into `SoundTranscript tr` (the simple-host counterpart of `execToConcurrent_trace_sim`). -/
theorem pure_session_trace_sim {tr : Transcript}
    (hrun : SimpleHost.RunsOf pureSessionProgram tr) :
    ∃ ms : Nat → InputId → Meaning,
      Readable tr ms ∧
      ∃ (k : Nat → InputId → Model.K) (tids : Nat → InputId → List TokenId),
        (∀ iid, k 0 iid = Model.K.init ∧ tids 0 iid = []) ∧
        (∀ i ev iid, tr[i]? = some ev →
          ModelEventSim ms iid i ev (k i iid) (k (i + 1) iid) (tids i iid) (tids (i + 1) iid)) := by
  sorry

/-- end §1.3 (A), pure soundness: every transcript the simple host produces with the generated session program is
sound. Assembled from the per-call rows through `pure_session_trace_sim` and `kernel_sound_of_trace_sim`. -/
theorem pure_kernel_sound {tr : Transcript} (hrun : SimpleHost.RunsOf pureSessionProgram tr) :
    SoundTranscript tr := by
  obtain ⟨ms, hread, k, tids, hinit, hstep⟩ := pure_session_trace_sim hrun
  exact ⟨ms, hread, kernel_sound_of_trace_sim tr ms k tids hinit hstep⟩

end Layered.Stateful
