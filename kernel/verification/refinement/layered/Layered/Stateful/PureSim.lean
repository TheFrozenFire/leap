import Layered.Stateful.StepSim
import Layered.Stateful.Flush
import Layered.Stateful.FlushP
import LeapRefinement.EndStatement.ToSimple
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
checkpoint owners and the per-input counters are tied to the draws (`DrawInv`), whose freshness the reply rules give.

The milestone 3 and 4 simulations are applied through their pure-run forms (`declare_body_simP`, `flush_simP`,
`checkpoint_simP`, `commit_checkpoint_owned_simP`, `whnf_under_simP`, `infer_under_simP`, `is_def_eq_under_simP`). Each concludes the same predicate as its source
theorem (`DeclareSimPost`, `FlushSimPost`, `CheckpointSimPost`, `CommitSimPost`, `WhnfSimPost`, `InferSimPost`, `DefEqSimPost`, each the source theorem's
conclusion with the marks of the witness ghost fixed (`….source`), over the entry body's run on the generated program's replies (`pureSessionProgram.closures`). A body
that reaches no pool, catch or draw site (`declare`) takes pointwise legality (`AllReplies (LegalReply …)`); one that
does (`flush`, `checkpoint`, `commit_checkpoint`, the three queries) takes the connected derivation `SimpleReplies` of the replies it
consumes, from a state without outstanding handles (`stateful-layer-plan.md` §4 row 5). A body that reaches the
cancellation poll has no source equation on a legal cursor, so each is proved by replaying the source proof against
the evaluator's knot contracts and the run-level contract of `positive`'s budget beat.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check Layered.Session
open Leap.Host Leap.Host.PureRun
open Leap.Host.Occurrence (Body)
open Leap.Host.Transfer (ArcReplyOK)

/-- The draws' invariant over a host state's checkpoint events and the per-input owner counters: the owner of each of
the first `n` checkpoint events is a drawn identity, and each input's counter is zero or at most an identity drawn for
that input. -/
def DrawInv (draws : Draws) (n : Nat) (ownerOf : Nat → U64) (ctr : InputId → Nat) : Prop :=
  (∀ oid, oid < n → ∃ iid, (iid, ownerOf oid) ∈ draws) ∧
  ∀ iid, ctr iid = 0 ∨ ∃ v, (iid, v) ∈ draws ∧ ctr iid ≤ v.val

/-- end §1.3 (A), one step of the simple host from `pre` with `draws` to `post` with `draws'` for the event `ev`:
from every host state projecting onto `pre` that carries the simulation relation, the meaning map and the draws'
invariant, some host state projecting onto `post` carries them after the model step (`StepSimStep`). -/
def SimpleStepSim (draws : Draws) (pre : SimpleState) (ev : Event) (post : SimpleState) (draws' : Draws)
    (msPre : InputId → Meaning) (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : InputId → Nat) : Prop :=
  ∀ hpre : HostState, hpre.toSimple = pre → HostSim hpre k g tids ownerOf ctr →
    MeaningMatchesState hpre msPre → DrawInv draws hpre.nextTokenEvent ownerOf ctr →
    ∃ (hpost : HostState) (obs : HostObs ev.call) (k' : InputId → Model.K) (g' : InputId → RepGhost)
      (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat),
      hpost.toSimple = post ∧
      StepSimStep hpre ⟨ev.call, hpre, ev.ret, hpost, obs⟩ msPre (stepMeaningPost msPre hpost)
        k g tids ownerOf ctr k' g' tids' ownerOf' ctr' ∧
      DrawInv draws' hpost.nextTokenEvent ownerOf' ctr'

/-! ### The milestone 3 and 4 conclusions, shared by the source and pure-run theorems -/

/-- m1a §6, m3-inductive §1: what a declare run from `s` to `s'` with result `r` establishes. -/
def DeclareSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (raw : declaration.Declaration)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ d, DenotesDeclaration s raw d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ d, Model.Step k (.declare d) .err k') ∧
      k' = { k with failed := true } ∧ RepFailed s' k' g' ctr)

/-- rep §4, frame §4: what a flush run from `s` to `s'` with result `r` establishes. -/
def FlushSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
    ArenasExtend s s' ∧
    (r = .Ok () → k' = k.flushed ∧ g' = g ∧ ArenasExtend s' s ∧
      s'.jobs.val = [] ∧ Rep s' k' g ctr) ∧
    (∀ err, r = .Err err → k' = { k with failed := true } ∧ g'.marks = g.marks ∧ RepFailed s' k' g' ctr)

/-- rep §2: what a checkpoint run from `s` to `s'` with result `r` establishes, the new mark carrying token `tid`. -/
def CheckpointSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (tid : TokenId)
    (r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)) (s' : parse.Input) :
    Prop :=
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
      Model.Step k .checkpoint .err k' ∧ g'.marks = g.marks ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr))

/-- rep §2: what a commit run of the innermost owned mark `m` from `s` to `s'` with result `r` establishes. -/
def CommitSimPost (s : parse.Input) (k : Model.K) (m : SavedMark) (rest : List SavedMark) (rows : U32 → Option env.Decl)
    (ctr cut : Nat) (krest : List Nat)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    ArenasExtend s s' ∧
    (r = .Ok () →
      k' = { k.flushed with marks := krest } ∧
      g' = ⟨rows, rest⟩ ∧
      Model.Step { k with marks := cut :: krest } .commit .ok k' ∧
      Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      Model.Step { k with marks := cut :: krest } .commit .err k' ∧
      k'.failed = true ∧ g'.marks = m :: rest ∧ RepFailed s' k' g' ctr)

/-- `DeclareSimPost` is the conclusion of the source `declare_body_sim` with the marks of the witness ghost fixed. -/
theorem DeclareSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : DeclareSimPost s k g ctr raw r s') :
  ∃ k' g',
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ d, DenotesDeclaration s raw d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ d, Model.Step k (.declare d) .err k') ∧
      k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  obtain ⟨k', g', -, h⟩ := h
  exact ⟨k', g', h⟩

/-- `FlushSimPost` is the conclusion of the source `flush_sim` with the marks of the witness ghost fixed. -/
theorem FlushSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : FlushSimPost s k g ctr r s') :
  ∃ k' g',
    Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
    ArenasExtend s s' ∧
    (r = .Ok () → k' = k.flushed ∧ g' = g ∧ ArenasExtend s' s ∧
      s'.jobs.val = [] ∧ Rep s' k' g ctr) ∧
    (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  obtain ⟨k', g', h1, h2, h3, h4⟩ := h
  exact ⟨k', g', h1, h2, h3, fun err he => ⟨(h4 err he).1, (h4 err he).2.2⟩⟩

/-- `CheckpointSimPost` is the conclusion of the source `checkpoint_sim` with the marks of the witness ghost fixed. -/
theorem CheckpointSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {tid : TokenId}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : CheckpointSimPost s k g ctr tid r s') :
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
  obtain ⟨k', g', h1, h2, h3⟩ := h
  exact ⟨k', g', h1, h2, fun err he => ⟨(h3 err he).1, (h3 err he).2.2⟩⟩

/-- `CommitSimPost` is the conclusion of the source `commit_checkpoint_owned_sim` with the marks of the witness ghost fixed. -/
theorem CommitSimPost.source {s : parse.Input} {k : Model.K} {m : SavedMark} {rest : List SavedMark} {rows : U32 → Option env.Decl}
    {ctr cut : Nat} {krest : List Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : CommitSimPost s k m rest rows ctr cut krest r s') :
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
  obtain ⟨k', g', h1, h2, h3⟩ := h
  exact ⟨k', g', h1, h2, fun err he => ⟨(h3 err he).1, (h3 err he).2.1, (h3 err he).2.2.2⟩⟩

/-! ### Milestone 3 and 4 simulations over pure runs -/

/-- m1a §6, m3-inductive §1, end §1.3 (A): `declare_body_sim` for the public declare's body run on the generated
program's replies. Declare reaches no pool, catch or draw site, so each reply is legal on its own. -/
theorem declare_body_simP {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Leap.Host.Twin.Body.Kernel.declaration.Input.declare s raw) q = .ok (r, s')) :
    DeclareSimPost s k g ctr raw r s' := by
  sorry

/-- rep §4, frame §4, end §1.3 (A): `flush_sim` for the flush body's run on replies that obey the simple host's rules
from a state without outstanding handles. The workers' runs are the generated `Work.run` sub-runs the `waitOk`
replies carry, so no worker contract is assumed. -/
theorem flush_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush s) used rest (r, s')) :
    FlushSimPost s k g ctr r s' := by
  sorry

/-- rep §2, end §1.3 (A): `checkpoint_sim` for the checkpoint body's run on replies that obey the simple host's rules
from a state without outstanding handles. The input's counter is zero or bounded by one of its draws (`hctr`); a
successful checkpoint's owner is the identity drawn in this run, fresh for the starting draws, so it exceeds the
counter. -/
theorem checkpoint_simP {iid : InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    {tid : TokenId}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ σ.draws ∧ ctr ≤ v.val)
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures (some iid) σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint s) used rest (r, s')) :
    CheckpointSimPost s k g ctr tid r s' ∧
      ∀ cp, r = .Ok cp → FreshDraw σ.draws iid cp.owner ∧ (iid, cp.owner) ∈ σ'.draws := by
  sorry

/-- rep §2, end §1.3 (A): `commit_checkpoint_owned_sim` for the commit body's run on replies that obey the simple
host's rules from a state without outstanding handles. -/
theorem commit_checkpoint_owned_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest' : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s { k with marks := cut :: krest } ⟨rows, m :: rest'⟩ ctr)
    (hinv : Model.Inv { k with marks := cut :: krest })
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint s m.cp) used rest
      (r, s')) :
    CommitSimPost s k m rest' rows ctr cut krest r s' := by
  sorry

/-! ### Queries -/

/-- m1a §6.5: what a `whnf_under` run from `s` to `s'` with result `r` establishes. -/
def WhnfSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (params : alloc.vec.Vec U32) (e : U32)
    (n : Usize) (r : core.result.Result U32 (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (∀ res, r = .Ok res →
      ∃ ps tm resTm,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
        Model.Step k (.query (.whnf ps tm n.val)) (.answer (.term resTm)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr))

/-- m1a §6.5: what an `infer_under` run from `s` to `s'` with result `r` establishes. -/
def InferSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (params : alloc.vec.Vec U32) (e : U32)
    (n : Usize) (r : core.result.Result U32 (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (∀ res, r = .Ok res →
      ∃ ps tm resTm,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
        Model.Step k (.query (.infer ps tm n.val)) (.answer (.term resTm)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr))

/-- m1a §6.5: what an `is_def_eq_under` run from `s` to `s'` with result `r` establishes. -/
def DefEqSimPost (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (params : alloc.vec.Vec U32) (a b : U32)
    (n : Usize) (r : core.result.Result Bool (error_ast.Error error.Diagnostic)) (s' : parse.Input) : Prop :=
  ∃ k' g',
    g'.marks = g.marks ∧ ArenasExtend s s' ∧
    (∀ eq, r = .Ok eq →
      ∃ ps ta tb,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧
        Model.Step k (.query (.defEq ps ta tb n.val)) (.answer (.flag eq)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr))

/-- `WhnfSimPost` is the conclusion of the source `whnf_under_sim` with the marks of the witness ghost fixed. -/
theorem WhnfSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {params : alloc.vec.Vec U32} {e : U32}
    {n : Usize} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : WhnfSimPost s k g ctr params e n r s') :
  ∃ k' g',
    ArenasExtend s s' ∧
    (∀ res, r = .Ok res →
      ∃ ps tm resTm,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
        Model.Step k (.query (.whnf ps tm n.val)) (.answer (.term resTm)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr)) := by
  obtain ⟨k', g', -, h⟩ := h
  exact ⟨k', g', h⟩

/-- `InferSimPost` is the conclusion of the source `infer_under_sim` with the marks of the witness ghost fixed. -/
theorem InferSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {params : alloc.vec.Vec U32} {e : U32}
    {n : Usize} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : InferSimPost s k g ctr params e n r s') :
  ∃ k' g',
    ArenasExtend s s' ∧
    (∀ res, r = .Ok res →
      ∃ ps tm resTm,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
        Model.Step k (.query (.infer ps tm n.val)) (.answer (.term resTm)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr)) := by
  obtain ⟨k', g', -, h⟩ := h
  exact ⟨k', g', h⟩

/-- `DefEqSimPost` is the conclusion of the source `is_def_eq_under_sim` with the marks of the witness ghost fixed. -/
theorem DefEqSimPost.source {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {params : alloc.vec.Vec U32} {a b : U32}
    {n : Usize} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)} {s' : parse.Input}
    (h : DefEqSimPost s k g ctr params a b n r s') :
  ∃ k' g',
    ArenasExtend s s' ∧
    (∀ eq, r = .Ok eq →
      ∃ ps ta tb,
        List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
        DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧
        Model.Step k (.query (.defEq ps ta tb n.val)) (.answer (.flag eq)) k' ∧
        Rep s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      (∃ q, Model.Step k (.query q) .err k') ∧
      (k'.failed = false → Rep s' k' g' ctr) ∧
      (k'.failed = true → RepFailed s' k' g' ctr)) := by
  obtain ⟨k', g', -, h⟩ := h
  exact ⟨k', g', h⟩

/-- m1a §6.5, end §1.3 (A): `whnf_under_sim` for the body's run on replies that obey the simple host's rules from a
state without outstanding handles (the query's flush reaches the pool and a catch site). -/
theorem whnf_under_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.whnf_under s params e n) used rest (r, s')) :
    WhnfSimPost s k g ctr params e n r s' := by
  sorry

/-- m1a §6.5, end §1.3 (A): `infer_under_sim` for the body's run on replies that obey the simple host's rules from a
state without outstanding handles. -/
theorem infer_under_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.infer_under s params e n) used rest (r, s')) :
    InferSimPost s k g ctr params e n r s' := by
  sorry

/-- m1a §6.5, end §1.3 (A): `is_def_eq_under_sim` for the body's run on replies that obey the simple host's rules
from a state without outstanding handles. -/
theorem is_def_eq_under_simP {o : Option InputId} {used rest : Cursor pureSignature} {σ σ' : ReplyState}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {a b : U32} {n : Usize}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hσ : σ.handles = [])
    (hq : SimpleReplies pureSessionProgram.closures o σ used σ')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.is_def_eq_under s params a b n) used rest
      (r, s')) :
    DefEqSimPost s k g ctr params a b n r s' := by
  sorry

/-! ### Reply states -/

/-- Draws only grow along a reply derivation: every draw of the starting state is a draw of the final state. The
`checkpoint_simP` proof uses it to carry freshness from the draw site back to the starting draws. -/
theorem SimpleReplies.draws_sub {c : PureClosures} {o : Option InputId} {σ σ' : ReplyState}
    {q : Cursor pureSignature} (h : SimpleReplies c o σ q σ') : ∀ p ∈ σ.draws, p ∈ σ'.draws := by
  induction h using SimpleReplies.rec
    (motive_1 := fun before _ after _ => ∀ p ∈ before.draws, p ∈ after.draws)
  all_goals try intro p hp
  all_goals first
    | assumption
    | exact List.mem_cons_of_mem _ (by assumption)
    | rwa [‹FileStep _ _ _ _›.1]
    | solve_by_elim

/-! ### The per-call steps -/

/-- end §1.3 (A), m1a §6, m3-inductive: a `declare` step, given the pure-run declare simulation `declare_body_simP`.
The bookkeeping around it: the entry's run is the body's run on the step's cursor, whose replies are legal one by one
(`SimpleReplies.allLegal`). The target input's `HostSim.liveInv` arm selects the case: a represented input (`Rep`)
uses `hP`; an already-failed input (`RepFailed`) refuses at `transaction_ready` before reaching any site, which the
step proves on the twin's body directly. The post-state's host state, meaning map and draws' invariant follow. -/
theorem simple_declare_step_of_P {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {d : declaration.Declaration}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .declare iid d)
    (hP : type_of% @declare_body_simP) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A), rep §4: a `flush` step, given the pure-run flush simulation `flush_simP`. The bookkeeping around it:
the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey the rules from the
step's draws without handles. The target input's `HostSim.liveInv` arm selects the case: a represented input (`Rep`)
uses `hP`; an already-failed input (`RepFailed`) refuses at `transaction_ready` before reaching any site, which the
step proves on the twin's body directly. The post-state's host state, meaning map and draws' invariant follow. -/
theorem simple_flush_step_of_P {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .flush iid)
    (hP : type_of% @flush_simP) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A), rep §2: a `checkpoint` step, given the pure-run checkpoint simulation `checkpoint_simP`. The
bookkeeping around it: the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey
the rules from the step's draws without handles. The target input's `HostSim.liveInv` arm selects the case: a
represented input (`Rep`) uses `hP`, with `hctr` from the draws' invariant; an already-failed input (`RepFailed`)
refuses before reaching any site, which the step proves on the twin's body directly. On success the new token's owner
is the fresh draw `checkpoint_simP` returns, which re-establishes the draws' invariant for the new event and for the
input's counter. -/
theorem simple_checkpoint_step_of_P {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .checkpoint iid)
    (hP : type_of% @checkpoint_simP) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A), rep §2: a `commitCp` step, given the pure-run commit simulation `commit_checkpoint_owned_simP`. The
bookkeeping around it: the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey
the rules from the step's draws without handles. The target input's `HostSim.liveInv` arm and the token select the
case: a represented input whose innermost mark is the token's (`Rep`, owned) uses `hP`; an already-failed input
(`RepFailed`) and a token that is not the innermost mark's (unowned, refused by `owns_checkpoint_iff` before the
flush) refuse before reaching any site, which the step proves on the twin's body directly. The post-state's host
state, meaning map and draws' invariant follow. -/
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
  simple_declare_step_of_P hstep hcall @declare_body_simP

/-- end §1.3 (A), rep §4: a `flush` step of the simple host. -/
theorem simple_flush_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .flush iid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr :=
  simple_flush_step_of_P hstep hcall @flush_simP

/-- end §1.3 (A), rep §2: a `checkpoint` step of the simple host. -/
theorem simple_checkpoint_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .checkpoint iid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr :=
  simple_checkpoint_step_of_P hstep hcall @checkpoint_simP

/-- end §1.3 (A), rep §2: a `commitCp` step of the simple host. -/
theorem simple_commit_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {tid : TokenId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .commitCp iid tid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr :=
  simple_commit_step_of_P hstep hcall @commit_checkpoint_owned_simP

/-- end §1.3 (A), rep §2: a `rollbackCp` step of the simple host. -/
theorem simple_rollback_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {tid : TokenId}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .rollbackCp iid tid) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A), m1a §6.5: a `whnfUnder` step, given the pure-run query simulation `whnf_under_simP`. The bookkeeping around it:
the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey the rules from the
step's draws without handles. The target input's `HostSim.liveInv` arm selects the case: a represented input (`Rep`)
uses `hP`. On an already-failed input (`RepFailed`) the query first validates its parameters and terms
(`valid_name`, `valid_expr`, arena lookups that may read pages) and then refuses at `transaction_ready`; the step carries
the validators' legal prefix into that refusal, which does not rely on the input being unpacked. The post-state's host
state, meaning map and draws' invariant follow. -/
theorem simple_whnf_step_of_P {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {ps : List U32} {e : U32} {n : Usize}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .whnfUnder iid ps e n)
    (hP : type_of% @whnf_under_simP) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A), m1a §6.5: a `whnfUnder` step of the simple host. -/
theorem simple_whnf_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {ps : List U32} {e : U32} {n : Usize}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .whnfUnder iid ps e n) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr :=
  simple_whnf_step_of_P hstep hcall @whnf_under_simP

/-- end §1.3 (A), m1a §6.5: a `inferUnder` step, given the pure-run query simulation `infer_under_simP`. The bookkeeping around it:
the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey the rules from the
step's draws without handles. The target input's `HostSim.liveInv` arm selects the case: a represented input (`Rep`)
uses `hP`. On an already-failed input (`RepFailed`) the query first validates its parameters and terms
(`valid_name`, `valid_expr`, arena lookups that may read pages) and then refuses at `transaction_ready`; the step carries
the validators' legal prefix into that refusal, which does not rely on the input being unpacked. The post-state's host
state, meaning map and draws' invariant follow. -/
theorem simple_infer_step_of_P {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {ps : List U32} {e : U32} {n : Usize}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .inferUnder iid ps e n)
    (hP : type_of% @infer_under_simP) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A), m1a §6.5: a `inferUnder` step of the simple host. -/
theorem simple_infer_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {ps : List U32} {e : U32} {n : Usize}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .inferUnder iid ps e n) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr :=
  simple_infer_step_of_P hstep hcall @infer_under_simP

/-- end §1.3 (A), m1a §6.5: a `defEqUnder` step, given the pure-run query simulation `is_def_eq_under_simP`. The bookkeeping around it:
the entry's run is the body's run on the step's whole cursor (`rest = []`), whose replies obey the rules from the
step's draws without handles. The target input's `HostSim.liveInv` arm selects the case: a represented input (`Rep`)
uses `hP`. On an already-failed input (`RepFailed`) the query first validates its parameters and terms
(`valid_name`, `valid_expr`, arena lookups that may read pages) and then refuses at `transaction_ready`; the step carries
the validators' legal prefix into that refusal, which does not rely on the input being unpacked. The post-state's host
state, meaning map and draws' invariant follow. -/
theorem simple_defEq_step_of_P {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {ps : List U32} {a b : U32} {n : Usize}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .defEqUnder iid ps a b n)
    (hP : type_of% @is_def_eq_under_simP) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr := by
  sorry

/-- end §1.3 (A), m1a §6.5: a `defEqUnder` step of the simple host. -/
theorem simple_defEq_step {draws draws' : Draws} {pre post : SimpleState} {ev : Event}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat} {iid : InputId} {ps : List U32} {a b : U32} {n : Usize}
    (hstep : SimpleStep pureSessionProgram draws pre ev post draws')
    (hcall : ev.call = .defEqUnder iid ps a b n) :
    SimpleStepSim draws pre ev post draws' msPre k g tids ownerOf ctr :=
  simple_defEq_step_of_P hstep hcall @is_def_eq_under_simP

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
  | .whnfUnder .. => exact simple_whnf_step hstep hc
  | .inferUnder .. => exact simple_infer_step hstep hc
  | .defEqUnder .. => exact simple_defEq_step hstep hc
  | .strName .. | .numName .. | .level .. | .node .. | .inspect .. | .viewOp .. | .releaseMem _ | .takeRelease _ =>
    exact simple_other_step hstep (by rw [hc]; trivial)

/-- Caller drops between two steps keep the simulation relation: a host state projecting onto the state before the
drops has one projecting onto the state after them, with the same relation, meaning map and draws' invariant. -/
theorem simple_afterDrops_sim {st pre : SimpleState} {draws : Draws} {hst : HostState}
    {ms : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hdrops : SimpleState.AfterDrops st pre) (hproj : hst.toSimple = st)
    (hsim : HostSim hst k g tids ownerOf ctr) (hms : MeaningMatchesState hst ms)
    (hdraws : DrawInv draws hst.nextTokenEvent ownerOf ctr) :
    ∃ hpre : HostState, hpre.toSimple = pre ∧ HostSim hpre k g tids ownerOf ctr ∧
      MeaningMatchesState hpre ms ∧ DrawInv draws hpre.nextTokenEvent ownerOf ctr := by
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
