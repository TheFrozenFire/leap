import Layered.Stateful.Inductive
import Layered.Stateful.Flush
import LeapRefinement.Statement.AnswerSim
import LeapRefinement.Statement.NonVacuous
import LeapRefinement.Host.Concurrent

/-!
# Milestone 5 simulation-to-trace bridge (`Layered.Stateful.StepSim`)

Connects Milestones 2–4 (`Layered.Stateful.{Marks,Query,Declare,Inductive,Flush}`) and the
concurrent host layer (`LeapRefinement.Host.Concurrent`) to `Leap.Statement.kernel_sound`:
1. Handle-meaning extraction (`defaultMeaning`, `meaningOfInput`, freeze-on-drop `meaningAt`) and
   exact equivalences between `Meaning` decoding and `Layered.Sim.Denotes*` (including 2a-6
   `eraseQuotMetaRow` for `Meaning.readRow`).
2. Process-wide host simulation invariant (`HostTokensOK`, `HostSim`), framing across
   `HostFrameBetween`, and `OwnsActiveCheckpoint ↔ inp.transaction = some cp.owner`.
3. Per-step `StepGraph` simulation decomposed across all 17 `Call` arms (all 11 `InspectOp`s and
   both `ViewCallOp`s).
4. Concurrent `ExecToConcurrent` bridge via `ExecToConcurrent.to_bodyEq`: pure-arm `BodyEq →
   SourceEq` plus the 8 effectful `BodyEq` core-lifting lemmas (`declareCore`, `flushCore`,
   `checkpointCore`, `commitCore`, `rollbackCore`, `whnfCore`, `inferCore`, `defEqCore`),
   yielding `Readable tr ms` and `ModelEventSim` along the entire prefix.
5. Top-level M5 assembly (`kernel_sound_assembled`) combining `non_vacuous_of_host`,
   `execToConcurrent_trace_sim`, and `kernel_sound_of_trace_sim`.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Layered.Sim Layered.Check
  Layered.Session

/-! ### 1. Handle meaning extraction (`defaultMeaning`, `meaningOfInput`, `meaningAt`) -/

/-- Default handle meaning for unallocated or empty inputs: handle `0` denotes `.anonymous` and
`.zero`, and all other handles are undefined. -/
def defaultMeaning : Meaning where
  «name» := fun h => if h = 0#u32 then some .anonymous else none
  level := fun h => if h = 0#u32 then some .zero else none
  term := fun _ => none

/-- Extract the handle `Meaning` of a concrete `parse.Input` from its arena denotation relations.
Under `RepPhysFailed`, `DenotesName`, `DenotesLevel`, and `DenotesTerm` are functional (unique
when defined), so each field returns `some v` iff the corresponding `Denotes*` relation holds. -/
noncomputable def meaningOfInput (s : parse.Input) : Meaning where
  «name» := fun h =>
    open Classical in
    if hex : ∃ nm, DenotesName s h nm then some hex.choose else none
  level := fun h =>
    open Classical in
    if hex : ∃ u, DenotesLevel s h u then some hex.choose else none
  term := fun h =>
    open Classical in
    if hex : ∃ t, DenotesTerm s h t then some hex.choose else none

/-- Freeze-on-drop handle meaning across a sequence of host states (`stateful-layer-end.md` §2.1):
at step `0`, `defaultMeaning`; at step `i + 1`, `meaningOfInput inp` if `iid` is live in `st (i + 1)`,
otherwise frozen at `meaningAt st i iid`. -/
noncomputable def meaningAt (st : Nat → HostState) : Nat → InputId → Meaning
  | 0, _ => defaultMeaning
  | i + 1, iid =>
      match (st (i + 1)).inputs iid with
      | some inp => meaningOfInput inp
      | none => meaningAt st i iid

theorem meaningOfInput_name_iff {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {h : U32} {nm : Model.Name} :
    (meaningOfInput s).name h = some nm ↔ DenotesName s h nm := by
  sorry

theorem meaningOfInput_level_iff {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {h : U32} {u : Model.ULevel} :
    (meaningOfInput s).level h = some u ↔ DenotesLevel s h u := by
  sorry

theorem meaningOfInput_term_iff {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {h : U32} {t : Model.Term} :
    (meaningOfInput s).term h = some t ↔ DenotesTerm s h t := by
  sorry

theorem meaningOfInput_base {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) :
    (meaningOfInput s).name 0#u32 = some .anonymous ∧
    (meaningOfInput s).level 0#u32 = some .zero := by
  sorry

theorem meaningOfInput_readNameKey_iff {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {nk : env.NameKey} {nm : Model.Name} :
    (meaningOfInput s).readNameKey nk = some nm ↔
      match nk with
      | .Root => nm = .anonymous
      | .Str pfx str => ∃ p s', DenotesName s pfx p ∧ strToUTF8? str = some s' ∧ nm = .str p s'
      | .Num pfx k => ∃ p, DenotesName s pfx p ∧ nm = .num p k.val := by
  sorry

theorem meaningOfInput_readUniv_iff {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {u : level_ast.Univ} {l : Model.ULevel} :
    (meaningOfInput s).readUniv u = some l ↔
      match u with
      | .Zero => l = .zero
      | .Param n => ∃ nm, DenotesName s n nm ∧ l = .param nm
      | .Succ a => ∃ la, DenotesLevel s a la ∧ l = .succ la
      | .Max a b => ∃ la lb, DenotesLevel s a la ∧ DenotesLevel s b lb ∧ l = .max la lb
      | .IMax a b => ∃ la lb, DenotesLevel s a la ∧ DenotesLevel s b lb ∧ l = .imax la lb := by
  sorry

theorem meaningOfInput_readNode_iff {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {nd : expr_ast.Node} {t : Model.Term} :
    (meaningOfInput s).readNode nd = some t ↔
      match nd with
      | .Bound i => t = .bound i.val
      | .Free i => t = .free i.val
      | .«Sort» l => ∃ u, DenotesLevel s l u ∧ t = .sort u
      | .Const n us =>
          ∃ nm ls, DenotesName s n nm ∧
            List.Forall₂ (DenotesLevel s) (UniverseArgs.toList us) ls ∧ t = .const nm ls
      | .App f a => ∃ tf ta, DenotesTerm s f tf ∧ DenotesTerm s a ta ∧ t = .app tf ta
      | .Lam d b => ∃ td tb, DenotesTerm s d td ∧ DenotesTerm s b tb ∧ t = .lam td tb
      | .Pi d b => ∃ td tb, DenotesTerm s d td ∧ DenotesTerm s b tb ∧ t = .pi td tb
      | .Let ty v b =>
          ∃ tty tv tb, DenotesTerm s ty tty ∧ DenotesTerm s v tv ∧ DenotesTerm s b tb ∧
            t = .letE tty tv tb
      | .Proj owner idx a =>
          ∃ nm ta, DenotesName s owner nm ∧ DenotesTerm s a ta ∧ t = .proj nm idx.val ta
      | .Nat k => t = .natLit k.val
      | .Str str => t = .strLit str := by
  sorry

theorem meaningOfInput_readDecl_iff {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {raw : declaration.Declaration} {d : Model.Decl} :
    (meaningOfInput s).readDecl raw = some d ↔ DenotesDeclaration s raw d := by
  sorry

/-- `DenotesRow` yields exact `Meaning.readRow` up to `eraseQuotMetaRow` (Flag 2a-6):
`Kernel.env.Kind.Quot` stores only the quotient kind string, not `family`/`eqName`. -/
theorem meaningOfInput_readRow_of_denotes {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {raw : env.Decl} {r : Model.Row}
    (hd : DenotesRow s raw r) :
    (meaningOfInput s).readRow raw = some (eraseQuotMetaRow r) := by
  sorry

theorem meaningOfInput_le_of_arenasExtend {s₀ s : parse.Input}
    {rows₀ rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hp : RepPhysFailed s rows)
    (hext : ArenasExtend s₀ s) :
    meaningOfInput s₀ ≤ meaningOfInput s := by
  sorry

theorem meaningOfInput_eq_of_mutual_arenasExtend {s₀ s : parse.Input}
    {rows₀ rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hp : RepPhysFailed s rows)
    (hext₁ : ArenasExtend s₀ s) (hext₂ : ArenasExtend s s₀) :
    meaningOfInput s₀ = meaningOfInput s := by
  sorry

theorem meaningOfInput_new {threads : NonZeroUsize} {s : parse.Input}
    (hcall : parse.Input.new threads = .ok s) :
    meaningOfInput s = defaultMeaning := by
  sorry

/-! ### 2. Process-wide host simulation invariant (`HostTokensOK`, `HostSim`) -/

/-- Cross-input checkpoint token ownership invariant tying `HostState`'s logical owner IDs
(`nextTokenEvent`, `activeOwnerIds`, `tokenOwnerIds`, `tokens`) to the physical `Checkpoint.owner`
`U64` values drawn by `next_checkpoint` and stored in each live input's `RepGhost.marks`. -/
structure HostTokensOK (st : HostState) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : Nat) : Prop where
  ownerBound : ∀ oid, oid < st.nextTokenEvent → (ownerOf oid).val ≤ ctr
  ownerInj : ∀ oid₁ oid₂, oid₁ < st.nextTokenEvent → oid₂ < st.nextTokenEvent →
    ownerOf oid₁ = ownerOf oid₂ → oid₁ = oid₂
  liveTokens : ∀ tid cp, st.tokens tid = some cp →
    ∃ oid, oid < st.nextTokenEvent ∧ tid = (oid, 0) ∧
      st.tokenOwnerIds tid = some oid ∧ cp.owner = ownerOf oid
  tokenIdsMatch : ∀ tid oid, st.tokenOwnerIds tid = some oid →
    ∃ cp, st.tokens tid = some cp ∧ tid = (oid, 0) ∧ oid < st.nextTokenEvent
  inputMarks : ∀ iid inp, st.inputs iid = some inp →
    tids iid = (st.activeOwnerIds iid).map (fun oid => (oid, 0)) ∧
    (st.activeOwnerIds iid).length = (g iid).marks.length ∧
    (∀ oid ∈ st.activeOwnerIds iid, oid < st.nextTokenEvent) ∧
    (∀ (pos oid : Nat) (m : SavedMark),
      (st.activeOwnerIds iid)[pos]? = some oid →
      (g iid).marks[pos]? = some m →
      m.cp.owner = ownerOf oid ∧
      m.tokenId = (oid, 0) ∧
      (∀ cp, st.tokens (oid, 0) = some cp → cp = m.cp))

/-- Process-wide simulation invariant across all live and retired `InputId`s in `HostState`. -/
structure HostSim (st : HostState) (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : Nat) : Prop where
  freshInputs : ∀ iid, st.nextInputId ≤ iid →
    st.inputs iid = none ∧ st.activeOwnerIds iid = [] ∧ k iid = Model.K.init ∧ tids iid = []
  liveInv : ∀ iid inp, st.inputs iid = some inp →
    if (k iid).failed then RepFailed inp (k iid) (g iid) ctr else Rep inp (k iid) (g iid) ctr
  allInv : ∀ iid, Model.Inv (k iid) ∧ StandardQuots (k iid).entries
  tokens : HostTokensOK st g tids ownerOf ctr

theorem rep_ctr_mono {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr ctr' : Nat}
    (hrep : Rep s k g ctr) (hle : ctr ≤ ctr') : Rep s k g ctr' := by
  sorry

theorem repFailed_ctr_mono {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr ctr' : Nat}
    (hfail : RepFailed s k g ctr) (hle : ctr ≤ ctr') : RepFailed s k g ctr' := by
  sorry

theorem hostSim_empty :
    HostSim HostState.empty (fun _ => Model.K.init) (fun _ => ⟨fun _ => none, []⟩)
      (fun _ => []) (fun _ => 0#u64) 0 := by
  sorry

/-- Caller-owned drops of inputs or tokens and thread-limit changes preserve `HostSim`. -/
theorem hostSim_frame_between {c : Call} {st pre : HostState} {obs : HostObs c}
    {k : InputId → Model.K} {g : InputId → RepGhost} {tids : InputId → List TokenId}
    {ownerOf : Nat → U64} {ctr : Nat}
    (hsim : HostSim st k g tids ownerOf ctr)
    (hframe : HostFrameBetween st obs pre) :
    HostSim pre k g tids ownerOf ctr := by
  sorry

/-- Under `HostSim`, `HostState`'s logical value-ID ownership predicate `OwnsActiveCheckpoint`
agrees exactly with the Rust `owns_checkpoint` check `inp.transaction = some cp.owner`, and
when it holds, `tid` is the head of `tids iid` and `cp` is the head mark's `SavedMark.cp`. -/
theorem ownsActiveCheckpoint_iff_transaction {st : HostState}
    {k : InputId → Model.K} {g : InputId → RepGhost} {tids : InputId → List TokenId}
    {ownerOf : Nat → U64} {ctr : Nat}
    {iid : InputId} {inp : parse.Input} {tid : TokenId} {cp : parse.transaction.Checkpoint}
    (hsim : HostSim st k g tids ownerOf ctr)
    (hinp : st.inputs iid = some inp) (htok : st.tokens tid = some cp) :
    (OwnsActiveCheckpoint st iid tid ↔ inp.transaction = some cp.owner) ∧
    (OwnsActiveCheckpoint st iid tid →
      ∃ m mrest trests, (g iid).marks = m :: mrest ∧ tids iid = tid :: trests ∧ cp = m.cp) := by
  sorry

/-! ### 3. Per-step `StepGraph` simulation decomposed by arm group -/

/-- Single-step `Readable` obligations between pre-step meaning `msPre` and post-step meaning
`msPost` for event `ev`. -/
structure StepReadable (msPre msPost : InputId → Meaning) (ev : Event) : Prop where
  built : BuilderAgrees msPre ev msPost
  inspected : InspectionAgrees msPost ev
  kept : ∀ iid, (ev.input ≠ iid ∨ ¬ ev.IsOkRollback) → msPre iid ≤ msPost iid
  otherInput : ∀ iid, ev.input ≠ iid → msPost iid = msPre iid
  declared : match ev.call, ev.ret with
    | .declare iid raw, .Ok () => ((msPre iid).readDecl raw).isSome
    | _, _ => True
  checkpointEq : match ev.call, ev.ret with
    | .checkpoint iid, .Ok _ => msPost iid = msPre iid
    | _, _ => True

/-- Uniform post-step witness of one simulated `CallEvent` from `HostSim st k g tids ownerOf ctr`. -/
def StepSimPost (st : HostState) (ev : CallEvent)
    (msPre msPost : InputId → Meaning)
    (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : Nat) : Prop :=
  ∃ (k' : InputId → Model.K) (g' : InputId → RepGhost)
    (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : Nat),
    HostSim ev.post k' g' tids' ownerOf' ctr' ∧
    ctr ≤ ctr' ∧
    (∀ oid, oid < st.nextTokenEvent → ownerOf' oid = ownerOf oid) ∧
    (∀ (i : Nat) (iid : InputId),
      ModelEventSim (fun t => if t ≤ i then msPre else msPost) iid i ⟨ev.call, ev.ret⟩
        (k iid) (k' iid) (tids iid) (tids' iid)) ∧
    StepReadable msPre msPost ⟨ev.call, ev.ret⟩ ∧
    (match ev.call, ev.ret with
      | .rollbackCp iid _, .Ok () =>
          ∃ m rest, (g iid).marks = m :: rest ∧ msPost iid = meaningOfInput m.inpC
      | _, _ => True)

/-- Helper computing the freeze-on-drop post-step meaning map from `msPre` and `post`. -/
noncomputable def stepMeaningPost (msPre : InputId → Meaning) (post : HostState) :
    InputId → Meaning :=
  fun iid =>
    match post.inputs iid with
    | some inp => meaningOfInput inp
    | none => msPre iid

/-- Consistency of `msPre` with `st`: every live input in `st` has `msPre iid = meaningOfInput inp`,
and every input carries `defaultMeaning`'s base handles (`0 ↦ .anonymous`, `0 ↦ .zero`). -/
def MeaningMatchesState (st : HostState) (ms : InputId → Meaning) : Prop :=
  (∀ iid inp, st.inputs iid = some inp → ms iid = meaningOfInput inp) ∧
  (∀ iid, (ms iid).name 0#u32 = some .anonymous ∧ (ms iid).level 0#u32 = some .zero)

theorem stepGraph_sim_newInput {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    {threads : NonZeroUsize}
    (hcall : ev.call = .newInput threads)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

theorem stepGraph_sim_builders {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    (hcall : match ev.call with
      | .strName .. | .numName .. | .level .. | .node .. => True
      | _ => False)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

/-- All 11 `InspectOp` arms: `getDecl` (via `get_decl_rep_sim`/`get_decl_failed_sim` + 2a-6
`meaningOfInput_readRow_of_denotes`), `nameKey`/`getLevel`/`getNode` (`InspectionAgrees`), and
the 7 read-only metadata ops (`nameText`, `nameCount`, `termCounts`, `visibleConstant`,
`declared`, `repeated`, `viewGeneration`). -/
theorem stepGraph_sim_inspect {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    {iid : InputId} {op : InspectOp}
    (hcall : ev.call = .inspect iid op)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

/-- Both `ViewCallOp` arms (`declarationName`, `displayName`) under `ViewsIdle` (`rep_view_op_idle`). -/
theorem stepGraph_sim_viewOp {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    {iid : InputId} {op : ViewCallOp}
    (hcall : ev.call = .viewOp iid op)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

theorem stepGraph_sim_memory {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    (hcall : match ev.call with | .releaseMem _ | .takeRelease _ => True | _ => False)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

theorem stepGraph_sim_declare {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    {iid : InputId} {d : declaration.Declaration}
    (hcall : ev.call = .declare iid d)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

theorem stepGraph_sim_flush {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    {iid : InputId}
    (hcall : ev.call = .flush iid)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

theorem stepGraph_sim_checkpoint {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    (hcall : match ev.call with
      | .checkpoint _ | .commitCp _ _ | .rollbackCp _ _ => True
      | _ => False)
    (hown : match ev.call, ev.ret with
      | .checkpoint _, .Ok tid => ∀ cp, ev.post.tokens tid = some cp → ctr < cp.owner.val
      | _, _ => True)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

theorem stepGraph_sim_query {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    (hcall : match ev.call with
      | .whnfUnder .. | .inferUnder .. | .defEqUnder .. => True
      | _ => False)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

/-- Full single-step `StepGraph` simulation assembling all 17 `Call` arms. -/
theorem stepGraph_sim {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    (hown : match ev.call, ev.ret with
      | .checkpoint _, .Ok tid => ∀ cp, ev.post.tokens tid = some cp → ctr < cp.owner.val
      | _, _ => True)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

/-! ### 4. Concurrent `ExecToConcurrent` → `BodyEq` → trace simulation bridge -/

/-- For all 9 pure `Call` arms (`newInput`, `strName`, `numName`, `level`, `node`, `inspect`,
`viewOp`, `releaseMem`, `takeRelease`), `armEquation` uses `Implementation.lift`, so `BodyEq`
reduces directly to `SourceEq` (and hence `StepGraph` via `stepGraph_iff_retained`). -/
theorem bodyEq_pure_to_sourceEq {ev : CallEvent} {w : ArmWitness ev.call}
    {q : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hpure : match ev.call with
      | .newInput _ | .strName .. | .numName .. | .level .. | .node ..
      | .inspect .. | .viewOp .. | .releaseMem _ | .takeRelease _ => True
      | _ => False)
    (hbody : BodyEq ev w q) :
    SourceEq ev w := by
  sorry

/-- Concurrent core-lifting lemma for `declare` (`declareCore` on `σ.replay`, `host-interface.md`):
an executed `declare` arm in `ExecToConcurrent` yields the same `StepSimPost` as `stepGraph_sim_declare`. -/
theorem bodyEq_declare_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    {iid : InputId} {d : declaration.Declaration}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .declare iid d)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for `flush` (`flushCore` on `σ.replay`, settling actual worker
closures via `ReturnedWorkers` / `BoundaryReplay`). -/
theorem bodyEq_flush_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    {iid : InputId}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .flush iid)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for `checkpoint` (`checkpointCore` on `σ.replay`), discharging
strict freshness of `cp.owner` from `σ.atom`'s `DrawSite` monotonicity. -/
theorem bodyEq_checkpoint_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    {iid : InputId}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .checkpoint iid)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for `commitCp` (`commitCore` on `σ.replay`). -/
theorem bodyEq_commit_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    {iid : InputId} {tid : TokenId}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .commitCp iid tid)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for `rollbackCp` (`rollbackCore` on `σ.replay`). -/
theorem bodyEq_rollback_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    {iid : InputId} {tid : TokenId}
    (hconc : ExecToConcurrent b pref σ)
    (hcall : (pref[idx]'hidx).call = .rollbackCp iid tid)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
  sorry

/-- Concurrent core-lifting lemma for the three query arms (`whnfCore`, `inferCore`, `defEqCore`
on `σ.replay`). -/
theorem bodyEq_query_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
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
dispatches pure arms via `ExecToConcurrent.to_bodyEq` + `bodyEq_pure_to_sourceEq` + `stepGraph_sim`
and effectful arms via the core-lifting lemmas above. -/
theorem execToConcurrent_step_sim {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    {idx : Nat} (hidx : idx < pref.length)
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : Nat}
    (hconc : ExecToConcurrent b pref σ)
    (hsim : HostSim (endState (pref.take idx)) k g tids ownerOf ctr)
    (hms : MeaningMatchesState (endState (pref.take idx)) msPre) :
    let ev := pref[idx]'hidx
    StepSimPost (endState (pref.take idx)) ev msPre (stepMeaningPost msPre ev.post)
      k g tids ownerOf ctr := by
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

/-! ### 5. Top-level M5 assembly to `kernel_sound` -/

/-- End-to-end M5 assembly: combines `non_vacuous_of_host` (`Statement/NonVacuous.lean`),
`execToConcurrent_trace_sim`, and `kernel_sound_of_trace_sim` (`Statement/AnswerSim.lean`) to
prove the exact conclusion of `Leap.Statement.kernel_sound`. -/
theorem kernel_sound_assembled (b : BuildIdentity) (host : ExtractionAndHostPremises b) :
    NonVacuous b ∧
    ∀ (tr : Transcript), Runs b tr →
      ∃ ms, Readable tr ms ∧
      ∃ (envAt : (i : Nat) → i ≤ tr.length → InputId →
          Σ ζ : Metalean.Sigs, Σ E : Metalean.Env ζ, Roles E),
        (∀ i (hi : i ≤ tr.length) iid,
          let E := (envAt i hi iid).2.1
          let ρ := (envAt i hi iid).2.2
          Metalean.EnvWF E ∧
          Realizes E ρ (accepted (tr.take i) ms iid) ∧
          (∀ j ev, j < i → tr[j]? = some ev → ev.input = iid → ev.SinceLastRollback tr j i →
            InspectAnswerHolds E ρ (accepted (tr.take i) ms iid) (ms (j + 1) iid) ev) ∧
          (∀ ds', ds'.Sublist (accepted (tr.take i) ms iid) →
            DepClosed (accepted (tr.take i) ms iid) ds' → StandardAxioms ds' →
            ∃ (ζ' : Metalean.Sigs) (E' : Metalean.Env ζ') (ρ' : Roles E'),
              Metalean.EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E')) ∧
        (∀ j (hj : j < tr.length) ev, tr[j]? = some ev →
          QueryAnswerHolds (envAt (j + 1) hj ev.input).2.1 (envAt (j + 1) hj ev.input).2.2
            (ms (j + 1) ev.input) ev) ∧
        (∀ i₀ i (hi₀ : i₀ ≤ tr.length) (hi : i ≤ tr.length) iid,
          i₀ ≤ i → NoRollbackBetween tr iid i₀ i →
          EnvExtends (envAt i₀ hi₀ iid).2.1 (envAt i₀ hi₀ iid).2.2
            (envAt i hi iid).2.1 (envAt i hi iid).2.2) := by
  sorry

end Layered.Stateful
