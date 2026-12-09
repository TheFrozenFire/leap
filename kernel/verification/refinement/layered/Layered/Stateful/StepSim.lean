import Layered.Stateful.Inductive
import Layered.Stateful.Flush
import LeapRefinement.Statement.AnswerSim
import LeapRefinement.Statement.NonVacuous
import LeapRefinement.Host.Concurrent
import LeapRefinement.Host.AttemptFinish
import LeapRefinement.Host.BudgetPoll
import LeapRefinement.Host.WorkerProgram
import LeapRefinement.Host.Transfer.Exclusive

/-!
# Milestone 5 simulation-to-trace bridge (`Layered.Stateful.StepSim`)

Connects Milestones 2–4 (`Layered.Stateful.{Marks,Query,Declare,Inductive,Flush}`) and the
concurrent host layer (`LeapRefinement.Host.Concurrent`) to `Leap.Statement.kernel_sound`:
1. Handle-meaning extraction (`defaultMeaning`, `meaningOfInput`, freeze-on-drop `meaningAt`) and
   exact equivalences between `Meaning` decoding and `Layered.Sim.Denotes*` (including 2a-6
   `eraseQuotMetaRow` for `Meaning.readRow`).
2. Process-wide host simulation invariant (`HostTokensOK`, `HostSim` with per-input `ctr : InputId → Nat`
   so concurrent out-of-return-order `checkpoint` draws on distinct inputs remain sound), drop
   persistence (`input_absent_after_drop`, `meaningAt_frozen_after_drop`), framing across
   `HostFrameBetween`, and `OwnsActiveCheckpoint ↔ inp.transaction = some cp.owner`.
3. Per-step `StepGraph` simulation for `newInput` and the 8 pure `Implementation.lift` arms
   (builders, all 11 `InspectOp`s, both `ViewCallOp`s, memory release); the effectful arms are
   simulated directly on `σ.replay` in §4.
4. Concurrent `ExecToConcurrent` bridge decomposed along the three `Host/` seams:
   - Pure arms (`bodyEq_pure_to_sourceEq`);
   - Seam A (`draw` / `Host.CheckpointLog` / `Host.Checkpoint`): `ConcurrentDrawTracking`,
     `checkpoint_bodyEq_extract_draw`, `concurrent_owner_fresh`, `same_input_owner_strict`;
   - Seam B (`pass` / `Host.BudgetPoll` / `Host.AttemptFinish`): `budget_beat_ok_no_abort`,
     `budget_finish_ok`, `declarationChecks_phys_frame`, `declarationChecks_sound`;
   - Seam C (`spawn` / `wait` / `catch` / `Host.WorkerProgram`): `workerClosure_body_outcome`,
     `dispatch_bodyEq_worker_entries`, `flush_bodyEq_worker_deliveries`;
   - Declare bridges (`installCore_deferred_sim`, `declareCore_inductive_to_addTypedReply`) and
     per-arm `bodyEq_*_sim` corollaries, plus `MarksMatchTranscript` and `checkpoint_token_unique`
     discharging `Readable.restored` for `execToConcurrent_trace_sim`.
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

/-! ### 2. Process-wide host simulation invariant (`HostTokensOK`, `HostSim`, drop persistence) -/

/-- Cross-input checkpoint token ownership invariant tying `HostState`'s logical owner IDs
(`nextTokenEvent`, `activeOwnerIds`, `tokenOwnerIds`, `tokens`) to the physical `Checkpoint.owner`
`U64` values drawn by `next_checkpoint` and stored in each live input's `RepGhost.marks`.
`ownerInj` is maintained without global monotonicity in `leaveABI` return order, because concurrent
`checkpoint` calls on distinct inputs may linearize in opposite order from their returns (discharged
by `Host.DrawReplay.ordered_return_owners_ne`). -/
structure HostTokensOK (st : HostState) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) : Prop where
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

/-- Process-wide simulation invariant across all live and retired `InputId`s in `HostState`.
`ctr : InputId → Nat` is per-input: `DisjointLivePublic` serializes all `&mut Input` calls on a
single `iid`, so `ctr iid` strictly increases on every `Ok` `checkpoint` of `iid`, while distinct
inputs may return concurrent checkpoints out of draw order. -/
structure HostSim (st : HostState) (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : InputId → Nat) : Prop where
  freshInputs : ∀ iid, st.nextInputId ≤ iid →
    st.inputs iid = none ∧ st.activeOwnerIds iid = [] ∧ k iid = Model.K.init ∧
    (g iid).marks = [] ∧ tids iid = [] ∧ ctr iid = 0
  liveInv : ∀ iid inp, st.inputs iid = some inp →
    if (k iid).failed then RepFailed inp (k iid) (g iid) (ctr iid)
    else Rep inp (k iid) (g iid) (ctr iid)
  allInv : ∀ iid, Model.Inv (k iid) ∧ StandardQuots (k iid).entries
  tokens : HostTokensOK st g tids ownerOf

/-- `RepMarks` only bounds the open checkpoint owners by `ctr`, so it survives raising `ctr`. -/
theorem repMarks_ctr_mono {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr ctr' : Nat}
    (hm : RepMarks s k g ctr) (hle : ctr ≤ ctr') : RepMarks s k g ctr' :=
  { hm with owners := ⟨hm.owners.1, fun m hm' => (hm.owners.2 m hm').trans hle⟩ }

theorem rep_ctr_mono {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr ctr' : Nat}
    (hrep : Rep s k g ctr) (hle : ctr ≤ ctr') : Rep s k g ctr' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrep
  exact ⟨h1, h2, h3, h4, repMarks_ctr_mono h5 hle, h6, h7⟩

theorem repFailed_ctr_mono {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr ctr' : Nat}
    (hfail : RepFailed s k g ctr) (hle : ctr ≤ ctr') : RepFailed s k g ctr' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hfail
  exact ⟨h1, h2, h3, h4, repMarks_ctr_mono h5 hle, h6, h7⟩

theorem hostSim_empty :
    HostSim HostState.empty (fun _ => Model.K.init) (fun _ => ⟨fun _ => none, []⟩)
      (fun _ => []) (fun _ => 0#u64) (fun _ => 0) := by
  refine ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ h => by simp [HostState.empty] at h,
    fun _ => ⟨Model.inv_init, standardQuots_init⟩,
    ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => by simp [HostState.empty] at h,
      fun _ _ h => by simp [HostState.empty] at h, fun _ _ h => by simp [HostState.empty] at h⟩⟩

/-- Caller-owned drops of inputs or tokens and thread-limit changes preserve `HostSim`. -/
theorem hostSim_frame_between {c : Call} {st pre : HostState} {obs : HostObs c}
    {k : InputId → Model.K} {g : InputId → RepGhost} {tids : InputId → List TokenId}
    {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hsim : HostSim st k g tids ownerOf ctr)
    (hframe : HostFrameBetween st obs pre) :
    HostSim pre k g tids ownerOf ctr := by
  obtain ⟨hin, hnext, htok, hnte, hact, hown, -⟩ := hframe
  obtain ⟨hfresh, hlive, hall, ⟨hinj, hlt, hmatch, hmarks⟩⟩ := hsim
  refine ⟨fun iid hle => ?_, fun iid inp h => ?_, hall, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hnext] at hle
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfresh iid hle
    refine ⟨?_, ?_, h3, h4, h5, h6⟩
    · rw [hin, h1]; split <;> rfl
    · rw [hact, h2]; split <;> rfl
  · rw [hin] at h
    split at h
    · cases h
    · exact hlive iid inp h
  · rw [hnte]; exact hinj
  · intro tid cp h
    rw [htok] at h
    split at h
    · cases h
    · rename_i hnd
      obtain ⟨oid, h1, h2, h3, h4⟩ := hlt tid cp h
      refine ⟨oid, by rw [hnte]; exact h1, h2, ?_, h4⟩
      rw [hown]; simp [hnd, h3]
  · intro tid oid h
    rw [hown] at h
    split at h
    · cases h
    · rename_i hnd
      obtain ⟨cp, h1, h2, h3⟩ := hmatch tid oid h
      refine ⟨cp, ?_, h2, by rw [hnte]; exact h3⟩
      rw [htok]; simp [hnd, h1]
  · intro iid inp h
    rw [hin] at h
    split at h
    · cases h
    · rename_i hnd
      obtain ⟨h1, h2, h3, h4⟩ := hmarks iid inp h
      have hA : pre.activeOwnerIds iid = st.activeOwnerIds iid := by rw [hact]; simp [hnd]
      refine ⟨by rw [hA]; exact h1, by rw [hA]; exact h2, by rw [hA, hnte]; exact h3, ?_⟩
      intro pos oid m hp hm
      rw [hA] at hp
      obtain ⟨a, b, c⟩ := h4 pos oid m hp hm
      refine ⟨a, b, fun cp hcp => c cp ?_⟩
      rw [htok] at hcp
      split at hcp
      · cases hcp
      · exact hcp

/-- Under `HostSim`, `HostState`'s logical value-ID ownership predicate `OwnsActiveCheckpoint`
agrees exactly with the Rust `owns_checkpoint` check `inp.transaction = some cp.owner`, and
when it holds, `tid` is the head of `tids iid` and `cp` is the head mark's `SavedMark.cp`. -/
theorem ownsActiveCheckpoint_iff_transaction {st : HostState}
    {k : InputId → Model.K} {g : InputId → RepGhost} {tids : InputId → List TokenId}
    {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {inp : parse.Input} {tid : TokenId} {cp : parse.transaction.Checkpoint}
    (hsim : HostSim st k g tids ownerOf ctr)
    (hinp : st.inputs iid = some inp) (htok : st.tokens tid = some cp) :
    (OwnsActiveCheckpoint st iid tid ↔ inp.transaction = some cp.owner) ∧
    (OwnsActiveCheckpoint st iid tid →
      ∃ m mrest trests, (g iid).marks = m :: mrest ∧ tids iid = tid :: trests ∧ cp = m.cp) := by
  sorry

/-- The end state after `k + 1` events is the post state of event `k`. -/
theorem endState_take_succ {pref : RustPrefix} {k : Nat} (hk : k < pref.length) :
    endState (pref.take (k + 1)) = (pref[k]'hk).post := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  change endState (pref.take k ++ [pref[k]]) = _
  unfold endState
  rw [List.getLast?_concat]

/-- Updating a present input leaves every absent input absent and keeps the input counter. -/
theorem frameUpdateInput_absent {pre post : HostState} {iid : InputId} {inp inp' : parse.Input}
    (hin : pre.inputs iid = some inp) (hf : FrameUpdateInput pre post iid inp') {x : InputId}
    (hx : pre.inputs x = none) : post.inputs x = none ∧ pre.nextInputId ≤ post.nextInputId := by
  have hne : x ≠ iid := by rintro rfl; rw [hx] at hin; cases hin
  exact ⟨by simp only [hf.1 x, hne, ↓reduceIte, hx], hf.2.1.ge⟩

/-- Every retained frame leaves an absent, already allocated input absent and never lowers the input
counter. -/
theorem retainedFrame_input_absent {ev : CallEvent} {w : ArmWitness ev.call}
    (h : RetainedFrame ev w) {x : InputId} (hx : ev.pre.inputs x = none)
    (hlt : x < ev.pre.nextInputId) :
    ev.post.inputs x = none ∧ ev.pre.nextInputId ≤ ev.post.nextInputId := by
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  change pre.inputs x = none at hx
  change x < pre.nextInputId at hlt
  change post.inputs x = none ∧ pre.nextInputId ≤ post.nextInputId
  cases c with
  | newInput =>
    obtain ⟨-, hin, hn, -⟩ := h
    have hne : x ≠ pre.nextInputId := Nat.ne_of_lt hlt
    exact ⟨by simp only [hin x, hne, ↓reduceIte, hx], by rw [hn]; exact Nat.le_succ _⟩
  | strName | whnfUnder | inferUnder | defEqUnder =>
    obtain ⟨⟨inp, inp'⟩, _⟩ := w; obtain ⟨hin, hf⟩ := h; exact frameUpdateInput_absent hin hf hx
  | numName | level | node | flush | viewOp | releaseMem | takeRelease =>
    obtain ⟨inp, inp'⟩ := w; obtain ⟨hin, hf⟩ := h; exact frameUpdateInput_absent hin hf hx
  | inspect => obtain ⟨hin, hf⟩ := h; exact frameUpdateInput_absent hin hf hx
  | declare =>
    obtain ⟨inp, inp'⟩ := w; obtain ⟨hin, -, -, hf⟩ := h; exact frameUpdateInput_absent hin hf hx
  | commitCp iid _ | rollbackCp iid _ =>
    obtain ⟨inp, inp', cp⟩ := w
    obtain ⟨hin, -, -, hpost, hn, -⟩ := h
    have hne : x ≠ iid := by rintro rfl; rw [hx] at hin; cases hin
    exact ⟨by simp only [hpost x, hne, ↓reduceIte, hx], hn.ge⟩
  | checkpoint iid =>
    obtain ⟨inp, inp', rawRet⟩ := w
    obtain ⟨hin, hm⟩ := h
    have hne : x ≠ iid := by rintro rfl; rw [hx] at hin; cases hin
    cases rawRet <;> cases ret
    · obtain ⟨-, hpost, hn, -⟩ := hm
      exact ⟨by simp only [hpost x, hne, ↓reduceIte, hx], hn.ge⟩
    · exact hm.elim
    · exact hm.elim
    · obtain ⟨-, hf⟩ := hm; exact frameUpdateInput_absent hin hf hx

/-- Drop persistence along any `ExecToConcurrent` prefix: once `iid < st.nextInputId` is absent
from `st.inputs` (because it was dropped via `HostFrameBetween`), `nextInputId` never decreases
and no subsequent call can re-allocate or restore `inputs iid`. -/
theorem input_absent_after_drop {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hconc : ExecToConcurrent b pref σ) {i j : Nat} {iid : InputId}
    (hij : i ≤ j) (hj : j ≤ pref.length)
    (hlt : iid < (endState (pref.take i)).nextInputId)
    (hnone : (endState (pref.take i)).inputs iid = none) :
    (endState (pref.take j)).inputs iid = none := by
  suffices h : (endState (pref.take j)).inputs iid = none ∧
      iid < (endState (pref.take j)).nextInputId from h.1
  induction j, hij using Nat.le_induction with
  | base => exact ⟨hnone, hlt⟩
  | succ c hc ih =>
    have hk : c < pref.length := by omega
    obtain ⟨hn, hl⟩ := ih (by omega)
    obtain ⟨w, -, hframe, hret, -⟩ := hconc.to_bodyEq hk
    obtain ⟨hfin, hfnext, -⟩ := hframe
    have hpre : (pref[c]'hk).pre.inputs iid = none := by
      rw [hfin iid, hn]; split <;> rfl
    have hplt : iid < (pref[c]'hk).pre.nextInputId := by rw [hfnext]; exact hl
    obtain ⟨h1, h2⟩ := retainedFrame_input_absent hret hpre hplt
    rw [endState_take_succ hk]
    exact ⟨h1, Nat.lt_of_lt_of_le hplt h2⟩

/-- Freeze-on-drop persistence: once an allocated `iid` is dropped at index `i`, `meaningAt`
remains identically frozen at `meaningAt _ i iid` for all `j ≥ i`. -/
theorem meaningAt_frozen_after_drop {b : BuildIdentity} {pref : RustPrefix} {σ : ConcurrentRuntime}
    (hconc : ExecToConcurrent b pref σ) {i j : Nat} {iid : InputId}
    (hij : i ≤ j) (hj : j ≤ pref.length)
    (hlt : iid < (endState (pref.take i)).nextInputId)
    (hnone : (endState (pref.take i)).inputs iid = none) :
    meaningAt (fun t => endState (pref.take t)) j iid =
      meaningAt (fun t => endState (pref.take t)) i iid := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ c hc ih =>
    have habs := input_absent_after_drop hconc (Nat.le_succ_of_le hc) hj hlt hnone
    rw [← ih (by omega)]
    simp only [meaningAt, habs]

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

/-- Per-step post-state relation between `(k, g, tids, ownerOf, ctr)` and
`(k', g', tids', ownerOf', ctr')` for one simulated `CallEvent`. -/
def StepSimStep (st : HostState) (ev : CallEvent)
    (msPre msPost : InputId → Meaning)
    (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : InputId → Nat)
    (k' : InputId → Model.K) (g' : InputId → RepGhost)
    (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat) : Prop :=
  HostSim ev.post k' g' tids' ownerOf' ctr' ∧
  (∀ iid, ctr iid ≤ ctr' iid) ∧
  (∀ oid, oid < st.nextTokenEvent → ownerOf' oid = ownerOf oid) ∧
  (∀ (i : Nat) (iid : InputId),
    ModelEventSim (fun t => if t ≤ i then msPre else msPost) iid i ⟨ev.call, ev.ret⟩
      (k iid) (k' iid) (tids iid) (tids' iid)) ∧
  StepReadable msPre msPost ⟨ev.call, ev.ret⟩ ∧
  (match ev.call, ev.ret with
    | .checkpoint iid, .Ok tid =>
        ∃ m, (g' iid).marks = m :: (g iid).marks ∧
          m.tokenId = tid ∧ meaningOfInput m.inpC = msPre iid
    | .rollbackCp iid tid, .Ok () =>
        ∃ m rest, (g iid).marks = m :: rest ∧ (g' iid).marks = rest ∧
          m.tokenId = tid ∧ msPost iid = meaningOfInput m.inpC
    | .commitCp iid _, .Ok () =>
        ∃ m rest, (g iid).marks = m :: rest ∧ (g' iid).marks = rest
    | _, _ =>
        ∀ iid, (g' iid).marks = (g iid).marks) ∧
  (∀ iid, (⟨ev.call, ev.ret⟩ : Event).input ≠ iid → (g' iid).marks = (g iid).marks)

/-- Uniform post-step witness of one simulated `CallEvent` from `HostSim st k g tids ownerOf ctr`. -/
def StepSimPost (st : HostState) (ev : CallEvent)
    (msPre msPost : InputId → Meaning)
    (k : InputId → Model.K) (g : InputId → RepGhost)
    (tids : InputId → List TokenId) (ownerOf : Nat → U64) (ctr : InputId → Nat) : Prop :=
  ∃ (k' : InputId → Model.K) (g' : InputId → RepGhost)
    (tids' : InputId → List TokenId) (ownerOf' : Nat → U64) (ctr' : InputId → Nat),
    StepSimStep st ev msPre msPost k g tids ownerOf ctr k' g' tids' ownerOf' ctr'

/-- Helper computing the freeze-on-drop post-step meaning map from `msPre` and `post`. -/
noncomputable def stepMeaningPost (msPre : InputId → Meaning) (post : HostState) :
    InputId → Meaning :=
  fun iid =>
    match post.inputs iid with
    | some inp => meaningOfInput inp
    | none => msPre iid

/-- Consistency of `msPre` with `st`: every live input in `st` has `msPre iid = meaningOfInput inp`,
every unallocated input (`st.nextInputId ≤ iid`) is still `defaultMeaning` (needed for
`StepReadable.kept` on `newInput`), and every input carries `defaultMeaning`'s base handles
(`0 ↦ .anonymous`, `0 ↦ .zero`). -/
def MeaningMatchesState (st : HostState) (ms : InputId → Meaning) : Prop :=
  (∀ iid inp, st.inputs iid = some inp → ms iid = meaningOfInput inp) ∧
  (∀ iid, st.nextInputId ≤ iid → ms iid = defaultMeaning) ∧
  (∀ iid, (ms iid).name 0#u32 = some .anonymous ∧ (ms iid).level 0#u32 = some .zero)

theorem stepGraph_sim_newInput {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {threads : NonZeroUsize}
    (hcall : ev.call = .newInput threads)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

theorem stepGraph_sim_builders {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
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
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {op : InspectOp}
    (hcall : ev.call = .inspect iid op)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

/-- Both `ViewCallOp` arms (`declarationName`, `displayName`) under `ViewsIdle` (`rep_view_op_idle`). -/
theorem stepGraph_sim_viewOp {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    {iid : InputId} {op : ViewCallOp}
    (hcall : ev.call = .viewOp iid op)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

theorem stepGraph_sim_memory {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hcall : match ev.call with | .releaseMem _ | .takeRelease _ => True | _ => False)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

/-- Single-step `StepGraph` simulation assembling the 8 pure `Implementation.lift` arms
(`strName`, `numName`, `level`, `node`, `inspect`, `viewOp`, `releaseMem`, `takeRelease`). The
effectful arms (`newInput`, `declare`, `flush`, `checkpoint`, `commitCp`, `rollbackCp`, queries)
are simulated directly on `σ.replay` in §4. -/
theorem stepGraph_sim {st : HostState} {ev : CallEvent}
    {msPre : InputId → Meaning} {k : InputId → Model.K} {g : InputId → RepGhost}
    {tids : InputId → List TokenId} {ownerOf : Nat → U64} {ctr : InputId → Nat}
    (hpure : match ev.call with
      | .strName .. | .numName .. | .level .. | .node ..
      | .inspect .. | .viewOp .. | .releaseMem _ | .takeRelease _ => True
      | _ => False)
    (hsim : HostSim st k g tids ownerOf ctr) (hms : MeaningMatchesState st msPre)
    (hstep : StepGraph st ev) :
    StepSimPost st ev msPre (stepMeaningPost msPre ev.post) k g tids ownerOf ctr := by
  sorry

/-! ### 4. Concurrent `ExecToConcurrent` → `BodyEq` seams & trace simulation -/

/-- A lifted core returns exactly the source result. -/
theorem liftCore_ok {α : Type} {f : Result α} {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    {x : α} (h : Leap.Host.liftCore f q = .ok (x, rest)) : f = .ok x := by
  obtain ⟨v, hv, heq⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective heq
  exact hv

/-- Pure arms: for the 8 `Call` arms whose `armEquation` is `Implementation.lift` (`strName`,
`numName`, `level`, `node`, `inspect`, `viewOp`, `releaseMem`, `takeRelease`), `BodyEq` reduces
directly to `SourceEq` (and hence `StepGraph` via `stepGraph_iff_retained`). -/
theorem bodyEq_pure_to_sourceEq {ev : CallEvent} {w : ArmWitness ev.call}
    {q : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hpure : match ev.call with
      | .strName .. | .numName .. | .level .. | .node ..
      | .inspect .. | .viewOp .. | .releaseMem _ | .takeRelease _ => True
      | _ => False)
    (hbody : BodyEq ev w q) :
    SourceEq ev w := by
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  cases c with
  | strName =>
    obtain ⟨⟨inp, inp'⟩, _⟩ := w; exact liftCore_ok hbody
  | numName | level | node | viewOp | releaseMem | takeRelease =>
    obtain ⟨inp, inp'⟩ := w; exact liftCore_ok hbody
  | inspect => exact liftCore_ok hbody
  | _ => exact hpure.elim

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

/-! #### Seam B: Polled `Budget` / `DeclarationChecks` soundness (`Host.BudgetPoll`, `Host.AttemptFinish`) -/

/-- Seam B0 (`limits.Budget.beat`): a `reached = none` post-state implies `b.reached = none` and
the beat returned `.Ok ()` (hence `b.reached.isSome → b'.reached.isSome`, though a later beat may
replace one reached limit with the other). -/
theorem budget_beat_ok_no_abort {b b' : limits.Budget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : limits.Budget.beat b = .ok (r, b')) :
    b'.reached = none → b.reached = none ∧ r = .Ok () := by
  sorry

/-- Seam B1 (`limits.Budget.finish`): accepting verdict `.Ok ()` forces `b.reached = none` and
`r = .Ok ()` (since a reached limit overrides any `r` in `limits.rs:134`). -/
theorem budget_finish_ok {b : limits.Budget}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hfin : limits.Budget.finish b r = .ok (.Ok ())) :
    b.reached = none ∧ r = .Ok () := by
  sorry

/-- Seam B2 (`Host.Occurrence.DeclarationChecks` physical frame): any completed checking loop
under arbitrary `PassSite`-supplied `CancelToken`s preserves `TermsPhysOK`, `TermNamesIn`,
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
    (hrun : Leap.Host.Occurrence.DeclarationChecks ev job.context job.decl job.value job.theorem
      job.limits (t, st) q (t', st', r) rest) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧ TermsPrefix t t' ∧
    StorePhysOK st' t'.scope ev.names ∧ StorePoolEntryOK s₀ g.rows st' ∧
    (∀ err, r = .Err err → ErrorPhysOK err ev.names) := by
  sorry

/-- Seam B3 (`Host.Occurrence.DeclarationChecks` soundness): an `.Ok ()` completion of
`DeclarationChecks` under arbitrary `PassSite`-supplied `CancelToken`s discharges `Model.Checks`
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
    (hrun : Leap.Host.Occurrence.DeclarationChecks ev job.context job.decl job.value job.theorem
      job.limits (t, st) q (t', st', .Ok ()) rest) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  sorry

/-- Whether a `Model.Term` contains any `.strLit` subterm (used for string-literal admission in
`queryLoopProgram_sim`). -/
def TermHasStrLit : Model.Term → Bool
  | .strLit _ => true
  | .app f a | .lam f a | .pi f a => TermHasStrLit f || TermHasStrLit a
  | .letE ty v b => TermHasStrLit ty || TermHasStrLit v || TermHasStrLit b
  | .proj _ _ a => TermHasStrLit a
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ => false

/-- Seam B4 (`Host.Generated.queryLoopProgram` soundness & frame): body-level simulation of the
live query loop under arbitrary `PassSite`-supplied `CancelToken`s and `CursorContractsOK q`, on a
fresh `Store.with_verdicts` store (so `level_eqs`/`vals`/`pruned_cache` are empty and `native` is
authorized) and closed, string-literal-admitted query operand(s). Preserves `Rep`, `ArenasExtend`,
and `s'.env = s.env`, and on `.Ok ans` discharges `Model.Answers k.entries` directly. -/
theorem queryLoopProgram_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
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
    (hrun : (Leap.Host.Generated.queryLoopProgram s params query n st).implementation.core q =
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

/-! #### Seam C: Worker-pool delivery & `flushCore` settlement (`Host.WorkerProgram`) -/

/-- Cursor contract for all three `.catchWorker_*` sites (`_worker_entry_{0,1}` and `_recheck_0`):
every `.Ok` catch reply in `q` comes from an actual execution of `sharedWorkerCallback`,
`cursorWorkerCallback`, or `recheckCallback` on an inner cursor satisfying `CursorContractsOK`.
(`Host/Instructions.lean:75-77` gives `arg : State × Progress × Unit`; `Funs.lean` takes `Unit`
first and `(state, progress)` second.) Discharged on replayed logs once `parse::catch_worker` is
extracted over the generic `std::panic::catch_unwind` row. -/
def WorkerCatchRepliesOK (q : Leap.Host.Cursor Leap.Host.Generated.signature) : Prop :=
  ∀ r ∈ q,
    match r with
    | ⟨.catchWorker_parse_worker_entry_0, arg, (.Ok out, p'), _⟩ =>
        ∃ qInner, Leap.Host.Transfer.CursorContractsOK qInner ∧
          (Leap.Host.Generated.sharedWorkerCallback arg.2.2 (arg.1, arg.2.1)).implementation.core qInner =
            .ok ((out, p'), [])
    | ⟨.catchWorker_parse_worker_entry_1, arg, (.Ok out, p'), _⟩ =>
        ∃ qInner, Leap.Host.Transfer.CursorContractsOK qInner ∧
          (Leap.Host.Generated.cursorWorkerCallback arg.2.2 (arg.1, arg.2.1)).implementation.core qInner =
            .ok ((out, p'), [])
    | ⟨.catchWorker_parse_Input_recheck_0, arg, (.Ok out, p'), _⟩ =>
        ∃ qInner, Leap.Host.Transfer.CursorContractsOK qInner ∧
          (Leap.Host.Generated.recheckCallback arg.2.2 (arg.1, arg.2.1)).implementation.core qInner =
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

/-- Seam C0a (`Host/WorkerProgram.lean` + Seam B): any completed `workerEntryCode` closure
(`runClosureProgram_0` or `runClosureProgram_1`) dispatched for `batch` under `CursorContractsOK`
and `WorkerCatchRepliesOK` delivers a `WorkerOutcomeOK s₀ g.rows batch` outcome. -/
theorem workerClosure_body_outcome {s₀ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {batch : parse.Batch} {capture : Leap.Host.WorkerClosure}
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
    (hcap : match capture with
      | .cursor c =>
          TermsPhysOK c.1 ∧ TermNamesIn c.1 batch.env.names ∧ TermsCellsEq c.1 s₀.t ∧
          c.2.1 = batch.env ∧
          StorePhysOK c.2.2.1 c.1.scope batch.env.names ∧ StorePoolEntryOK s₀ g.rows c.2.2.1 ∧
          c.2.2.2.1 = batch.jobs ∧ c.2.2.2.2.1 = batch.order
      | .shared c =>
          TermsPhysOK c.1 ∧ TermNamesIn c.1 batch.env.names ∧ TermsCellsEq c.1 s₀.t ∧
          c.2.1 = batch.env ∧
          StorePhysOK c.2.2.1 c.1.scope batch.env.names ∧ StorePoolEntryOK s₀ g.rows c.2.2.1 ∧
          c.2.2.2.1 = batch.jobs ∧ c.2.2.2.2.1 = batch.order)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcatch : WorkerCatchRepliesOK q)
    (hrun : (match capture with
      | .cursor c => (Leap.Host.Generated.runClosureProgram_0 c ()).implementation.core q
      | .shared c => (Leap.Host.Generated.runClosureProgram_1 c ()).implementation.core q) =
        .ok ((outcome, clean), rest)) :
    WorkerOutcomeOK s₀ g.rows batch outcome := by
  sorry

/-- Seam C0b: combines `workerClosure_body_outcome` (C0a), `Seam B`, `Flush.dispatch_batch_phys_frame`,
`Flush.settle_batch_sound`, and `Flush.clique_complete_sound` to discharge `k.FlushOK` and exact
arena preservation on `.Ok ()` for `flushCore` on any slice `q₂` of `cursorFor owner inner` with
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
      (Leap.Host.Generated.flushCore inp).core q₂ = .ok ((r, inp'), rest)) :
    r = .Ok () → k.FlushOK ∧ ArenasExtend inp inp' ∧ ArenasExtend inp' inp ∧ inp'.jobs.val = [] := by
  sorry

/-- Seam C1: combines `dispatch_bodyEq_worker_entries` with `Flush.settle_batch_phys_frame` and
`Flush.settle_batch_sound` to lift `flushCore` on any slice `q₂` of `cursorFor owner inner` (with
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
      (Leap.Host.Generated.flushCore inp).core q₂ = .ok ((r, inp'), rest)) :
    ∃ k' g',
      Model.Step k .flush (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend inp inp' ∧
      (r = .Ok () → k' = k.flushed ∧ ArenasExtend inp' inp ∧
        inp'.jobs.val = [] ∧ Rep inp' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed inp' k' g' ctr) := by
  sorry

/-- On a poisoned input (`RepFailed`), `flushCore` short-circuits at `transaction_ready` without
reading any cursor entries or mutating `inp`. -/
theorem flushCore_failed_sim {inp inp' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hfail : RepFailed inp k g ctr)
    (hcore : (Leap.Host.Generated.flushCore inp).core q = .ok ((r, inp'), rest)) :
    (∃ err, r = .Err err) ∧ inp' = inp ∧ rest = q := by
  sorry

/-! #### Declare cursor bridges and effectful `BodyEq` core-lifting corollaries -/

/-- Body-level deferred `install` simulation (`Host.Generated.installProgram`): replaces the opaque
`limits.Limits.declaring` call with the cursor-supplied `Limits` value (which `RepJobs` leaves
unconstrained), establishing the same post-state as `Declare.install_deferred_sim`. -/
theorem installCore_deferred_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm fp : Bool}
    {d : Model.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInstallInput s rawRow val isThm d)
    (hfp : fp = true → isThm = true)
    (hnotImm : ¬ Model.Immediate d)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcall : (Leap.Host.Generated.installProgram s rawRow val isThm fp).implementation.core q =
      .ok ((r, s'), rest)) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ sp rs g',
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries d rs ∧
        Rep s' { k with entries := k.entries ++ [⟨d, rs, false, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  sorry

/-- Layered-side bridge from `Host.Generated.declareCore` on `.Inductive block` to the 11-function
`save_decls` reply chain (`Inductive.declareReply`): under `Rep` (which carries `InputUnpacked`,
`ViewsIdle` with `views.owners.base = none`, and `freshBase` with `scope.hints.packed = none`, so
all mapped-page `Pages.get` / `OnceLock` / `Mutex` paths are dead), witnesses `reply` at the single
environment where `save_decls` runs (and `deviceReply` elsewhere), avoiding any `ArcGetMutIsModel`
premise. -/
theorem declareCore_inductive_to_declareReply {inp inp' : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep inp k g ctr)
    (hcore : (Leap.Host.Generated.declareCore inp (.Inductive block)).core q = .ok ((r, inp'), rest))
    (hq : Leap.Host.Transfer.CursorContractsOK q) :
    ∃ reply : env.Environment → DeclMapReply,
      (∀ ev, ArcReplyOK ev.decls (reply ev)) ∧
      declareReply reply inp (.Inductive block) = .ok (r, inp') := by
  sorry

/-- Body-level `newInput` simulation (`Host.Generated.inputNewCore`): under `CursorContractsOK q`
(no `ArcGetMutIsModel`), a newly created `parse.Input` satisfies `Rep s Model.K.init` and
`meaningOfInput s = defaultMeaning`. -/
theorem inputNewCore_rep_sim {threads : NonZeroUsize} {s : parse.Input}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcore : (Leap.Host.Generated.inputNewCore threads).core q = .ok (s, rest)) :
    Rep s Model.K.init ⟨fun _ => none, []⟩ 0 ∧ meaningOfInput s = defaultMeaning := by
  sorry

/-- On a poisoned input (`RepFailed`), `declareCore` short-circuits at `transaction_ready` without
mutating `inp`. -/
theorem declareCore_failed_sim {inp inp' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : declaration.Declaration} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hfail : RepFailed inp k g ctr)
    (hcore : (Leap.Host.Generated.declareCore inp d).core q = .ok ((r, inp'), rest)) :
    (∃ err, r = .Err err) ∧ inp' = inp := by
  sorry

/-- Body-level non-inductive `declareCore` simulation under `Rep` and `CursorContractsOK q`
(bridging `identical_redeclaration`, `install_immediate`, `installCore_deferred_sim`,
`mutual_definition_block`, and `quotient_declare` without `ArcGetMutIsModel`). -/
theorem declareCore_nonInductive_sim {inp inp' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep inp k g ctr) (hinv : Model.Inv k) (hsq : StandardQuots k.entries)
    (hnotInd : ∀ blk, raw ≠ .Inductive blk)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcore : (Leap.Host.Generated.declareCore inp raw).core q = .ok ((r, inp'), rest)) :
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

/-- Body-level `checkpointCore` decomposition: splits `checkpointCore inp` into `transaction_ready`,
`flushCore` on a prefix of `q`, a single `.draw_parse_transaction_Input_checkpoint` reply `drawAns`,
and `afterFlushBody` (`checkpoint_after_flush`). -/
theorem checkpointCore_decompose {inp inp' : parse.Input}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hcore : (Leap.Host.Generated.checkpointCore inp).core q = .ok ((r, inp'), rest)) :
    (inp.transaction_failed = true ∧ (∃ err, r = .Err err) ∧ inp' = inp ∧ rest = q) ∨
    (inp.transaction_failed = false ∧
      ∃ rFlush inp₁ q₁,
        (Leap.Host.Generated.flushCore inp).core q = .ok ((rFlush, inp₁), q₁) ∧
        match rFlush with
        | .Err err => r = .Err err ∧ inp' = inp₁ ∧ rest = q₁
        | .Ok () =>
            ∃ a drawAns ticket q₂,
              q₁ = ⟨.draw_parse_transaction_Input_checkpoint, a, drawAns, ticket⟩ :: q₂ ∧
              (Leap.Host.Generated.afterFlushBody inp₁ drawAns).implementation.core q₂ =
                .ok ((r, inp'), rest)) := by
  sorry

/-- Body-level `afterFlushBody` simulation on a flushed unpoisoned input (`s.jobs.val = []`) under
`CursorContractsOK q`: when `drawAns = some owner` with `ctr < owner.val`, opens the checkpoint
mark and advances `ctr` to `owner.val`; when `drawAns = none` (exhausted), refuses without
poisoning. -/
theorem afterFlushBody_rep_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {drawAns : Option U64} {tid : TokenId}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep s k g ctr) (hquiesc : s.jobs.val = [])
    (hown : ∀ owner, drawAns = some owner → ctr < owner.val)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcore : (Leap.Host.Generated.afterFlushBody s drawAns).implementation.core q =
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

/-- Body-level `commitCore` simulation after `owns_checkpoint` and `flushCore`: on a poisoned or
unowned input, refuses without mutating `s`; on an owned innermost mark `m`, flushes via `flushCore`
and closes the journal frame under `CursorContractsOK`, restoring `Rep` at `krest`. -/
theorem commitCore_decompose {inp inp' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hcore : (Leap.Host.Generated.commitCore inp cp).core q = .ok ((r, inp'), rest)) :
    ((inp.transaction_failed = true ∨ inp.transaction ≠ some cp.owner) ∧
      (∃ err, r = .Err err) ∧ inp' = inp ∧ rest = q) ∨
    (inp.transaction_failed = false ∧ inp.transaction = some cp.owner ∧
      ∃ rFlush inp₁ q₁,
        (Leap.Host.Generated.flushCore inp).core q = .ok ((rFlush, inp₁), q₁) ∧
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

/-- Body-level `rollbackCore` simulation on an owned innermost checkpoint `m` (from either `Rep`
or `RepFailed`) under `CursorContractsOK q` (without `ArcGetMutIsModel`). -/
theorem rollbackCore_owned_sim {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {restMarks : List SavedMark} {rows : U32 → Option env.Decl} {ctr cut : Nat} {krest : List Nat}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: restMarks⟩ ctr)
    (hc : RepCachesFailed s) (hj : RepJobsFailed s)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcore : (Leap.Host.Generated.rollbackCore s m.cp).core q = .ok ((.Ok (), s'), rest)) :
    Rep s' ⟨k.entries.take cut, krest, false⟩ ⟨m.rowsC, restMarks⟩ ctr ∧
    ArenasExtend m.inpC s' ∧ ArenasExtend s' m.inpC := by
  sorry

/-- Body-level `rollbackCore` on a non-owned checkpoint returns `.Err` without mutating `s`. -/
theorem rollbackCore_wrong_owner_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint} {err : error_ast.Error error.Diagnostic}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hm : RepMarks s k g ctr)
    (hnot : ∀ m restMarks, g.marks = m :: restMarks → m.cp.owner ≠ cp.owner)
    (hcore : (Leap.Host.Generated.rollbackCore s cp).core q = .ok ((.Err err, s'), rest)) :
    s' = s := by
  sorry

/-- Body-level query core decomposition: splits `whnfCore`, `inferCore`, or `defEqCore` into
`transaction_ready`, `flushCore` on a prefix of `q`, and `queryLoopProgram` (discharged by
Seam B4 `queryLoopProgram_sim`). -/
theorem queryCore_decompose {inp inp' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {query : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {q rest : Leap.Host.Cursor Leap.Host.Generated.signature}
    (hrep : Rep inp k g ctr) (hinv : Model.Inv k)
    (hq : Leap.Host.Transfer.CursorContractsOK q)
    (hcore : (Leap.Host.Generated.queryProgram inp params query n).implementation.core q =
      .ok ((r, inp'), rest)) :
    ∃ rFlush inp₁ q₁,
      (Leap.Host.Generated.flushCore inp).core q = .ok ((rFlush, inp₁), q₁) ∧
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

/-- Concurrent core-lifting lemma for `newInput` (`inputNewCore` on `σ.replay`). -/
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

/-- Concurrent core-lifting lemma for `declare` (`declareCore` on `σ.replay`, combining
`installCore_deferred_sim`, `declareCore_inductive_to_declareReply`, `Inductive.declare_body_sim`,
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

/-- Concurrent core-lifting lemma for `flush` (`flushCore` on `σ.replay` via Seam C). -/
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

/-- Concurrent core-lifting lemma for `checkpoint` (`checkpointCore` on `σ.replay` via Seams A & C),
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

/-- Concurrent core-lifting lemma for `commitCp` (`commitCore` on `σ.replay` via Seam C). -/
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

/-- Concurrent core-lifting lemma for `rollbackCp` (`rollbackCore` on `σ.replay`). -/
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

/-- Concurrent core-lifting lemma for the three query arms (`whnfCore`, `inferCore`, `defEqCore`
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
dispatches pure arms via `ExecToConcurrent.to_bodyEq` + `bodyEq_pure_to_sourceEq` + `stepGraph_sim`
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
  split at hsim ⊢
  · exact hsim
  · cases hc : ev.call <;> cases hr : ev.ret <;> simp only [hc, hr] at hsim ⊢
    all_goals first | exact hsim | (rw [← h₀]; exact hsim) | (rw [← h₁]; exact hsim)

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
  obtain ⟨hsim', -, -, -, -, -, -⟩ := hstep
  refine ⟨fun iid inp hinp => by simp [stepMeaningPost, hinp], fun iid hge => ?_, fun iid => ?_⟩
  · have hnone := (hsim'.freshInputs iid hge).1
    simp only [stepMeaningPost, hnone]
    exact hms.2.1 iid (Nat.le_trans hnext hge)
  · simp only [stepMeaningPost]
    cases hinp : ev.post.inputs iid with
    | none => exact hms.2.2 iid
    | some inp =>
      have hlive := hsim'.liveInv iid inp hinp
      split at hlive
      · exact meaningOfInput_base hlive.phys
      · exact meaningOfInput_base hlive.phys.toFailed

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
  obtain ⟨-, -, -, -, -, hmk, hother⟩ := hstep
  intro iid m hm
  by_cases htarget : (⟨ev.call, ev.ret⟩ : Event).input = iid
  · cases hc : ev.call with
    | checkpoint iid₀ =>
      cases hr : ev.ret with
      | Ok tid =>
        simp only [hc, hr] at hmk htarget htr
        have heq : iid₀ = iid := htarget
        subst heq
        obtain ⟨m₀, hcons, htid, hmean⟩ := hmk
        rw [hcons] at hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨i, Nat.lt_succ_self i, by rw [htr, htid], hmean⟩
        · obtain ⟨j, hj, h1, h2⟩ := hmarks iid₀ m hm'
          exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      | Err _ =>
        simp only [hc, hr] at hmk
        rw [hmk iid] at hm
        obtain ⟨j, hj, h1, h2⟩ := hmarks iid m hm
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    | rollbackCp iid₀ tid =>
      cases hr : ev.ret with
      | Ok _ =>
        simp only [hc, hr] at hmk htarget
        have heq : iid₀ = iid := htarget
        subst heq
        obtain ⟨m₀, rest, hcons, hrest, -, -⟩ := hmk
        rw [hrest] at hm
        obtain ⟨j, hj, h1, h2⟩ := hmarks iid₀ m (by rw [hcons]; exact List.mem_cons_of_mem _ hm)
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      | Err _ =>
        simp only [hc, hr] at hmk
        rw [hmk iid] at hm
        obtain ⟨j, hj, h1, h2⟩ := hmarks iid m hm
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    | commitCp iid₀ tid =>
      cases hr : ev.ret with
      | Ok _ =>
        simp only [hc, hr] at hmk htarget
        have heq : iid₀ = iid := htarget
        subst heq
        obtain ⟨m₀, rest, hcons, hrest⟩ := hmk
        rw [hrest] at hm
        obtain ⟨j, hj, h1, h2⟩ := hmarks iid₀ m (by rw [hcons]; exact List.mem_cons_of_mem _ hm)
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      | Err _ =>
        simp only [hc, hr] at hmk
        rw [hmk iid] at hm
        obtain ⟨j, hj, h1, h2⟩ := hmarks iid m hm
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    | _ =>
      simp only [hc] at hmk
      rw [hmk iid] at hm
      obtain ⟨j, hj, h1, h2⟩ := hmarks iid m hm
      exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
  · rw [hother iid htarget] at hm
    obtain ⟨j, hj, h1, h2⟩ := hmarks iid m hm
    exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩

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
