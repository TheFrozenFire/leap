import Layered.Stateful.Inductive
import Layered.Stateful.Flush
import LeapRefinement.Statement.AnswerSim
import LeapRefinement.Statement.NonVacuous
import LeapRefinement.Host.Concurrent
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
The concurrent bridge over the derived kernel cores (§4) is `Layered.Host.Refinement`; the end assembly
(`kernel_sound_assembled`) is `Layered.Stateful.KernelSound`.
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
`ctr : InputId → Nat` is per-input: the caller's `Borrowing` serializes all `&mut Input` calls on a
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
  (∀ iid', (∀ tid, (⟨ev.call, ev.ret⟩ : Event) ≠ ⟨.checkpoint iid', .Ok tid⟩) → ctr' iid' = ctr iid') ∧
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
  match hc : ev.call with
  | .strName .. | .numName .. | .level .. | .node .. =>
    exact stepGraph_sim_builders (by rw [hc]; trivial) hsim hms hstep
  | .inspect iid op =>
    exact stepGraph_sim_inspect hc hsim hms hstep
  | .viewOp iid op =>
    exact stepGraph_sim_viewOp hc hsim hms hstep
  | .releaseMem _ | .takeRelease _ =>
    exact stepGraph_sim_memory (by rw [hc]; trivial) hsim hms hstep
  | .newInput _ | .declare _ _ | .flush _ | .checkpoint _ | .commitCp _ _ | .rollbackCp _ _
  | .whnfUnder .. | .inferUnder .. | .defEqUnder .. =>
    rw [hc] at hpure
    exact hpure.elim

end Layered.Stateful
