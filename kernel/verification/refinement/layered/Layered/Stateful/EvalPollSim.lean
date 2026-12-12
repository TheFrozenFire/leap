import Layered.Nbe.Physical.Knot
import Layered.Stateful.Phys
import LeapRefinement.Host.Twin.Bodies.L006_0
import LeapRefinement.Host.Twin.Bodies.L007_0
import LeapRefinement.Host.Twin.Bodies.L022_0
import LeapRefinement.Host.Twin.Bodies.L023_0
import LeapRefinement.Host.Twin.Bodies.L024_0
import LeapRefinement.Host.Twin.Bodies.L025_0

/-!
# Shared Evaluator False-Poll Simulation, Cancellation, and Name Preservation Interface (`EvalPollSim`)

Sorry-free specification module (placed strictly below `Layered.Stateful.Inductive`) defining the
shared `Body.mutual_spec` run-induction interface over the 147-member evaluator mutual group
(`Leap.Host.Twin.Body.Kernel.nbe.*`, `L014_0`) and the `check.Checker` wrappers above it:

1. **False-poll simulation (`AllFalsePolls used`):** relates a whole-cursor returning run
   `body.eval body.entry used = .ok (out, [])` on a legal pure-host cursor whose cancellation polls
   all answered `false` to the extracted source function (with `AtomicBoolAlign1U8.load` sealed
   to `ok false`), equal modulo `budget.cancel` (`EngineEqModToken` / `CheckerEqModToken`).
   No entry restriction on `probe`, `aborted`, `wanted`, or `native` — applies uniformly to M3,
   workers, and queries.
2. **Cancellation half (`HasTruePoll used`, under `en.aborted = false`):**
   - For internal evaluator members (`eval`, `whnf`, `quote`, ...): returns `.Err ()` with
     `en'.aborted = false` and `en'.budget.reached = some .Cancelled` (not fixing `en'.failure`
     universally, because `check_telescope` at `nbe.rs:6713-6725` can restore a saved
     non-Unsupported failure on retry).
   - For `verdict`-ending entry wrappers (`eval_term`, `weak_head`, `read_back`, `infer_term`,
     `types_agree`) and `check.Checker.*` wrappers: returns `.Err err` with `en'.aborted = false`
     and `en'.budget.reached = some .Cancelled` (not fixing `err` when `wanted.is_some()`, because
     `diagnostic::verdict` at `nbe/diagnostic.rs:349-367` substitutes `Unsupported("stopped for a
     native verdict")` when `wanted.is_some()`); when `en.native ≠ .OnDemand ∧ en.wanted = none`,
     `en'.wanted = none`.
3. **Sites reached:** evaluator and `Checker` methods reach `cancelPoll` and transfer sites
   (`pagesGet`, `arcGetMut`, discharged under `EvalTransferWF`); `Checker.{with_safety, new,
   continuing}` additionally read `cancelNever` to establish `CheckerEqModToken`.
4. **Frames on both verdicts:** `EvalTransferWF en'` holds on both acceptance and refusal;
   `StoreNamesPred` holds on both verdicts (with output closure on `.Ok` only) for non-live
   contexts (`en.context.live = false`), scoped strictly to the 11 introducing `nbe.Known` slots
   and their 11 corresponding `synthetic.Context.names` fallback indices.
5. **Token coverage (`Types.lean`):** `limits.CancelToken` occurs inside `nbe.Engine` /
   `check.Checker` solely at `budget.cancel`, and no member's return payload contains an `Engine`,
   `Budget`, or `CancelToken` outside the returned engine/checker.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check Layered.Nbe.Physical

namespace Layered.Stateful.EvalPollSim

/-! ### 1. Whole-cursor poll predicates -/

/-- A single pure-host reply is not a `true` cancellation poll. -/
def NoTruePoll (r : ReplyAt pureSignature) : Prop :=
  ∀ tok b tok' tk, r = ⟨.cancelPoll, tok, (b, tok'), tk⟩ → b = false

/-- Every cancellation poll in the consumed cursor `used` answered `false`. -/
abbrev AllFalsePolls (used : Cursor pureSignature) : Prop :=
  AllReplies NoTruePoll used

/-- Some cancellation poll in the consumed cursor `used` answered `true`. -/
def HasTruePoll (used : Cursor pureSignature) : Prop :=
  ∃ tok tok' tk, ⟨.cancelPoll, tok, (true, tok'), tk⟩ ∈ used

theorem allFalsePolls_append {u₁ u₂ : Cursor pureSignature} :
    AllFalsePolls (u₁ ++ u₂) ↔ AllFalsePolls u₁ ∧ AllFalsePolls u₂ := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append_left u₂ hr),
           fun r hr => h r (List.mem_append_right u₁ hr)⟩
  · rintro ⟨h₁, h₂⟩ r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h₁ r hr
    · exact h₂ r hr

theorem allFalsePolls_iff_not_hasTruePoll (used : Cursor pureSignature) :
    AllFalsePolls used ↔ ¬ HasTruePoll used := by
  constructor
  · rintro hall ⟨tok, tok', tk, hmem⟩
    have := hall _ hmem tok true tok' tk rfl
    cases this
  · intro hnot r hr tok b tok' tk hreq
    cases b with
    | false => rfl
    | true => exact absurd ⟨tok, tok', tk, hreq ▸ hr⟩ hnot

/-! ### 2. Equality modulo `budget.cancel` -/

/-- Two engines agree on every field except `budget.cancel` (preserving `left`, `reached`, `probe`,
`aborted`, `wanted`, `failure`, `native`, `t`, `env`, `s`, caches, locals, and every other field). -/
def EngineEqModToken (en₁ en₂ : nbe.Engine) : Prop :=
  en₁ = { en₂ with budget := { en₂.budget with cancel := en₁.budget.cancel } }

/-- Two checkers agree on `gadgets` and on their engines modulo `budget.cancel`. -/
def CheckerEqModToken (ck₁ ck₂ : check.Checker) : Prop :=
  EngineEqModToken ck₁.en ck₂.en ∧ ck₁.gadgets = ck₂.gadgets

theorem EngineEqModToken.refl (en : nbe.Engine) : EngineEqModToken en en := rfl

theorem EngineEqModToken.symm {en₁ en₂ : nbe.Engine} (h : EngineEqModToken en₁ en₂) :
    EngineEqModToken en₂ en₁ := by
  unfold EngineEqModToken at h ⊢
  rw [h]

theorem EngineEqModToken.trans {en₁ en₂ en₃ : nbe.Engine}
    (h₁₂ : EngineEqModToken en₁ en₂) (h₂₃ : EngineEqModToken en₂ en₃) :
    EngineEqModToken en₁ en₃ := by
  unfold EngineEqModToken at h₁₂ h₂₃ ⊢
  rw [h₁₂, h₂₃]

theorem CheckerEqModToken.refl (ck : check.Checker) : CheckerEqModToken ck ck :=
  ⟨EngineEqModToken.refl ck.en, rfl⟩

theorem CheckerEqModToken.symm {ck₁ ck₂ : check.Checker} (h : CheckerEqModToken ck₁ ck₂) :
    CheckerEqModToken ck₂ ck₁ :=
  ⟨h.1.symm, h.2.symm⟩

theorem CheckerEqModToken.trans {ck₁ ck₂ ck₃ : check.Checker}
    (h₁₂ : CheckerEqModToken ck₁ ck₂) (h₂₃ : CheckerEqModToken ck₂ ck₃) :
    CheckerEqModToken ck₁ ck₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-! ### 3. Minimal physical transfer well-formedness (`EvalTransferWF`) -/

/-- Exact physical arena and flat-base well-formedness needed to discharge every transfer site
(`pagesGet`, `arcGetMut`) across the evaluator mutual group and `check.Checker` wrappers.
Depends on no view premise and on no semantic `EnvOK` or model invariant. -/
structure EvalTransferWF (en : nbe.Engine) : Prop where
  storeWF : TermStoreWF en.t.scope
  termLevelsWF : ArenaWF en.t.u.levels
  termLevelMapFlat : Layered.Nbe.LevelMapFlatOK en.t.u
  hintHeadsFlat : ∀ fm, (alloc.sync.Arc.deref en.t.scope.hints.heads.base).flat = some fm →
    FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  hintPrevFlat : ∀ fm, (alloc.sync.Arc.deref en.t.scope.hints.previous.base).flat = some fm →
    FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  namesWF : ArenaWF en.env.names
  declsFlat : ∀ fm, (alloc.sync.Arc.deref en.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameMapFlat : ∀ fm, (alloc.sync.Arc.deref en.env.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  storeLevelsWF : ArenaWF en.s.u.levels
  storeLevelMapFlat : Layered.Nbe.LevelMapFlatOK en.s.u

/-- `EvalTransferWF` follows directly from `RepPhysFailed` on `s` plus store-universe WF on `en.s`
(supplied by `StoreInv` in `PackageStoreSplit` or by `nbe.Store.new`), with no view premise. -/
theorem EvalTransferWF.of_repPhysFailed {s : parse.Input} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} (ht : en.t = s.t) (henv : en.env = s.env)
    (hphys : RepPhysFailed s rows)
    (hstoreLevels : ArenaWF en.s.u.levels)
    (hstoreFlat : Layered.Nbe.LevelMapFlatOK en.s.u) :
    EvalTransferWF en where
  storeWF := ht ▸ hphys.terms.store.terms.store
  termLevelsWF := ht ▸ hphys.terms.levels.mem
  termLevelMapFlat := fun fm hfm => by
    rw [ht] at hfm
    have hnone := hphys.unpacked.2.2.2.2.2.2.2.2.1
    change (alloc.sync.Arc.deref s.t.u.map.base).flat = none at hnone
    rw [hnone] at hfm
    cases hfm
  hintHeadsFlat := fun fm hfm => by
    rw [ht] at hfm
    rw [hphys.hintBasesUnpacked.1] at hfm
    cases hfm
  hintPrevFlat := fun fm hfm => by
    rw [ht] at hfm
    rw [hphys.hintBasesUnpacked.2] at hfm
    cases hfm
  namesWF := henv ▸ hphys.keys.tables.1
  declsFlat := fun fm hfm => by
    rw [henv] at hfm
    have hnone := hphys.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.2
    change (alloc.sync.Arc.deref s.env.decls).flat = none at hnone
    rw [hnone] at hfm
    cases hfm
  nameMapFlat := fun fm hfm => by
    rw [henv] at hfm
    have hnone := hphys.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
    change (alloc.sync.Arc.deref s.env.name_map).flat = none at hnone
    rw [hnone] at hfm
    cases hfm
  storeLevelsWF := hstoreLevels
  storeLevelMapFlat := hstoreFlat

/-- `EvalTransferWF` from `StoreInv` on `en.s` combined with `RepPhysFailed` on `s`. -/
theorem EvalTransferWF.of_repPhysFailed_storeInv {s : parse.Input} {rows : U32 → Option env.Decl}
    {W : Layered.Nbe.World} {G : Layered.Nbe.Physical.Ghost} {en : nbe.Engine}
    (ht : en.t = s.t) (henv : en.env = s.env)
    (hphys : RepPhysFailed s rows) (hstore : StoreInv W G en.s s.env) :
    EvalTransferWF en :=
  EvalTransferWF.of_repPhysFailed ht henv hphys hstore.levels.mem hstore.clearable.uFlat

/-! ### 4. Generic raw-U32 name-predicate telescope (`EngineNamePred`) -/

/-- Every raw name handle mentioned in expression `e` satisfies `P`. -/
def TermNamesPred (t : term.Terms) (P : U32 → Prop) (e : U32) : Prop :=
  ∀ n, MentionsName t e n → P n

/-- Every row `raw` of `rows` whose own name satisfies `P` has all its evaluator-accessible
references satisfying `P`. Matches `nbe.rs:4142-4157` (`Engine::definition` opens only safe,
non-partial `Definition` bodies; `Opaque`/`Theorem` bodies are never opened). -/
def RowsNamesPred (t : term.Terms) (rows : U32 → Option env.Decl) (P : U32 → Prop) : Prop :=
  ∀ n raw, rows n = some raw → P n →
    TermNamesPred t P raw.ty ∧
    (∀ val h, raw.kind = .Definition val h → raw.unsafe_ = false → raw.«partial» = false →
      TermNamesPred t P val) ∧
    (∀ ps ix ctors rec refl nst all res idx,
      raw.kind = .Inductive ps ix ctors rec refl nst all res idx →
      (∀ c ∈ ctors.val, P c) ∧ (∀ a ∈ all.val, P a)) ∧
    (∀ parent ps flds, raw.kind = .Constructor parent ps flds → P parent) ∧
    (∀ ps ix mt mn rules rk ind, raw.kind = .Recursor ps ix mt mn rules rk ind →
      P ind ∧ ∀ rl ∈ rules.val, P rl.ctor ∧ TermNamesPred t P rl.rhs)

/-- Every value slot and local-info term in `st` mentions only names satisfying `P`. -/
def StoreNamesPred (t : term.Terms) (P : U32 → Prop) (st : nbe.Store) : Prop :=
  (∀ (i : Nat) (slot : nbe.Slot), st.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ => P n
    | .Lam dom _ body | .Pi dom _ body => TermNamesPred t P dom ∧ TermNamesPred t P body
    | .LamType _ _ body | .Str body => TermNamesPred t P body
    | _ => True) ∧
  (∀ loc ∈ st.locals.val, ∀ val, loc.value = some val → TermNamesPred t P val)

/-- The 11 `nbe.Known` slots that `nbe.rs` uses to introduce names (`self.known(...)` at
`nbe.rs:3884-3888, 3946, 3954, 3957, 4292, 4294, 4920, 5363`). Excludes comparison-only slots
`and`, `eager_reduce`, and schema-only `list`. -/
def KnownIntroSlots (k : nbe.Known) : List (Option U32) :=
  [k.nat, k.nat_zero, k.nat_succ, k.string, k.string_of_list,
   k.char_, k.char_of_nat, k.list_nil, k.list_cons, k.bool_true, k.bool_false]

/-- Positions in `synthetic::SPELLINGS` (`synthetic.rs:28-32`) for the 11 introducing names
(`Bool.false`, `Bool.true`, `Char`, `Char.ofNat`, `List.cons`, `List.nil`, `Nat`, `Nat.succ`,
`Nat.zero`, `String`, `String.ofList`). Excludes `And` (0), `List` (8), `eagerReduce` (21), etc. -/
def introSpellingIndices : List Nat :=
  [2, 3, 4, 5, 9, 10, 11, 12, 13, 17, 18]

/-- Engine-side name-closure predicate for a non-live context (`en.context.live = false`), scoped
strictly to the 11 introducing `Known` slots and their 11 `context.names` fallback resolutions. -/
def EngineNamesPred (rows : U32 → Option env.Decl) (P : U32 → Prop) (en : nbe.Engine) : Prop :=
  en.context.live = false ∧
  (∀ loc ∈ en.locals.val, TermNamesPred en.t P loc.1 ∧
    ∀ val, loc.2 = some val → TermNamesPred en.t P val) ∧
  RowsNamesPred en.t rows P ∧
  (∀ opt ∈ KnownIntroSlots en.known, ∀ h, opt = some h → P h) ∧
  (∀ i ∈ introSpellingIndices, ∀ h, en.context.names.val[i]? = some (some h) → P h)

/-! ### 5. Entry-producer specifications (`cancelNever`) -/

/-- Specification for `check.Checker.with_safety`: consumes `cancelNever` and produces a checker
equal modulo token to the source `Checker.with_safety`, starting with `aborted = false`,
`probe = none`, `wanted = none`, `native = .Recorded`. -/
def CheckerWithSafetySimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker},
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.with_safety t env1 ctx store params unsafe_).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.with_safety t env1 ctx store params unsafe_).entry used =
      .ok (ck, []) →
    ∃ ck₀, check.Checker.with_safety t env1 ctx store params unsafe_ = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧
      ck.en.aborted = false ∧ ck.en.probe = none ∧ ck.en.wanted = none ∧ ck.en.native = .Recorded

/-- Specification for `check.Checker.new`. -/
def CheckerNewSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {ck : check.Checker},
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.new t env1 ctx store params).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.new t env1 ctx store params).entry used =
      .ok (ck, []) →
    ∃ ck₀, check.Checker.new t env1 ctx store params = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧
      ck.en.aborted = false ∧ ck.en.probe = none ∧ ck.en.wanted = none ∧ ck.en.native = .Recorded

/-- Specification for `check.Checker.continuing`. -/
def CheckerContinuingSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {local_binders : alloc.vec.Vec (U32 × U32)}
    {ck : check.Checker},
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.continuing t env1 ctx store params unsafe_ locals local_binders).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.continuing t env1 ctx store params unsafe_ locals local_binders).entry used =
      .ok (ck, []) →
    ∃ ck₀, check.Checker.continuing t env1 ctx store params unsafe_ locals local_binders = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧
      ck.en.aborted = false ∧ ck.en.probe = none ∧ ck.en.wanted = none ∧ ck.en.native = .Recorded

/-! ### 6. False-poll simulation and cancellation specifications (core engine & `check.Checker`) -/

/-- False-poll simulation specification for `nbe.Engine.eval`. -/
def EngineEvalFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → EngineEqModToken en en₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), []) →
    AllFalsePolls used →
    (∃ en₀', nbe.Engine.eval en₀ env1 e = .ok (res, en₀') ∧ EngineEqModToken en' en₀') ∧
      EvalTransferWF en'

/-- Cancellation-half specification for `nbe.Engine.eval` under `en.aborted = false`. -/
def EngineEvalTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), []) →
    HasTruePoll used →
    res = .Err () ∧ en'.aborted = false ∧ en'.budget.reached = some .Cancelled ∧
      (en.native ≠ .OnDemand → en.wanted = none → en'.wanted = none) ∧
      EvalTransferWF en'

/-- False-poll simulation specification for `nbe.Engine.whnf`. -/
def EngineWhnfFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → EngineEqModToken en en₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), []) →
    AllFalsePolls used →
    (∃ en₀', nbe.Engine.whnf en₀ v = .ok (res, en₀') ∧ EngineEqModToken en' en₀') ∧
      EvalTransferWF en'

/-- Cancellation-half specification for `nbe.Engine.whnf` under `en.aborted = false`. -/
def EngineWhnfTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), []) →
    HasTruePoll used →
    res = .Err () ∧ en'.aborted = false ∧ en'.budget.reached = some .Cancelled ∧
      (en.native ≠ .OnDemand → en.wanted = none → en'.wanted = none) ∧
      EvalTransferWF en'

/-- False-poll simulation specification for `nbe.Engine.quote`. -/
def EngineQuoteFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail},
    EvalTransferWF en → EngineEqModToken en en₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), []) →
    AllFalsePolls used →
    (∃ en₀', nbe.Engine.quote en₀ v = .ok (res, en₀') ∧ EngineEqModToken en' en₀') ∧
      EvalTransferWF en'

/-- Cancellation-half specification for `nbe.Engine.quote` under `en.aborted = false`. -/
def EngineQuoteTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail},
    EvalTransferWF en → en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), []) →
    HasTruePoll used →
    res = .Err () ∧ en'.aborted = false ∧ en'.budget.reached = some .Cancelled ∧
      (en.native ≠ .OnDemand → en.wanted = none → en'.wanted = none) ∧
      EvalTransferWF en'

/-- False-poll simulation specification for `check.Checker.whnf`. -/
def CheckerWhnfFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used →
    (∃ ck₀', check.Checker.whnf ck₀ e = .ok (res, ck₀') ∧ CheckerEqModToken ck' ck₀') ∧
      EvalTransferWF ck'.en

/-- Cancellation-half specification for `check.Checker.whnf` under `ck.en.aborted = false`. -/
def CheckerWhnfTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).entry used = .ok ((res, ck'), []) →
    HasTruePoll used →
    (∃ err, res = .Err err) ∧ ck'.en.aborted = false ∧ ck'.en.budget.reached = some .Cancelled ∧
      (ck.en.native ≠ .OnDemand → ck.en.wanted = none → ck'.en.wanted = none) ∧
      EvalTransferWF ck'.en

/-- False-poll simulation specification for `check.Checker.infer`. -/
def CheckerInferFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used →
    (∃ ck₀', check.Checker.infer ck₀ e check1 = .ok (res, ck₀') ∧ CheckerEqModToken ck' ck₀') ∧
      EvalTransferWF ck'.en

/-- Cancellation-half specification for `check.Checker.infer` under `ck.en.aborted = false`. -/
def CheckerInferTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).entry used = .ok ((res, ck'), []) →
    HasTruePoll used →
    (∃ err, res = .Err err) ∧ ck'.en.aborted = false ∧ ck'.en.budget.reached = some .Cancelled ∧
      (ck.en.native ≠ .OnDemand → ck.en.wanted = none → ck'.en.wanted = none) ∧
      EvalTransferWF ck'.en

/-- False-poll simulation specification for `check.Checker.defeq`. -/
def CheckerDefeqFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {a b : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used →
    (∃ ck₀', check.Checker.defeq ck₀ a b = .ok (res, ck₀') ∧ CheckerEqModToken ck' ck₀') ∧
      EvalTransferWF ck'.en

/-- Cancellation-half specification for `check.Checker.defeq` under `ck.en.aborted = false`. -/
def CheckerDefeqTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {a b : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).entry used = .ok ((res, ck'), []) →
    HasTruePoll used →
    (∃ err, res = .Err err) ∧ ck'.en.aborted = false ∧ ck'.en.budget.reached = some .Cancelled ∧
      (ck.en.native ≠ .OnDemand → ck.en.wanted = none → ck'.en.wanted = none) ∧
      EvalTransferWF ck'.en

/-- False-poll simulation specification for `check.Checker.infer_sort`. -/
def CheckerInferSortFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used →
    (∃ ck₀', check.Checker.infer_sort ck₀ e check1 = .ok (res, ck₀') ∧ CheckerEqModToken ck' ck₀') ∧
      EvalTransferWF ck'.en

/-- False-poll simulation specification for `check.Checker.ensure_sort`. -/
def CheckerEnsureSortFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used →
    (∃ ck₀', check.Checker.ensure_sort ck₀ e = .ok (res, ck₀') ∧ CheckerEqModToken ck' ck₀') ∧
      EvalTransferWF ck'.en

/-- False-poll simulation specification for `check.Checker.pi`. -/
def CheckerPiFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used →
    (∃ ck₀', check.Checker.pi ck₀ e = .ok (res, ck₀') ∧ CheckerEqModToken ck' ck₀') ∧
      EvalTransferWF ck'.en

/-- False-poll simulation specification for `check.Checker.certify`. -/
def CheckerCertifyFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e w : U32}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used →
    (∃ ck₀', check.Checker.certify ck₀ e w = .ok (res, ck₀') ∧ CheckerEqModToken ck' ck₀') ∧
      EvalTransferWF ck'.en

/-- False-poll simulation specification for `check.Checker.checked_local`. -/
def CheckerCheckedLocalFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {ty : U32} {binder : Option U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used →
    (∃ ck₀', check.Checker.checked_local ck₀ ty binder = .ok (res, ck₀') ∧ CheckerEqModToken ck' ck₀') ∧
      EvalTransferWF ck'.en

/-! ### 7. Run-form `EngineNamePred` specifications (store frame on both verdicts, output on `.Ok`) -/

/-- Run-form name-closure specification for `nbe.Engine.eval` (non-live context). -/
def EngineEvalNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → EnvRows en.env rows →
    EngineNamesPred rows P en → StoreNamesPred en.t P en.s → TermNamesPred en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), []) →
    StoreNamesPred en'.t P en'.s

/-- Run-form name-closure specification for `nbe.Engine.quote` (non-live context). -/
def EngineQuoteNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail},
    EvalTransferWF en → EnvRows en.env rows →
    EngineNamesPred rows P en → StoreNamesPred en.t P en.s →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), []) →
    StoreNamesPred en'.t P en'.s ∧ (∀ out, res = .Ok out → TermNamesPred en'.t P out)

/-- Run-form name-closure specification for `check.Checker.whnf` (non-live context). -/
def CheckerWhnfNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EnvRows ck.en.env rows →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s ∧ (∀ out, res = .Ok out → TermNamesPred ck'.en.t P out)

/-- Run-form name-closure specification for `check.Checker.infer` (non-live context). -/
def CheckerInferNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EnvRows ck.en.env rows →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s ∧ (∀ out, res = .Ok out → TermNamesPred ck'.en.t P out)

/-- Run-form store-frame name-closure specification for `check.Checker.defeq` (both verdicts). -/
def CheckerDefeqNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {a b : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EnvRows ck.en.env rows →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s →
    TermNamesPred ck.en.t P a → TermNamesPred ck.en.t P b →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s

/-- Run-form store-frame name-closure specification for `check.Checker.ensure_sort` (both verdicts). -/
def CheckerEnsureSortNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EnvRows ck.en.env rows →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s

/-- Run-form store-frame name-closure specification for `check.Checker.pi` (both verdicts, output on `.Ok`). -/
def CheckerPiNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → EnvRows ck.en.env rows →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s ∧
      (∀ dom body b, res = .Ok (dom, body, b) →
        TermNamesPred ck'.en.t P dom ∧ TermNamesPred ck'.en.t P body)

end Layered.Stateful.EvalPollSim
