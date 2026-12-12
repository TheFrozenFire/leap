import Layered.Nbe.Physical.Knot
import Layered.Stateful.EngineFrame
import LeapRefinement.Host.SessionPoolBody
import LeapRefinement.Host.Twin.Bodies.L006_0
import LeapRefinement.Host.Twin.Bodies.L007_0
import LeapRefinement.Host.Twin.Bodies.L012_0
import LeapRefinement.Host.Twin.Bodies.L016_0
import LeapRefinement.Host.Twin.Bodies.L022_0
import LeapRefinement.Host.Twin.Bodies.L023_0
import LeapRefinement.Host.Twin.Bodies.L024_0
import LeapRefinement.Host.Twin.Bodies.L025_0
import LeapRefinement.Host.Twin.Bodies.L027_0

/-!
# Shared Evaluator False-Poll Simulation, Cancellation, and Name Preservation Interface (`EvalPollSim`)

Sorry-free specification and helper module (placed strictly below `Layered.Stateful.Inductive`)
for the shared `Body.mutual_spec` run induction over the 147-member evaluator mutual group
(`Leap.Host.Twin.Body.Kernel.nbe.*`, `L014_0`) and the `check.Checker` wrappers above it.

**Policy note (Option 2):** The `...Spec` definitions in Sections 5–7 are the statement surface
for reviewer sign-off only. No theorem or bridge may take a `...Spec` definition as a hypothesis;
each will be replaced by an actual proved, zero-`sorry` theorem mapped in `other_site_contracts.toml`.

1. **Whole-cursor prefix cutting:** Callers holding a §1.7 run `body.eval body.entry q = .ok (out, rest)`
   cut to its consumed prefix via `Body.eval_truncate` (`Host/SessionPoolBody.lean:286`, re-exported as
   `eval_to_consumed`) and split by `allFalsePolls_or_hasTruePoll`.
2. **False-poll simulation (`AllFalsePolls used`):** Relates a whole-cursor returning run on a legal
   pure-host cursor whose cancellation polls all answered `false` to the extracted source function
   (with `AtomicBoolAlign1U8.load` sealed to `ok false`), equal modulo `budget.cancel`
   (`EngineEqModToken` / `CheckerEqModToken`), preserving `EvalTransferWF`, `TermsPrefix`, `env`,
   `context`, and `RecordedModeOK`. No entry restriction on `probe`/`aborted`/`wanted`/`native`.
3. **Cancellation half (`HasTruePoll used`, under `en.aborted = false`):**
   - `Budget::beat` (`limits.rs:114-130`) never consults `reached`: a later heartbeat with a false
     poll and remaining budget succeeds, and one with zero budget overwrites `reached` with
     `Heartbeats`. Both refusal and `reached = some .Cancelled` therefore hold because no further
     heartbeat runs after the cancelled heartbeat: under `aborted = false`, `charge_probe` returns
     at `self.heartbeat()?` before testing the probe (`nbe.rs:4119-4129`), so a cancelled heartbeat
     never sets `aborted`, and the two recoveries act only on `aborted` (`nbe.rs:4275-4284, 6112-6118`).
   - Exact `en'.failure` is not fixed universally because `check_telescope` (`nbe.rs:6713-6725`) can
     restore a saved non-Unsupported failure on retry; exact `Err` diagnostic is not promised at
     `verdict`-ending wrappers because `diagnostic::verdict` (`nbe/diagnostic.rs:349-367`) substitutes
     `Unsupported("stopped for a native verdict")` when `wanted.is_some()`.
   - Engine theorems preserve `EvalTransferWF`, `TermsPrefix`, `env`, `context`, and `RecordedModeOK`,
     giving callers the returned engine frame without directly claiming `IndFailCore` (which the outer
     stage continuation re-establishes).
4. **Sites reached:** `Kernel.nbe.*` and polling `check.Checker.*` bodies reach only `cancelPoll`
   plus transfer sites (`pagesGet`, `arcGetMut`, discharged under `EvalTransferWF`);
   `Checker.{with_safety, new, continuing}` additionally read `cancelNever` (and `env.name_map`
   when `ctx.live = true`); `Checker.local` (calling `nbe.Engine.push_local`) and `Checker.bind`
   are row-T transfer-only with no `cancelPoll`.
5. **Names half (`*NamesRunSpec`):** Strengthened *locally* with `EngineTermsPhysOK` (supplying
   `TermsPhysOK`, `StoreTermsIn`, `LocalsIn`, and `frozen` prefix agreement for `en.packed` and
   `en.extra`), `EnvHandlesIn en.t rows`, and input expression bounds, leaving `EvalTransferWF`
   minimal on the false-poll/cancellation half so zero-rank private heads remain possible.
6. **Token coverage (`Types.lean`):** `limits.CancelToken` sits only at `budget.cancel` within
   `nbe.Engine` / `check.Checker`, and no member's return payload contains an `Engine`, `Budget`,
   or `CancelToken` outside the returned engine/checker.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check Layered.Nbe.Physical

namespace Layered.Stateful.EvalPollSim

/-! ### 1. Whole-cursor poll predicates and prefix cutting (`Body.eval_truncate`) -/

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

theorem allFalsePolls_or_hasTruePoll (used : Cursor pureSignature) :
    AllFalsePolls used ∨ HasTruePoll used := by
  by_cases h : HasTruePoll used
  · exact .inr h
  · exact .inl ((allFalsePolls_iff_not_hasTruePoll used).mpr h)

/-- Cut a §1.7 run `body.eval body.entry q = .ok (out, rest)` to its exact consumed prefix `used`
(`Body.eval_truncate`, `Host/SessionPoolBody.lean:286`), preserving `LegalReply`. -/
theorem eval_to_consumed {α : Type} {own : Option InputId}
    (body : Body pureSignature α) {q rest : Cursor pureSignature} {out : α}
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : body.eval body.entry q = .ok (out, rest)) :
    ∃ used, q = used ++ rest ∧
      AllReplies (LegalReply pureClosures own) used ∧
      body.eval body.entry used = .ok (out, []) := by
  obtain ⟨used, hq, hused⟩ := Body.eval_truncate body hrun
  exact ⟨used, hq, fun r hr => hleg r (hq ▸ List.mem_append_left rest hr), hused⟩

/-! ### 2. Equality modulo `budget.cancel` (`EqModToken`) and recorded-mode preservation -/

/-- Two budgets agree on `left` and `reached`, differing at most in `cancel`. -/
def BudgetEqModToken (b₁ b₂ : limits.Budget) : Prop :=
  b₁ = { b₂ with cancel := b₁.cancel }

/-- Two engines agree on every field except `budget.cancel`. -/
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

/-- Typeclass lifting equality modulo `budget.cancel` uniformly across the 147-member evaluator
mutual group (`L014_0`) for the shared `Body.mutual_spec` induction. -/
class EqModToken (α : Type) where
  rel : α → α → Prop
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z

instance (priority := low) eqModTokenDefault {α : Type} : EqModToken α where
  rel := Eq
  refl := fun _ => rfl
  symm := Eq.symm
  trans := Eq.trans

instance : EqModToken limits.Budget where
  rel := BudgetEqModToken
  refl := fun _ => rfl
  symm := fun h => by unfold BudgetEqModToken at h ⊢; rw [h]
  trans := fun h₁ h₂ => by unfold BudgetEqModToken at h₁ h₂ ⊢; rw [h₁, h₂]

instance : EqModToken nbe.Engine where
  rel := EngineEqModToken
  refl := EngineEqModToken.refl
  symm := EngineEqModToken.symm
  trans := EngineEqModToken.trans

instance : EqModToken check.Checker where
  rel := CheckerEqModToken
  refl := CheckerEqModToken.refl
  symm := CheckerEqModToken.symm
  trans := CheckerEqModToken.trans

instance {α β : Type} [EqModToken α] [EqModToken β] : EqModToken (α × β) where
  rel := fun a b => EqModToken.rel a.1 b.1 ∧ EqModToken.rel a.2 b.2
  refl := fun a => ⟨EqModToken.refl a.1, EqModToken.refl a.2⟩
  symm := fun h => ⟨EqModToken.symm h.1, EqModToken.symm h.2⟩
  trans := fun h₁ h₂ => ⟨EqModToken.trans h₁.1 h₂.1, EqModToken.trans h₁.2 h₂.2⟩

instance {α β : Type} [EqModToken α] [EqModToken β] : EqModToken (core.result.Result α β) where
  rel
    | .Ok a, .Ok b => EqModToken.rel a b
    | .Err a, .Err b => EqModToken.rel a b
    | _, _ => False
  refl := fun x => by cases x <;> exact EqModToken.refl _
  symm := fun {x y} h => by cases x <;> cases y <;> first | exact EqModToken.symm h | cases h
  trans := fun {x y z} h₁ h₂ => by
    cases x <;> cases y <;> cases z <;> first | exact EqModToken.trans h₁ h₂ | cases h₁ | cases h₂

instance {α : Type} [EqModToken α] : EqModToken (Option α) where
  rel
    | none, none => True
    | some a, some b => EqModToken.rel a b
    | _, _ => False
  refl := fun x => by cases x <;> first | trivial | exact EqModToken.refl _
  symm := fun {x y} h => by cases x <;> cases y <;> first | exact EqModToken.symm h | exact h
  trans := fun {x y z} h₁ h₂ => by
    cases x <;> cases y <;> cases z <;> first | exact EqModToken.trans h₁ h₂ | exact False.elim h₁ | exact False.elim h₂ | trivial

/-- Chained recorded-mode invariant for M3 / non-`OnDemand` checker invocations:
established by `Checker.{with_safety, new, continuing}` (`nbe.rs:1941-1952`) and preserved
across consecutive calls so `aborted = false` holds at every step. Separate from `OnDemand`
worker retries. -/
def RecordedModeOK (en : nbe.Engine) : Prop :=
  en.aborted = false ∧ en.native = .Recorded ∧ en.wanted = none ∧ en.probe = none

/-- Basic physical step frame preserved on both acceptance and cancellation (distinct from the
outer stage continuation's `IndFailCore`). -/
def EngineStepFrame (en en' : nbe.Engine) : Prop :=
  en'.env = en.env ∧ en'.context = en.context ∧ TermsPrefix en.t en'.t

/-! ### 3. Minimal physical transfer well-formedness (`EvalTransferWF`) -/

/-- Flat-base well-formedness of an environment's `name_map` when backed by a flat map
(needed by `Engine::new → Known::new → synthetic::known` only when `ctx.live = true`). -/
def NameMapFlatOK (ev : env.Environment) : Prop :=
  ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

/-- Exact physical arena and flat-base well-formedness needed to discharge every transfer site
(`pagesGet`, `arcGetMut`) across the evaluator mutual group and `check.Checker` wrappers.
Requires no view premise and no semantic `EnvOK` or model invariant; store-universe facts
(`storeLevelsWF`, `storeLevelMapFlat`) come from `PackageStoreSplit.storeInv` or a fresh
`nbe.Store.new` (not from `IndFailCore` alone). -/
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
  nameMapFlat : NameMapFlatOK en.env
  storeLevelsWF : ArenaWF en.s.u.levels
  storeLevelMapFlat : Layered.Nbe.LevelMapFlatOK en.s.u

/-- `EvalTransferWF` follows directly from `RepPhysFailed` on `s` plus store-universe WF on `en.s`
(supplied by `PackageStoreSplit.storeInv` or `nbe.Store.new`), with no view premise. -/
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

/-- `EvalTransferWF` from `StoreInv` on `en.s` (`PackageStoreSplit.storeInv`) combined with
`RepPhysFailed` on `s`. -/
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
references satisfying `P` (`nbe.rs:4142-4157`). -/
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
`nbe.rs:3884-3888, 3946, 3954, 3957, 4292, 4294, 4920, 5363`). -/
def KnownIntroSlots (k : nbe.Known) : List (Option U32) :=
  [k.nat, k.nat_zero, k.nat_succ, k.string, k.string_of_list,
   k.char_, k.char_of_nat, k.list_nil, k.list_cons, k.bool_true, k.bool_false]

/-- Positions in `synthetic::SPELLINGS` (`synthetic.rs:28-32`) for the 11 introducing names. -/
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

/-- Local physical backing required on the names half only (eliminating `en.packed` / `en.extra`
mismatch while keeping `EvalTransferWF` minimal on the false-poll/cancellation half). -/
def EngineNamesBacking (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop :=
  EvalTransferWF en ∧ EngineTermsPhysOK en ∧ EnvRows en.env rows ∧ EnvHandlesIn en.t rows

/-! ### 5. Entry-producer & row-T transfer specifications (statement surface only) -/

/-- Statement surface for `check.Checker.with_safety`: reads `cancelNever` (and `env1.name_map`
only when `ctx.live = true`), establishing `CheckerEqModToken`, `RecordedModeOK`, and `t`/`env`
identity. -/
def CheckerWithSafetySimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker},
    (ctx.live = true → NameMapFlatOK env1) →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.with_safety t env1 ctx store params unsafe_).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.with_safety t env1 ctx store params unsafe_).entry used =
      .ok (ck, []) →
    ∃ ck₀, check.Checker.with_safety t env1 ctx store params unsafe_ = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧ RecordedModeOK ck.en ∧ ck.en.t = t ∧ ck.en.env = env1

/-- Statement surface for `check.Checker.new`. -/
def CheckerNewSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {ck : check.Checker},
    (ctx.live = true → NameMapFlatOK env1) →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.new t env1 ctx store params).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.new t env1 ctx store params).entry used =
      .ok (ck, []) →
    ∃ ck₀, check.Checker.new t env1 ctx store params = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧ RecordedModeOK ck.en ∧ ck.en.t = t ∧ ck.en.env = env1

/-- Statement surface for `check.Checker.continuing`. -/
def CheckerContinuingSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {t : term.Terms} {env1 : env.Environment} {ctx : synthetic.Context}
    {store : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {local_binders : alloc.vec.Vec (U32 × U32)}
    {ck : check.Checker},
    (ctx.live = true → NameMapFlatOK env1) →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.continuing t env1 ctx store params unsafe_ locals local_binders).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.continuing t env1 ctx store params unsafe_ locals local_binders).entry used =
      .ok (ck, []) →
    ∃ ck₀, check.Checker.continuing t env1 ctx store params unsafe_ locals local_binders = .ok ck₀ ∧
      CheckerEqModToken ck ck₀ ∧ RecordedModeOK ck.en ∧ ck.en.t = t ∧ ck.en.env = env1

/-- Row-T transfer statement surface for `check.Checker.local` (calls `nbe.Engine.push_local` +
`term.Terms.node`; reaches no `cancelPoll`). -/
def CheckerLocalTransferSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {ty : U32} {val binder : Option U32} {out : U32},
    EvalTransferWF ck.en →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.local ck ty val binder).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.local ck ty val binder).entry used = .ok ((out, ck'), []) →
    check.Checker.local ck ty val binder = .ok (out, ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en

/-- Row-T transfer statement surface for `check.Checker.bind` (reaches no `cancelPoll`). -/
def CheckerBindTransferSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {vars : Slice U32} {body : U32} {lam : Bool} {out : U32},
    EvalTransferWF ck.en →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.bind ck vars body lam).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.bind ck vars body lam).entry used = .ok ((out, ck'), []) →
    check.Checker.bind ck vars body lam = .ok (out, ck') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en

/-! ### 6. False-poll simulation and cancellation statement surfaces (core engine & `check.Checker`) -/

/-- Helper predicate for a false-poll simulation postcondition on `nbe.Engine`. -/
def EngineFalsePollPost {α : Type} (en en' : nbe.Engine) (res : α)
    (srcCall : Result (α × nbe.Engine)) : Prop :=
  (∃ en₀', srcCall = .ok (res, en₀') ∧ EngineEqModToken en' en₀') ∧
    EvalTransferWF en' ∧ EngineStepFrame en en' ∧
    (RecordedModeOK en → RecordedModeOK en')

/-- Helper predicate for a true-poll cancellation postcondition on an internal `nbe.Engine` member. -/
def EngineTruePollPost {α : Type} (en en' : nbe.Engine) (res : core.result.Result α nbe.Fail) : Prop :=
  res = .Err () ∧ en'.aborted = false ∧ en'.budget.reached = some .Cancelled ∧
    (RecordedModeOK en → RecordedModeOK en') ∧
    EvalTransferWF en' ∧ EngineStepFrame en en'

/-- Helper predicate for a false-poll simulation postcondition on `check.Checker`. -/
def CheckerFalsePollPost {α : Type} (ck ck' : check.Checker) (res : α)
    (srcCall : Result (α × check.Checker)) : Prop :=
  (∃ ck₀', srcCall = .ok (res, ck₀') ∧ CheckerEqModToken ck' ck₀') ∧
    EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
    (RecordedModeOK ck.en → RecordedModeOK ck'.en)

/-- Helper predicate for a true-poll cancellation postcondition on a `check.Checker` wrapper. -/
def CheckerTruePollPost {α : Type} (ck ck' : check.Checker)
    (res : core.result.Result α (error_ast.Error error.Diagnostic)) : Prop :=
  (∃ err, res = .Err err) ∧ ck'.en.aborted = false ∧ ck'.en.budget.reached = some .Cancelled ∧
    (RecordedModeOK ck.en → RecordedModeOK ck'.en) ∧
    EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en

def EngineEvalFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → EngineEqModToken en en₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), []) →
    AllFalsePolls used →
    EngineFalsePollPost en en' res (nbe.Engine.eval en₀ env1 e)

def EngineEvalTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), []) →
    HasTruePoll used → EngineTruePollPost en en' res

def EngineWhnfFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → EngineEqModToken en en₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), []) →
    AllFalsePolls used →
    EngineFalsePollPost en en' res (nbe.Engine.whnf en₀ v)

def EngineWhnfTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail},
    EvalTransferWF en → en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), []) →
    HasTruePoll used → EngineTruePollPost en en' res

def EngineQuoteFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en₀ en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail},
    EvalTransferWF en → EngineEqModToken en en₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), []) →
    AllFalsePolls used →
    EngineFalsePollPost en en' res (nbe.Engine.quote en₀ v)

def EngineQuoteTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail},
    EvalTransferWF en → en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), []) →
    HasTruePoll used → EngineTruePollPost en en' res

def CheckerWhnfFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.whnf ck₀ e)

def CheckerWhnfTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).entry used = .ok ((res, ck'), []) →
    HasTruePoll used → CheckerTruePollPost ck ck' res

def CheckerInferFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.infer ck₀ e check1)

def CheckerInferTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).entry used = .ok ((res, ck'), []) →
    HasTruePoll used → CheckerTruePollPost ck ck' res

def CheckerDefeqFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {a b : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.defeq ck₀ a b)

def CheckerDefeqTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {a b : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).entry used = .ok ((res, ck'), []) →
    HasTruePoll used → CheckerTruePollPost ck ck' res

def CheckerIsPropFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.is_prop ck₀ e)

def CheckerIsPropTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).entry used = .ok ((res, ck'), []) →
    HasTruePoll used → CheckerTruePollPost ck ck' res

/-- `Checker.infer_sort` calls `Engine.infer_term` then `level_of_sort` (independent of `Checker.infer`). -/
def CheckerInferSortFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.infer_sort ck₀ e check1)

def CheckerInferSortTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry used = .ok ((res, ck'), []) →
    HasTruePoll used → CheckerTruePollPost ck ck' res

def CheckerEnsureSortFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.ensure_sort ck₀ e)

def CheckerEnsureSortTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry used = .ok ((res, ck'), []) →
    HasTruePoll used → CheckerTruePollPost ck ck' res

def CheckerPiFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32}
    {res : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.pi ck₀ e)

def CheckerPiTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).entry used = .ok ((res, ck'), []) →
    HasTruePoll used → CheckerTruePollPost ck ck' res

def CheckerCertifyFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e w : U32}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.certify ck₀ e w)

def CheckerCertifyTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e w : U32}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).entry used = .ok ((res, ck'), []) →
    HasTruePoll used → CheckerTruePollPost ck ck' res

def CheckerCheckedLocalFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {ty : U32} {binder : Option U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).entry used = .ok ((res, ck'), []) →
    AllFalsePolls used → CheckerFalsePollPost ck ck' res (check.Checker.checked_local ck₀ ty binder)

def CheckerCheckedLocalTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {ty : U32} {binder : Option U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).entry used = .ok ((res, ck'), []) →
    HasTruePoll used → CheckerTruePollPost ck ck' res

/-- Statement surface for `check.Checker.telescope01check_ctorclosure` (`inductive.rs:1547`);
the three polling generic `Checker.telescope` instances (`ctor_fields:672`,
`check_ctor_param_domains:1373`, `recursive_argument:1801` — `i2108726125`, `i317632985`,
`i345717661`) share the same loop contract and will be mapped under their exact monomorphized keys. -/
def CheckerTelescopeCheckCtorFalsePollSimSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck₀ ck' : check.Checker} {e : U32} {cl cl1 cl2 cl3 cl4 : inductive.check_ctor.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → CheckerEqModToken ck ck₀ →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).entry used =
      .ok ((res, ck', cl1, cl2, cl3, cl4), []) →
    AllFalsePolls used →
    (∃ ck₀', check.Checker.telescope01check_ctorclosure ck₀ e cl =
      .ok (res, ck₀', cl1, cl2, cl3, cl4) ∧ CheckerEqModToken ck' ck₀') ∧
      EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en ∧
      (RecordedModeOK ck.en → RecordedModeOK ck'.en)

def CheckerTelescopeCheckCtorTruePollRefusalSpec : Prop :=
  ∀ {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {cl cl1 cl2 cl3 cl4 : inductive.check_ctor.closure}
    {res : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)},
    EvalTransferWF ck.en → ck.en.aborted = false →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).entry used =
      .ok ((res, ck', cl1, cl2, cl3, cl4), []) →
    HasTruePoll used → CheckerTruePollPost ck ck' res

/-! ### 7. Run-form `EngineNamePred` statement surfaces (locally strengthened with `EngineNamesBacking`) -/

def EngineEvalNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32} {res : core.result.Result nbe.V nbe.Fail},
    EngineNamesBacking rows en → e.val < termLen en.t.scope →
    EngineNamesPred rows P en → StoreNamesPred en.t P en.s → TermNamesPred en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval en env1 e).entry used = .ok ((res, en'), []) →
    StoreNamesPred en'.t P en'.s

def EngineWhnfNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result nbe.V nbe.Fail},
    EngineNamesBacking rows en →
    EngineNamesPred rows P en → StoreNamesPred en.t P en.s →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf en v).entry used = .ok ((res, en'), []) →
    StoreNamesPred en'.t P en'.s

def EngineQuoteNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {en en' : nbe.Engine} {v : nbe.V} {res : core.result.Result U32 nbe.Fail},
    EngineNamesBacking rows en →
    EngineNamesPred rows P en → StoreNamesPred en.t P en.s →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote en v).entry used = .ok ((res, en'), []) →
    StoreNamesPred en'.t P en'.s ∧ (∀ out, res = .Ok out → TermNamesPred en'.t P out)

def CheckerWhnfNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.whnf ck e).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s ∧ (∀ out, res = .Ok out → TermNamesPred ck'.en.t P out)

def CheckerInferNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer ck e check1).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s ∧ (∀ out, res = .Ok out → TermNamesPred ck'.en.t P out)

def CheckerInferSortNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s

def CheckerDefeqNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {a b : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → a.val < termLen ck.en.t.scope → b.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s →
    TermNamesPred ck.en.t P a → TermNamesPred ck.en.t P b →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.defeq ck a b).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s

def CheckerIsPropNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result Bool (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.is_prop ck e).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s

def CheckerEnsureSortNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s

/-- `Checker.pi` returns `(w, a, b)` = `(whnf Pi, domain, body)` (`check.rs:368-371`, `Funs.lean:68556`);
on `.Ok (w, a, b)`, all three expressions are closed under `P`. -/
def CheckerPiNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e : U32}
    {res : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P e →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.pi ck e).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s ∧
      (∀ w a b, res = .Ok (w, a, b) →
        TermNamesPred ck'.en.t P w ∧ TermNamesPred ck'.en.t P a ∧ TermNamesPred ck'.en.t P b)

def CheckerCertifyNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {e w : U32}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → e.val < termLen ck.en.t.scope → w.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s →
    TermNamesPred ck.en.t P e → TermNamesPred ck.en.t P w →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.certify ck e w).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s

def CheckerCheckedLocalNamesRunSpec : Prop :=
  ∀ {rows : U32 → Option env.Decl} {P : U32 → Prop}
    {own : Option InputId} {used : Cursor pureSignature}
    {ck ck' : check.Checker} {ty : U32} {binder : Option U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)},
    EngineNamesBacking rows ck.en → ty.val < termLen ck.en.t.scope →
    EngineNamesPred rows P ck.en → StoreNamesPred ck.en.t P ck.en.s → TermNamesPred ck.en.t P ty →
    AllReplies (LegalReply pureClosures own) used →
    (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).eval
      (Leap.Host.Twin.Body.Kernel.check.Checker.checked_local ck ty binder).entry used = .ok ((res, ck'), []) →
    StoreNamesPred ck'.en.t P ck'.en.s ∧ EngineNamesPred rows P ck'.en ∧
      (∀ out, res = .Ok out → TermNamesPred ck'.en.t P out)

end Layered.Stateful.EvalPollSim
