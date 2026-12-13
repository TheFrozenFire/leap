import LeapRefinement.Transfer.Twin.BuiltinsM4
import LeapRefinement.Transfer.Twin.NbeStore
import Layered.Stateful.DeclareExpectedP
import Layered.Stateful.EvalPollSimIndHelpers
import Layered.Check.Unwind
import Layered.Check.VerifierEngineP
import Layered.Check.InstallFrame
import LeapRefinement.Transfer.Twin.Synthetic
import LeapRefinement.Transfer.Twin.Env
import LeapRefinement.Transfer.Twin.ScopeBackend
import LeapRefinement.Terms.Store

/-! Source replay for reserved declarations’ signatures and syntactic comparisons. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

/-- Replay the reserved-signature comparison after constructing its expected type. -/
theorem check_signature_from_expected_src {ck : check.Checker} {nm : Str} {u ty : U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (expectedSrc : ∀ {q rest : Cursor pureSignature} {r : core.result.Result U32
        (error_ast.Error error.Diagnostic)} {next : check.Checker},
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.builtins.expected_type ck nm u).eval
        (Twin.Body.Kernel.builtins.expected_type ck nm u).entry q = Result.ok ((r, next), rest) →
      builtins.expected_type ck nm u = Result.ok (r, next) ∧ (∀ e, r = .Ok e → TermStoreWF next.en.t.scope))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.check_signature ck nm u ty).eval
      (Twin.Body.Kernel.builtins.check_signature ck nm u ty).entry q = Result.ok (out, rest)) :
    builtins.check_signature ck nm u ty = Result.ok out := by
  rw [Twin.Body.Kernel.builtins.check_signature.eq_body] at run
  rw [builtins.check_signature.eq_def]
  obtain ⟨⟨expected, next⟩, mid, expectedRun, run⟩ := body_bind_ok run
  obtain ⟨expectedEq, store⟩ := expectedSrc legal expectedRun
  rw [expectedEq, bind_ok]
  cases expected with
  | Err err => exact (body_lift_ok run).1
  | Ok e =>
    dsimp only at run ⊢
    obtain ⟨_, pre⟩ := body_prefix _ _ expectedRun
    obtain ⟨same, _, equality, run⟩ := body_bind_ok run
    change (Aeneas.Std.bind (next.en.t.same_structure ty e) _) = Result.ok out
    have arenas := store e rfl
    rw [term.Terms.same_structure_src arenas.packed arenas.extra arenas.level_args arenas.nats arenas.strs
      (allReplies_suffix (pre ▸ legal)) equality, bind_ok]
    exact (body_lift_ok run).1

private abbrev Verdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

set_option maxHeartbeats 1500000 in
/-- Replay the checkpoint comparison and conditionally restore the pre-validation term store. -/
theorem parse.validate_signature_of_src
    {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {row : env.Decl}
    {out : Verdict × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (validateSrc : ∀ {q₁ rest₁ : Cursor pureSignature} {out₁ : Verdict × term.Terms},
      AllReplies (LegalReply pureSessionProgram.closures o) q₁ →
      (Twin.Body.Kernel.builtins.validate t ev ctx row).eval
        (Twin.Body.Kernel.builtins.validate t ev ctx row).entry q₁ = Result.ok (out₁, rest₁) →
      builtins.validate t ev ctx row = Result.ok out₁)
    (rewindSrc : ∀ {checked rewound : term.Terms} {base : term.TermsCheckpoint}
        {q₁ rest₁ : Cursor pureSignature},
      term.Terms.checkpoint t = Result.ok base →
      (∃ r, builtins.validate t ev ctx row = Result.ok (r, checked)) →
      AllReplies (LegalReply pureSessionProgram.closures o) q₁ →
      (Twin.Body.Kernel.term.Terms.rewind checked base).eval
        (Twin.Body.Kernel.term.Terms.rewind checked base).entry q₁ = Result.ok (rewound, rest₁) →
      term.Terms.rewind checked base = Result.ok rewound)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.validate_signature t ev ctx row).eval
      (Twin.Body.Kernel.parse.validate_signature t ev ctx row).entry q = Result.ok (out, rest)) :
    parse.validate_signature t ev ctx row = Result.ok out := by
  rw [Twin.Body.Kernel.parse.validate_signature.eq_body] at run
  rw [parse.validate_signature.eq_def]
  obtain ⟨base, baseCall, run⟩ := body_bind_lift_ok run
  rw [baseCall, bind_ok]
  obtain ⟨⟨verdict, checked⟩, _, validation, run⟩ := body_bind_ok run
  have source := validateSrc legal validation
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, tc, run⟩ := body_bind_lift_ok run
  rw [tc, bind_ok]
  obtain ⟨changed, compare, run⟩ := body_bind_lift_ok run
  rw [compare, bind_ok]
  by_cases diff : changed = true
  · rw [ite_eq_left diff]
    replace run := (body_dite_pos diff).symm.trans run
    obtain ⟨_, pre⟩ := body_prefix _ _ validation
    obtain ⟨_, _, rewind, run⟩ := body_bind_ok run
    rw [rewindSrc baseCall ⟨_, source⟩ (allReplies_suffix (pre ▸ legal)) rewind, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right diff]
    exact (body_lift_ok ((body_dite_neg diff).symm.trans run)).1

private theorem known_lookup_src {ev : env.Environment} {nm : Str}
    {out : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (unpacked : ev.name_map.flat = none) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev nm).eval
      (Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev nm).entry q =
        Result.ok (out, rest)) :
    synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev nm = Result.ok out := by
  rw [Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_body] at run
  rw [synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_def]
  obtain ⟨m, get, run⟩ := body_bind_lift_ok run
  have eq : m = ev.name_map := (Result.ok_injective get).symm
  subst m
  rw [get, bind_ok]
  obtain ⟨_, _, lookup, run⟩ := body_bind_ok run
  rw [mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32
    (fun fm flat => by rw [unpacked] at flat; cases flat) legal lookup, bind_ok]
  exact (body_lift_ok run).1

private theorem synthetic_known_src {ev : env.Environment} {ctx : synthetic.Context}
    {out : nbe.Known} {o : Option InputId} {q rest : Cursor pureSignature}
    (unpacked : ev.name_map.flat = none) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.synthetic.known ev ctx).eval
      (Twin.Body.Kernel.synthetic.known ev ctx).entry q = Result.ok (out, rest)) :
    synthetic.known ev ctx = Result.ok out := by
  rw [Twin.Body.Kernel.synthetic.known.eq_body] at run
  rw [synthetic.known.eq_def]
  by_cases live : ctx.live = true
  · rw [ite_eq_left live, nbe.Known.resolved.eq_def]
    replace run := (body_dite_pos live).symm.trans run
    rw [Twin.Body.Kernel.nbe.Known.resolved.i4227437266.LeapRefinement.Host.Twin.Bodies.L003_7.eq_body] at run
    dsimp only [synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32]
    iterate 14
      obtain ⟨_, _, lookup, run⟩ := body_bind_ok run
      rw [known_lookup_src unpacked legal lookup, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ lookup
      replace legal := allReplies_suffix (pre ▸ legal)
    exact (body_lift_ok run).1
  · rw [ite_eq_right live]
    exact (body_lift_ok ((body_dite_neg live).symm.trans run)).1

theorem nbe.Known.new_unpacked_src {ev : env.Environment} {ctx : synthetic.Context}
    {out : nbe.Known} {o : Option InputId} {q rest : Cursor pureSignature}
    (unpacked : ev.name_map.flat = none) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Known.new ev ctx).eval
      (Twin.Body.Kernel.nbe.Known.new ev ctx).entry q = Result.ok (out, rest)) :
    nbe.Known.new ev ctx = Result.ok out := by
  rw [Twin.Body.Kernel.nbe.Known.new.eq_body] at run
  exact synthetic_known_src unpacked legal run

private def sourceBudget : limits.Budget :=
  { left := core.num.U64.MAX, cancel := ⟨⟨1, false⟩⟩, reached := none }

/-- Replay fresh checker construction with the source budget while preserving the host run’s terms and environment. -/
theorem check.Checker.new_fresh_normalize_budget_src {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {store : nbe.Store} {params : alloc.vec.Vec U32}
    {out : check.Checker} {o : Option InputId} {q rest : Cursor pureSignature}
    (fresh : store.last_scope.2.2.2 = 0#u32)
    (flat : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.check.Checker.new t ev ctx store params).eval
      (Twin.Body.Kernel.check.Checker.new t ev ctx store params).entry q = Result.ok (out, rest)) :
    check.Checker.new t ev ctx store params =
      Result.ok { out with en := { out.en with budget := sourceBudget } } ∧
    out.en.t = t ∧ out.en.env = ev ∧ out.en.s.u = store.u := by
  rw [Twin.Body.Kernel.check.Checker.new.eq_body, Twin.Body.Kernel.check.Checker.with_safety.eq_body] at run
  rw [check.Checker.new.eq_def, check.Checker.with_safety.eq_def]
  obtain ⟨store', create, run⟩ := body_bind_lift_ok run
  have fresh' : store'.last_scope.2.2.2 = 0#u32 := by
    have creation := create
    rw [nbe.Store.new_local_context.eq_def] at creation
    iterate 3 obtain ⟨_, _, creation⟩ := bind_eq_ok creation
    cases Result.ok_injective creation
    exact fresh
  have storeUniverses : store'.u = store.u := by
    rw [nbe.Store.new_local_context.eq_def] at create
    iterate 3 obtain ⟨_, _, create⟩ := bind_eq_ok create
    cases Result.ok_injective create
    rfl
  rw [create, bind_ok]
  obtain ⟨engine, _, engineRun, run⟩ := body_bind_ok run
  obtain ⟨source, terms, environment, universes⟩ :=
    Layered.Check.engine_new_fresh_budget_normalizedP fresh' flat legal engineRun
  rw [source, bind_ok]
  cases Result.ok_injective (body_lift_ok run).1
  exact ⟨rfl, terms, environment, universes.trans storeUniverses⟩

private def withBudget (ck : check.Checker) (budget : limits.Budget) : check.Checker :=
  { ck with en := { ck.en with budget } }

private theorem check_signature_for_budget_of_expected_post {ck : check.Checker} {nm : Str} {u ty : U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (post : check.Checker → Prop)
    (expectedSrc : ∀ {q rest : Cursor pureSignature} {r : core.result.Result U32
        (error_ast.Error error.Diagnostic)} {next : check.Checker},
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.builtins.expected_type ck nm u).eval
        (Twin.Body.Kernel.builtins.expected_type ck nm u).entry q = Result.ok ((r, next), rest) →
      builtins.expected_type (withBudget ck budget) nm u = Result.ok (r, withBudget next budget) ∧
        (∀ e, r = .Ok e → TermStoreWF next.en.t.scope) ∧ post next)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.check_signature ck nm u ty).eval
      (Twin.Body.Kernel.builtins.check_signature ck nm u ty).entry q = Result.ok (out, rest)) :
    builtins.check_signature (withBudget ck budget) nm u ty = Result.ok (out.1, withBudget out.2 budget) ∧
      post out.2 := by
  rw [Twin.Body.Kernel.builtins.check_signature.eq_body] at run
  rw [builtins.check_signature.eq_def]
  obtain ⟨⟨expected, next⟩, _, expectedRun, run⟩ := body_bind_ok run
  obtain ⟨expectedEq, wf, resultPost⟩ := expectedSrc legal expectedRun
  rw [expectedEq, bind_ok]
  cases expected with
  | Err err =>
    cases Result.ok_injective (body_lift_ok run).1
    exact ⟨rfl, resultPost⟩
  | Ok e =>
    obtain ⟨_, pre⟩ := body_prefix _ _ expectedRun
    dsimp only at run ⊢
    obtain ⟨same, _, comparison, run⟩ := body_bind_ok run
    refine ⟨?_, ?_⟩
    · change (Aeneas.Std.bind (next.en.t.same_structure ty e) _) = _
      have arenas := wf e rfl
      rw [term.Terms.same_structure_src arenas.packed arenas.extra arenas.level_args arenas.nats arenas.strs
        (allReplies_suffix (pre ▸ legal)) comparison, bind_ok]
      have applied := congrArg (fun x : Result _ =>
        Aeneas.Std.bind x (fun p => Result.ok (p.1, withBudget p.2 budget))) (body_lift_ok run).1
      by_cases identical : same = true
      · simpa only [ite_eq_left identical, bind_ok] using applied
      · simpa only [ite_eq_right identical, Aeneas.Std.bind_assoc, bind_ok] using applied
    · have finish := (body_lift_ok run).1
      by_cases identical : same = true
      · rw [ite_eq_left identical] at finish
        cases Result.ok_injective finish
        exact resultPost
      · rw [ite_eq_right identical] at finish
        unwind finish
        cases Result.ok_injective finish
        exact resultPost

/-- Replay signature comparison under the budget used by the source checker. -/
theorem check_signature_for_budget_of_expected_src {ck : check.Checker} {nm : Str} {u ty : U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (expectedSrc : ∀ {q rest : Cursor pureSignature} {r : core.result.Result U32
        (error_ast.Error error.Diagnostic)} {next : check.Checker},
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.builtins.expected_type ck nm u).eval
        (Twin.Body.Kernel.builtins.expected_type ck nm u).entry q = Result.ok ((r, next), rest) →
      builtins.expected_type (withBudget ck budget) nm u = Result.ok (r, withBudget next budget) ∧
        (∀ e, r = .Ok e → TermStoreWF next.en.t.scope))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.check_signature ck nm u ty).eval
      (Twin.Body.Kernel.builtins.check_signature ck nm u ty).entry q = Result.ok (out, rest)) :
    builtins.check_signature (withBudget ck budget) nm u ty = Result.ok (out.1, withBudget out.2 budget) :=
  (check_signature_for_budget_of_expected_post (fun _ => True) (fun legal expected =>
    let ⟨equation, wf⟩ := expectedSrc legal expected
    ⟨equation, wf, trivial⟩) legal run).1

theorem term.Terms.Insts.CoreDefaultDefault.default_src {o : Option InputId}
    {out : term.Terms} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default).eval
      (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default).entry q = Result.ok (out, rest)) :
    term.Terms.Insts.CoreDefaultDefault.default = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.eq_body] at run
  rw [term.Terms.Insts.CoreDefaultDefault.default.eq_def]
  obtain ⟨_, storage, run⟩ := body_bind_lift_ok run
  rw [storage, bind_ok]
  obtain ⟨_, _, levelStore, run⟩ := body_bind_ok run
  rw [term.Universes.Insts.CoreDefaultDefault.default_src legal levelStore, bind_ok]
  exact (body_lift_ok run).1

private theorem fresh_default_store {st : nbe.Store}
    (source : nbe.Store.Insts.CoreDefaultDefault.default = Result.ok st) :
    st.last_scope.2.2.2 = 0#u32 := by
  rw [nbe.Store.Insts.CoreDefaultDefault.default.eq_def] at source
  unwind source
  unfold nbe.Store.init at source
  unwind source
  cases Result.ok_injective source
  rfl

private abbrev ReservedVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

set_option maxHeartbeats 4500000 in
/-- Replay validation of an axiom once the canonical signature builder is available. -/
theorem builtins.validate_axiom_of_signature_src {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {row : env.Decl} {out : ReservedVerdict × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (isAxiom : row.kind = .Axiom) (names : ArenaWF ev.names) (unpacked : ev.name_map.flat = none)
    (wf : TermReplayOK t)
    (signatureSrc : ∀ {ck : check.Checker} {nm : Str} {u : U32}
        {out : ReservedVerdict × check.Checker} {q rest : Cursor pureSignature},
      (∃ arity, builtins.reserved_shape nm = Result.ok (some (arity, .Axiom))) →
      TermReplayOK ck.en.t → ck.en.env = ev →
      AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.builtins.check_signature ck nm u row.ty).eval
        (Twin.Body.Kernel.builtins.check_signature ck nm u row.ty).entry q = Result.ok (out, rest) →
      builtins.check_signature (withBudget ck sourceBudget) nm u row.ty =
        Result.ok (out.1, withBudget out.2 sourceBudget))
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.validate t ev ctx row).eval
      (Twin.Body.Kernel.builtins.validate t ev ctx row).entry q = Result.ok (out, rest)) :
    builtins.validate t ev ctx row = Result.ok out := by
  rw [Twin.Body.Kernel.builtins.validate.eq_body] at run
  rw [builtins.validate.eq_def]
  obtain ⟨pool, getNames, run⟩ := body_bind_lift_ok run
  have nameEq : ev.names = pool := Result.ok_injective getNames
  subst pool
  rw [getNames, bind_ok]
  obtain ⟨_, castName, run⟩ := body_bind_lift_ok run
  rw [castName, bind_ok]
  obtain ⟨_, _, inspect, run⟩ := body_bind_ok run
  erw [arena_index_transfer .ArcStr names.base legal inspect, bind_ok]
  obtain ⟨_, pre⟩ := body_prefix _ _ inspect
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨nm, nameRef, run⟩ := body_bind_lift_ok run
  rw [nameRef, bind_ok]
  obtain ⟨_, quotRun, run⟩ := body_bind_lift_ok run
  rw [quotRun, bind_ok]
  obtain ⟨shapeFound, shapeRun, run⟩ := body_bind_lift_ok run
  rw [shapeRun, bind_ok]
  obtain ⟨route, fromShape, run⟩ := body_bind_lift_ok run
  rw [fromShape, bind_ok]
  cases route with
  | inr _ => exact (body_lift_ok run).1
  | inl shape =>
    dsimp only at run ⊢
    by_cases unsafeFlag : row.unsafe_ = true
    · rw [ite_eq_left unsafeFlag]
      exact (body_lift_ok ((body_dite_pos unsafeFlag).symm.trans run)).1
    rw [ite_eq_right unsafeFlag]
    replace run := (body_dite_neg unsafeFlag).symm.trans run
    by_cases partialFlag : row.partial = true
    · rw [ite_eq_left partialFlag]
      exact (body_lift_ok ((body_dite_pos partialFlag).symm.trans run)).1
    rw [ite_eq_right partialFlag]
    replace run := (body_dite_neg partialFlag).symm.trans run
    cases shape with
    | none => exact (body_lift_ok run).1
    | some shape =>
      obtain ⟨arity, kind⟩ := shape
      simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
      by_cases arityMismatch : (row.params.len != arity) = true
      · erw [ite_eq_left arityMismatch]
        exact (body_lift_ok ((body_dite_pos arityMismatch).symm.trans run)).1
      erw [ite_eq_right arityMismatch]
      replace run := (body_dite_neg arityMismatch).symm.trans run
      obtain ⟨step, mid, shapeMatch, run⟩ := body_bind_ok run
      rw [isAxiom] at shapeMatch ⊢
      cases kind <;> dsimp only at shapeMatch ⊢
      all_goals
        obtain ⟨checkedShape, rfl⟩ := body_lift_ok shapeMatch
        erw [checkedShape, bind_ok]
        cases step
      all_goals try exact (body_lift_ok run).1
      all_goals try (
        have impossible := checkedShape
        unwind impossible
        all_goals cases Result.ok_injective impossible)
      have shapeMain : builtins.reserved_shape nm = Result.ok (some (arity, .Axiom)) := by
        have eq : shapeFound = some (arity, .Axiom) := by
          unwind fromShape
          all_goals cases Result.ok_injective fromShape <;> rfl
        exact shapeRun.trans (congrArg Result.ok eq)
      obtain ⟨⟨t', u⟩, _, build, run⟩ := body_bind_ok run
      have ⟨universeSource, levelWF⟩ :
          (if arity = 1#usize then do
            let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) row.params 0#usize
            let (u, t) ← t.level (.Param i)
            Result.ok (t, u)
          else Result.ok (t, 0#u32)) = Result.ok (t', u) ∧ TermReplayOK t' := by
        by_cases one : arity = 1#usize
        · rw [ite_eq_left one]
          have build := (body_dite_pos one).symm.trans build
          obtain ⟨_, read, run⟩ := body_bind_lift_ok build
          erw [read, bind_ok]
          obtain ⟨⟨_, _⟩, _, level, run⟩ := body_bind_ok run
          have ⟨source, post⟩ := TermReplayOK.level_src wf legal level
          rw [source, bind_ok]
          have eq := (body_lift_ok run).1
          refine ⟨eq, ?_⟩
          cases Result.ok_injective eq
          exact post
        · rw [ite_eq_right one]
          have eq := (body_lift_ok ((body_dite_neg one).symm.trans build)).1
          refine ⟨eq, ?_⟩
          cases Result.ok_injective eq
          exact wf
      erw [universeSource, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ build
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨⟨base, spare⟩, _, taken, run⟩ := body_bind_ok run
      obtain ⟨_, _, reset, takeDone⟩ := body_bind_ok taken
      have times := (body_lift_ok takeDone).1
      have takeSource : core.mem.take term.Terms.Insts.CoreDefaultDefault t' =
          Result.ok (base, spare) := by
        unfold core.mem.take
        exact (bind_ok_of (term.Terms.Insts.CoreDefaultDefault.default_src legal reset)).trans times
      refine (bind_ok_of takeSource).trans ?_
      have baseEq : base = t' := (Prod.mk.inj (Result.ok_injective times)).1.symm
      subst base
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, pre⟩ := body_prefix _ _ taken
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨st, _, create, run⟩ := body_bind_ok run
      have store := nbe.Store.Insts.CoreDefaultDefault.default_src legal create
      rw [store, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ create
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨_, copied, run⟩ := body_bind_lift_ok run
      rw [copied, bind_ok]
      obtain ⟨ck, _, mk, run⟩ := body_bind_ok run
      obtain ⟨source, terms, environment, _⟩ :=
        check.Checker.new_fresh_normalize_budget_src (fresh_default_store store)
          (fun fm flat => by change ev.name_map.flat = some fm at flat; rw [unpacked] at flat; cases flat)
          legal mk
      change check.Checker.new t' ev ctx st _ = Result.ok (withBudget ck sourceBudget) at source
      rw [source, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ mk
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨⟨verdict, checked⟩, _, signatureRun, run⟩ := body_bind_ok run
      have answer := signatureSrc ⟨arity, shapeMain⟩ (terms.symm ▸ levelWF) environment legal signatureRun
      rw [answer, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair, check.Checker.into_parts.eq_def, nbe.Engine.into_parts.eq_def, bind_ok]
      have returned := (body_lift_ok run).1
      change Aeneas.Std.bind (checked.into_parts) (fun p => Result.ok (verdict, p.1)) = _ at returned
      rw [check.Checker.into_parts.eq_def, nbe.Engine.into_parts.eq_def, bind_ok] at returned
      exact returned

private theorem push_local_budget {en en' : nbe.Engine} {ty i : U32}
    {value : Option U32} {budget : limits.Budget} (call : en.push_local ty value = Result.ok (i, en')) :
    ({ en with budget } : nbe.Engine).push_local ty value = Result.ok (i, { en' with budget }) := by
  unfold nbe.Engine.push_local at call ⊢
  iterate 3
    obtain ⟨_, pre, call⟩ := bind_eq_ok call
    refine (Leap.Host.Accessors.bind_ok_of pre).trans ?_
  cases Result.ok_injective call
  rfl

theorem checker_local_budget {ck : check.Checker} {ty : U32} {value binder : Option U32}
    {out : U32 × check.Checker} {budget : limits.Budget} (call : ck.local ty value binder = Result.ok out) :
    (withBudget ck budget).local ty value binder = Result.ok (out.1, withBudget out.2 budget) := by
  rw [check.Checker.local.eq_def] at call ⊢
  obtain ⟨⟨_, _⟩, push, call⟩ := bind_eq_ok call
  erw [push_local_budget (budget := budget) push, bind_ok]
  cases binder
  · obtain ⟨⟨_, _⟩, node, call⟩ := bind_eq_ok call
    refine (Leap.Host.Accessors.bind_ok_of node).trans ?_
    cases Result.ok_injective call
    rfl
  · obtain ⟨_, binder, call⟩ := bind_eq_ok call
    refine (Leap.Host.Accessors.bind_ok_of binder).trans ?_
    obtain ⟨⟨_, _⟩, node, call⟩ := bind_eq_ok call
    refine (Leap.Host.Accessors.bind_ok_of node).trans ?_
    cases Result.ok_injective call
    rfl

theorem checker_named_const_budget {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker} {budget : limits.Budget}
    (call : ck.named_const nm us = Result.ok out) :
    (withBudget ck budget).named_const nm us = Result.ok (out.1, withBudget out.2 budget) := by
  rw [check.Checker.named_const.eq_def] at call ⊢
  obtain ⟨resolved, lookup, call⟩ := bind_eq_ok call
  erw [lookup, bind_ok]
  cases resolved with
  | Err err =>
    cases Result.ok_injective call
    rfl
  | Ok resolved =>
    dsimp only at call ⊢
    obtain ⟨row, require, call⟩ := bind_eq_ok call
    erw [require, bind_ok]
    cases row with
    | Err err =>
      cases Result.ok_injective call
      rfl
    | Ok row =>
      dsimp only at call ⊢
      obtain ⟨⟨_, _⟩, constant, call⟩ := bind_eq_ok call
      erw [constant, bind_ok]
      cases Result.ok_injective call
      rfl


private noncomputable def bindLoop0WithBudget := check.Checker.bind_loop0
private noncomputable def bindLoop1WithBudget := check.Checker.bind_loop1

private theorem bind_loop0_budget
    {self ev ctx st ps ls lbs li le lv scope unsafeFlag known str eager native wanted
      depth inDepth limit budget adm whnf trial trials probe aborted failure gadgets lam first last first1 last1 lo} :
    ∀ iter t body out,
      check.Checker.bind_loop0 self iter t ev ctx st ps ls lbs li le lv scope unsafeFlag known str
        eager native wanted depth inDepth limit budget adm whnf trial trials probe aborted failure
        gadgets body lam first last first1 last1 lo = Result.ok out →
      ∀ newBudget, bindLoop0WithBudget (withBudget self newBudget) iter t ev ctx st ps ls lbs li le lv
        scope unsafeFlag known str eager native wanted depth inDepth limit newBudget adm whnf trial trials
        probe aborted failure gadgets body lam first last first1 last1 lo = Result.ok out := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out call newBudget
  rw [bindLoop0WithBudget, check.Checker.bind_loop0.eq_def]
  unwind call
  all_goals
    try have recursive := ih _ _ _ _ call newBudget
    simp only [withBudget, bindLoop0WithBudget, bindLoop1WithBudget,
      nbe.Engine.impl.locals] at *
    simp only [*, bind_ok, Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_assoc,
      Bool.false_eq_true, ↓reduceIte]
  all_goals first | exact call | exact recursive | rfl | simpa only [*] using recursive


private theorem bind_loop1_budget
    {self ev ctx st ps ls lbs li le lv scope unsafeFlag known str eager native wanted
      depth inDepth limit budget adm whnf trial trials probe aborted failure  lam } :
    ∀ iter t body out,
      check.Checker.bind_loop1 self iter t ev ctx st ps ls lbs li le lv scope unsafeFlag known str
        eager native wanted depth inDepth limit budget adm whnf trial trials probe aborted failure
         body lam  = Result.ok out →
      ∀ newBudget, bindLoop1WithBudget (withBudget self newBudget) iter t ev ctx st ps ls lbs li le lv
        scope unsafeFlag known str eager native wanted depth inDepth limit newBudget adm whnf trial trials
        probe aborted failure  body lam  = Result.ok out := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out call newBudget
  rw [bindLoop1WithBudget, check.Checker.bind_loop1.eq_def]
  unwind call
  all_goals
    try have recursive := ih _ _ _ _ call newBudget
    simp only [withBudget, bindLoop0WithBudget, bindLoop1WithBudget,
      nbe.Engine.impl.locals] at *
    simp only [*, bind_ok, Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_assoc,
      Bool.false_eq_true, ↓reduceIte]
  all_goals first | exact call | exact recursive | rfl | simpa only [*] using recursive

private noncomputable def consecutiveLoopWithBudget := check.Checker.consecutive_loop

private theorem consecutive_loop_budget
    {self vars t st ps ls lbs li le lv scope unsafeFlag known str eager native wanted
      depth inDepth limit budget adm whnf trial trials probe aborted failure gadgets} :
    ∀ index out,
      check.Checker.consecutive_loop self vars t st ps ls lbs li le lv scope unsafeFlag known str
        eager native wanted depth inDepth limit budget adm whnf trial trials probe aborted failure
        gadgets index = Result.ok out →
      ∀ newBudget, consecutiveLoopWithBudget (withBudget self newBudget) vars t st ps ls lbs li le lv
        scope unsafeFlag known str eager native wanted depth inDepth limit newBudget adm whnf trial trials
        probe aborted failure gadgets index = Result.ok out := by
  partial_induct check.Checker.consecutive_loop
  intro loop ih index out call newBudget
  rw [consecutiveLoopWithBudget, check.Checker.consecutive_loop.eq_def]
  unwind call
  all_goals
    try have recursive := ih _ _ call newBudget
    simp only [withBudget, consecutiveLoopWithBudget, check.Checker.free] at *
    simp only [*, bind_ok, Bool.false_eq_true, ↓reduceIte]
  all_goals first | exact call | simpa only [*] using recursive

theorem checker_bind_budget {ck : check.Checker} {vars : Slice U32} {body : U32}
    {lam : Bool} {out : U32 × check.Checker} {budget : limits.Budget}
    (call : ck.bind vars body lam = Result.ok out) :
    (withBudget ck budget).bind vars body lam = Result.ok (out.1, withBudget out.2 budget) := by
  rw [check.Checker.bind.eq_def] at call ⊢
  unwind call
  all_goals
    steps_with (fun h => bind_loop0_budget _ _ _ _ h budget)
    steps_with (fun h => bind_loop1_budget _ _ _ _ h budget)
    steps_with (fun h => consecutive_loop_budget _ _ h budget)
    simp only [withBudget, bindLoop0WithBudget, bindLoop1WithBudget, consecutiveLoopWithBudget,
      check.Checker.free, check.Checker.consecutive] at *
    simp only [*, bind_ok, Aeneas.Std.uncurry_apply_pair,
      Bool.false_eq_true, ↓reduceIte]
    cases Result.ok_injective call
    rfl

private theorem str_literal_eq (a b : String) (ha : a.utf8ByteSize ≤ U32.max)
    (hb : b.utf8ByteSize ≤ U32.max) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr b) = Result.ok (decide (a = b)) := by
  change Str.Insts.CoreCmpEq.partialEqInst.eq _ _ = _
  rw [Layered.Check.lawfulEq_str]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using Layered.Check.toStr_eq_iff ha hb

private theorem bodyBindOf {A B : Type} {b : Body pureSignature A} {next : A → Body pureSignature B}
    {q mid rest : Cursor pureSignature} {a : A} {value : B}
    (read : b.eval b.entry q = Result.ok (a, mid))
    (finish : (next a).eval (next a).entry mid = Result.ok (value, rest)) :
    (b.bind next).eval (b.bind next).entry q = Result.ok (value, rest) := by
  apply (Body.bind_eval_ok_iff b next).2
  unfold Leap.Host.bindCore
  rw [read, bind_ok]
  exact finish

private theorem bodyBindAssoc {A B C : Type} {b : Body pureSignature A}
    {next : A → Body pureSignature B} {last : B → Body pureSignature C}
    {q rest : Cursor pureSignature} {value : C}
    (run : ((b.bind next).bind last).eval ((b.bind next).bind last).entry q = Result.ok (value, rest)) :
    (b.bind (fun a => (next a).bind last)).eval
      (b.bind (fun a => (next a).bind last)).entry q = Result.ok (value, rest) := by
  obtain ⟨_, _, step, done⟩ := body_bind_ok run
  obtain ⟨_, _, first, second⟩ := body_bind_ok step
  exact bodyBindOf first (bodyBindOf second done)

private theorem bodyBindFalse {A B : Type} {t : false = true → Body pureSignature A}
    {f : ¬ false = true → Body pureSignature A} {g : A → Body pureSignature B}
    {q rest : Cursor pureSignature} {value : B}
    (run : ((dite (false = true) t f).bind g).eval
      ((dite (false = true) t f).bind g).entry q = Result.ok (value, rest)) :
    ((f Bool.false_ne_true).bind g).eval ((f Bool.false_ne_true).bind g).entry q =
      Result.ok (value, rest) := by
  have taken : dite (false = true) t f = f Bool.false_ne_true := dite_eq_right Bool.false_ne_true
  have eq := congrArg (fun body : Body pureSignature B => body.eval body.entry q)
    (congrArg (fun body : Body pureSignature A => body.bind g) taken)
  exact eq.symm.trans run

set_option hygiene false in
local macro "expectTerm " transfer:term : tactic => `(tactic| (
  obtain ⟨⟨_, afterTerms⟩, _, call, run⟩ := body_bind_ok run
  have ⟨source, next⟩ := ($transfer) pre legal call
  erw [source, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, front⟩ := body_prefix _ _ call
  replace legal := allReplies_suffix (front ▸ legal)
  replace pre := next
))

set_option hygiene false in
local macro "expectLift" : tactic => `(tactic| (
  obtain ⟨value, step, run⟩ := body_bind_lift_ok run
  have sourceStep := step
  try (
    rw [str_literal_eq _ _ (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide)] at step
    simp only [String.reduceEq, decide_true, decide_false] at step
    obtain rfl := Result.ok_injective step)
  erw [sourceStep, bind_ok]

  try simp only [Bool.false_eq_true, ↓reduceIte]
))

open Lean Elab Tactic Meta in
local elab "reuseLiftResult " equation:ident : tactic => withMainContext do
  let current ← getLocalDeclFromUserName equation.getId
  let some (_, lhs, rhs) := current.type.eq? | throwError "expected a lifted source equation"
  for prior in ← getLCtx do
    if prior.fvarId == current.fvarId then continue
    let some (_, earlier, value) := prior.type.eq? | continue
    unless value.isAppOf ``Result.ok do continue
    if value == rhs then continue
    if ← isDefEq lhs earlier then
      let backwards ← mkAppM ``Eq.symm #[current.toExpr]
      let resultEq ← mkAppM ``Eq.trans #[backwards, prior.toExpr]
      let eq ← mkAppM ``Result.ok_injective #[resultEq]
      let (_, goal) ← (← getMainGoal).note `repeatedLift eq
      replaceMainGoal [goal]
      return
  throwError "no earlier result for this source lift"

set_option hygiene false in
local macro "expectRepeatedLift" : tactic => `(tactic| (
  obtain ⟨observed, equation, run⟩ := body_bind_lift_ok run
  reuseLiftResult equation
  subst observed
))

set_option hygiene false in
local macro "expectLiteralEq" : tactic => `(tactic| (
  obtain ⟨value, step, run⟩ := body_bind_lift_ok run
  have source := step
  rw [str_literal_eq _ _ (by rw [U32.max_eq]; decide) (by rw [U32.max_eq]; decide)] at step
  simp only [String.reduceEq, decide_true, decide_false] at step
  obtain rfl := Result.ok_injective step
  try erw [source, bind_ok]
  try simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
))

set_option hygiene false in
local macro "expectKnownLift" : tactic => `(tactic| (
  obtain ⟨value, returned, nextRun⟩ := body_bind_lift_ok run
  guard_hyp value : Sum term.Terms (core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker)
  try dsimp only at returned
  clear run
  have run := nextRun
  clear nextRun
  obtain rfl := Result.ok_injective returned
  try simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
  try dsimp only at run
))

set_option hygiene false in
local macro "expectNamedBudget" : tactic => `(tactic| (
  obtain ⟨⟨verdict, checker⟩, _, call, run⟩ := body_bind_ok run
  have ⟨source, post, environment⟩ := TermReplayOK.named_const_src
    (by exact names) (by exact unpackedNames) (by exact unpackedDecls) (by exact pre) legal call
  have normalized := checker_named_const_budget (budget := budget) source
  erw [normalized, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, front⟩ := body_prefix _ _ call
  replace legal := allReplies_suffix (front ▸ legal)
  replace pre := post
  have names := environment.symm ▸ names
  have unpackedNames := environment.symm ▸ unpackedNames
  have unpackedDecls := environment.symm ▸ unpackedDecls
  cases verdict <;> try dsimp only at run ⊢
))

private theorem bodyBindTrue {A B : Type} {t : true = true → Body pureSignature A}
    {f : ¬ true = true → Body pureSignature A} {g : A → Body pureSignature B}
    {q rest : Cursor pureSignature} {value : B}
    (run : ((dite (true = true) t f).bind g).eval
      ((dite (true = true) t f).bind g).entry q = Result.ok (value, rest)) :
    ((t rfl).bind g).eval ((t rfl).bind g).entry q =
      Result.ok (value, rest) := by
  have taken : dite (true = true) t f = t rfl := dite_eq_left rfl
  have eq := congrArg (fun body : Body pureSignature B => body.eval body.entry q)
    (congrArg (fun body : Body pureSignature A => body.bind g) taken)
  exact eq.symm.trans run

private abbrev AbstractReplay (owner : Option InputId) :=
  ∀ {a : term.Terms} {body var depth : U32} {out : U32 × term.Terms}
      {q rest : Cursor pureSignature}, TermReplayOK a →
    AllReplies (LegalReply pureSessionProgram.closures owner) q →
    (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).eval
      (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).entry q = Result.ok (out, rest) →
    a.abstract_free body var depth = Result.ok out ∧ TermReplayOK out.2

set_option hygiene false in
local macro "expectCheckerWrite " transfer:term:max " with " normalize:term : tactic => `(tactic| (
  obtain ⟨⟨_, checker⟩, _, call, run⟩ := body_bind_ok run
  have ⟨source, post, environment⟩ := ($transfer) (by exact pre) legal call
  have normalized := $normalize (budget := budget) source
  erw [normalized, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, front⟩ := body_prefix _ _ call
  replace legal := allReplies_suffix (front ▸ legal)
  replace pre := post
  have names := environment.symm ▸ names
  have unpackedNames := environment.symm ▸ unpackedNames
  have unpackedDecls := environment.symm ▸ unpackedDecls
))

open Lean Elab Tactic Meta in
local elab "expectAssoc " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, _) := (← instantiateMVars decl.type).eq? | throwError "expected a run"
  unless lhs.isAppOf ``Body.eval do throwError "expected a body evaluation"
  let body := (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData
  unless body.isAppOf ``Body.bind do throwError "expected a bound body"
  let first := (body.getArg! (body.getAppNumArgs - 2)).consumeMData
  unless first.isAppOf ``Body.bind do throwError "expected two binds"
  evalTactic (← `(tactic| replace $h := bodyBindAssoc $h))

set_option hygiene false in
local macro "replayExpected" : tactic => `(tactic| (
  dsimp only at run ⊢
  expectTerm TermReplayOK.succ_src
  iterate 3 expectTerm TermReplayOK.node_src
  repeat' first
    | (obtain ⟨finish, _⟩ := body_lift_ok run
       obtain rfl := Result.ok_injective finish
       exact ⟨rfl, pre⟩)
    | expectCheckerWrite TermReplayOK.local_src with checker_local_budget
    | expectCheckerWrite (TermReplayOK.bind_of_abstract_src close) with checker_bind_budget
    | expectTerm TermReplayOK.apps_src
    | expectTerm TermReplayOK.app_src
    | expectNamedBudget
    | expectKnownLift
    | expectLiteralEq
    | expectLift
    | expectRepeatedLift
    | expectAssoc run
    | replace run := bodyBindFalse run
    | replace run := bodyBindTrue run
    | (replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
       try simp only [Bool.false_eq_true, ↓reduceIte])
    | (replace run := (body_dite_pos (show true = true from rfl)).symm.trans run
       try simp only [↓reduceIte])
    | dsimp only at run ⊢
    | simp only [Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
))

set_option maxHeartbeats 4000000 in
set_option pp.maxSteps 500 in
private theorem expected_reserved_axiom_src {ck : check.Checker} {nm : Str} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (isAxiom : ∃ arity, builtins.reserved_shape nm = Result.ok (some (arity, .Axiom)))
    (close : AbstractReplay o)
    (names : ArenaWF ck.en.env.names) (unpackedNames : ck.en.env.name_map.flat = none)
    (unpackedDecls : ck.en.env.decls.flat = none)
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck nm u).eval
      (Twin.Body.Kernel.builtins.expected_type ck nm u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) nm u =
      Result.ok (out.1, withBudget out.2 budget) ∧ TermReplayOK out.2.en.t := by
  obtain ⟨_, shape⟩ := isAxiom
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  rw [builtins.expected_type.eq_def]
  rcases Layered.Check.reserved_shape_axiom_name shape with rfl | rfl | rfl | rfl
  all_goals replayExpected

/-- Replay the canonical expected-type construction for an axiom over an unpacked store. -/
theorem builtins.validate_axiom_unpacked_src {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {row : env.Decl} {out : Verdict × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (isAxiom : row.kind = .Axiom) (names : ArenaWF ev.names) (unpackedNames : ev.name_map.flat = none)
    (unpackedDecls : ev.decls.flat = none) (pre : TermReplayOK t)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.builtins.validate t ev ctx row).eval
      (Twin.Body.Kernel.builtins.validate t ev ctx row).entry q = Result.ok (out, rest)) :
    builtins.validate t ev ctx row = Result.ok out := by
  refine builtins.validate_axiom_of_signature_src isAxiom names unpackedNames pre ?_ legal run
  intro ck nm u out q rest shape wf sameEnv legal signature
  refine check_signature_for_budget_of_expected_src (budget := sourceBudget) ?_ legal signature
  intro q rest r next legal expected
  have ⟨eq, post⟩ := expected_reserved_axiom_src (budget := sourceBudget) shape TermReplayOK.abstract_free_src
    (sameEnv.symm ▸ names) (sameEnv.symm ▸ unpackedNames) (sameEnv.symm ▸ unpackedDecls) wf legal expected
  exact ⟨eq, fun _ _ => post.phys.store.terms.store⟩


section MappedInductiveSignature

open Layered.Stateful.EvalPollSim
open Layered.Check (TermsPrefix)
open Leap.Refinement.Levels (LevelArenaWF)

private theorem universes_step_prefix {t t' : term.Terms}
    (scope : t'.scope = t.scope) (old : ArenaWF t.u.levels) (next : ArenaWF t'.u.levels)
    (growth : ArenaExtends t.u.levels t'.u.levels) : TermsPrefix t t' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Layered.Check.arenaVals_prefix_of_extends old next growth⟩ <;>
    rw [scope]

private theorem expected_succ_flat_src {ck : check.Checker} {out : U32 × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).eval
      (Twin.Body.Kernel.term.Terms.succ ck.en.t 0#u32).entry q = Result.ok (out, rest)) :
    ck.en.t.succ 0#u32 = Result.ok out ∧ EvalTransferWF { ck.en with t := out.2 } ∧
      EngineStepFrame ck.en { ck.en with t := out.2 } := by
  rw [Twin.Body.Kernel.term.Terms.succ.eq_body] at run
  rw [term.Terms.succ.eq_def]
  obtain ⟨⟨_, _⟩, _, succ, run⟩ := body_bind_ok run
  have source := term.Universes.succ_src pre.termLevelsWF pre.termLevelMapFlat legal succ
  rw [source, bind_ok]
  cases Result.ok_injective (body_lift_ok run).1
  have levelCall : term.Universes.level ck.en.t.u (.Succ 0#u32) = _ := source
  obtain ⟨nextLevels, growth, _⟩ := Layered.Nbe.universes_level_spec levels levelCall
  have flat := Layered.Nbe.universes_level_uFlat pre.termLevelMapFlat levelCall
  exact ⟨rfl, { pre with termLevelsWF := nextLevels.mem, termLevelMapFlat := flat },
    rfl, rfl, universes_step_prefix rfl levels.mem nextLevels.mem growth⟩

private theorem named_const_eval_wf {ck : check.Checker}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (pre : EvalTransferWF ck.en) (next : TermsFlatWF out.2.en.t)
    (levels : out.2.en.t.u = ck.en.t.u) (frame : EngineStepFrame ck.en out.2.en)
    (store : out.2.en.s = ck.en.s) : EvalTransferWF out.2.en :=
  ⟨next.storeWF, next.levelsWF, levels ▸ pre.termLevelMapFlat, next.hints.heads, next.hints.previous,
    frame.1.symm ▸ pre.namesWF, frame.1.symm ▸ pre.declsFlat, frame.1.symm ▸ pre.nameMapFlat,
    store.symm ▸ pre.storeLevelsWF, store.symm ▸ pre.storeLevelMapFlat⟩

private theorem expected_app_flat_src {t : term.Terms} {f a : U32} {out : U32 × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature} (pre : TermsFlatWF t)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.app t f a).eval
      (Twin.Body.Kernel.term.Terms.app t f a).entry q = Result.ok (out, rest)) :
    t.app f a = Result.ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  exact term_node_flat_src pre legal run

private theorem expected_term_step {en : nbe.Engine} {t : term.Terms}
    (pre : EvalTransferWF en) (post : TermsFlatWF t) (universes : t.u = en.t.u)
    (growth : TermsPrefix en.t t) :
    EvalTransferWF { en with t } ∧ EngineStepFrame en { en with t } :=
  ⟨pre.withTerms post universes, rfl, rfl, growth⟩

open Lean Elab Tactic in
local elab "strictReplay " steps:tacticSeq : tactic =>
  withoutRecover (evalTactic steps)

set_option hygiene false in
local macro "expectMappedTerm " transfer:term : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, call, run⟩ := body_bind_ok run
  have ⟨source, post, universes, hPrefix⟩ := ($transfer) (TermsFlatWF.of_evalTransferWF pre) legal call
  erw [source, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair]
  try dsimp only
  obtain ⟨_, front⟩ := body_prefix _ _ call
  replace legal := allReplies_suffix (front ▸ legal)
  have ⟨next, stepFrame⟩ := expected_term_step pre post universes hPrefix
  replace frame := EngineStepFrame.trans frame stepFrame
  replace pre := next
))

set_option hygiene false in
local macro "expectMappedChecker " transfer:term:max " with " normalize:term : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, call, run⟩ := body_bind_ok run
  obtain ⟨_, front, consumedLegal, consumed⟩ := eval_to_consumed _ legal call
  have ⟨source, next, stepFrame⟩ := ($transfer) (by exact pre) consumedLegal consumed
  have normalized := $normalize (budget := budget) source
  erw [normalized, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair]
  replace legal := allReplies_suffix (front ▸ legal)
  replace frame := EngineStepFrame.trans frame stepFrame
  replace pre := next
))

private theorem expected_named_const_flat_src {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (pre : EvalTransferWF ck.en) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.named_const ck nm us).eval
      (Twin.Body.Kernel.check.Checker.named_const ck nm us).entry q = Result.ok (out, rest)) :
    (withBudget ck budget).named_const nm us = Result.ok (out.1, withBudget out.2 budget) ∧
      EvalTransferWF out.2.en ∧ EngineStepFrame ck.en out.2.en := by
  obtain ⟨source, post, universes, frame, store⟩ := check.Checker.named_const_flat_src
    pre.namesWF pre.nameMapFlat pre.declsFlat pre.storeWF pre.termLevelsWF pre.hintHeadsFlat
    pre.hintPrevFlat legal run
  exact ⟨checker_named_const_budget source,
    named_const_eval_wf (ck := ck) (out := out) pre post universes frame store, frame⟩

set_option hygiene false in
local macro "finishMappedNamed" : tactic => `(tactic| (
  have ⟨source, next, stepFrame⟩ := expected_named_const_flat_src (budget := budget)
    (by exact pre) legal run
  exact ⟨source, next, EngineStepFrame.trans frame stepFrame⟩
))

set_option hygiene false in
local macro "expectMappedNamed" : tactic => `(tactic| (
  obtain ⟨⟨verdict, _⟩, _, call, run⟩ := body_bind_ok run
  have ⟨normalized, next, stepFrame⟩ := expected_named_const_flat_src (budget := budget)
    (by exact pre) legal call
  erw [normalized, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, front⟩ := body_prefix _ _ call
  replace legal := allReplies_suffix (front ▸ legal)
  replace frame := EngineStepFrame.trans frame stepFrame
  replace pre := next
  cases verdict <;> try dsimp only at run ⊢
))

/-- The reserved type-former and constructor names recognized by `builtins.reserved_shape`. -/
def builtins.ReservedInductiveName (nm : Str) : Prop :=
  nm ∈ (["False", "True", "True.intro", "Eq", "Eq.refl", "Nat", "Nat.zero", "Nat.succ",
    "Bool", "Bool.false", "Bool.true", "Nonempty", "Nonempty.intro", "Iff", "Iff.intro"].map toStr)

instance (nm : Str) : Decidable (builtins.ReservedInductiveName nm) := by
  unfold builtins.ReservedInductiveName
  infer_instance

set_option maxHeartbeats 14000000 in
set_option pp.maxSteps 500 in
/-- Replay the expected type of a reserved former or constructor on a mapped store. -/
theorem builtins.expected_type_inductive_flat_src {ck : check.Checker} {nm : Str} {u : U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature} {budget : limits.Budget}
    (shape : builtins.ReservedInductiveName nm)
    (pre : EvalTransferWF ck.en) (levels : LevelArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.expected_type ck nm u).eval
      (Twin.Body.Kernel.builtins.expected_type ck nm u).entry q = Result.ok (out, rest)) :
    builtins.expected_type (withBudget ck budget) nm u =
      Result.ok (out.1, withBudget out.2 budget) ∧ EvalTransferWF out.2.en ∧
      EngineStepFrame ck.en out.2.en := by
  rw [Twin.Body.Kernel.builtins.expected_type.eq_body] at run
  rw [builtins.expected_type.eq_def]
  dsimp only at run ⊢
  obtain ⟨⟨_, _⟩, _, succ, run⟩ := body_bind_ok run
  obtain ⟨source, next, frame⟩ := expected_succ_flat_src pre levels legal succ
  erw [source, bind_ok]
  try simp only [Aeneas.Std.uncurry_apply_pair]
  try dsimp only
  obtain ⟨_, front⟩ := body_prefix _ _ succ
  replace legal := allReplies_suffix (front ▸ legal)
  replace pre := next
  iterate 3 expectMappedTerm term_node_flat_src
  simp only [builtins.ReservedInductiveName, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at shape
  rcases shape with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    strictReplay
      repeat' first
        | (obtain ⟨finish, _⟩ := body_lift_ok run
           obtain rfl := Result.ok_injective finish
           exact ⟨rfl, pre, frame⟩)
        | expectMappedChecker checker_local_transfer with checker_local_budget
        | expectMappedChecker checker_bind_transfer with checker_bind_budget
        | expectMappedTerm terms_apps_flat_src
        | expectMappedTerm expected_app_flat_src
        | finishMappedNamed
        | expectMappedNamed
        | expectKnownLift
        | expectLiteralEq
        | expectLift
        | expectAssoc run
        | replace run := bodyBindFalse run
        | replace run := bodyBindTrue run
        | (replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
           try simp only [Bool.false_eq_true, ↓reduceIte])
        | (replace run := (body_dite_pos (show true = true from rfl)).symm.trans run
           try simp only [↓reduceIte])
        | dsimp only at run ⊢
        | simp only [Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.uncurry_apply_pair,
            Bool.false_eq_true, ↓reduceIte]


private theorem reserved_inductive_name_of_shape {nm : Str} {arity : Usize} {shape : builtins.Shape}
    (call : builtins.reserved_shape nm = Result.ok (some (arity, shape)))
    (inductiveShape : shape ≠ .Axiom) : builtins.ReservedInductiveName nm := by
  have nameEq := fun {n : Str} (eq : Str.Insts.CoreCmpPartialEqStr.eq nm n = Result.ok true) => by
    change Str.Insts.CoreCmpEq.partialEqInst.eq nm n = Result.ok true at eq
    rw [Layered.Check.lawfulEq_str] at eq
    exact of_decide_eq_true (Result.ok_injective eq)
  unfold builtins.reserved_shape at call
  simp only [builtins.ReservedInductiveName, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  iterate 15 (
    obtain ⟨same, eq, call⟩ := bind_eq_ok call
    cases same
    swap
    · first | exact Or.inl (nameEq eq) | exact nameEq eq
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    try right)
  iterate 4 (
    obtain ⟨same, _, call⟩ := bind_eq_ok call
    cases same
    swap
    · simp only [↓reduceIte] at call
      exact (inductiveShape (Prod.mk.inj (Option.some.inj (Result.ok_injective call))).2.symm).elim
    simp only [Bool.false_eq_true, ↓reduceIte] at call)
  cases Result.ok_injective call

private theorem expected_parameter_flat_src {t : term.Terms} {node : level_ast.Univ}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (levels : LevelArenaWF t.u.levels) (levelMap : Layered.Nbe.LevelMapFlatOK t.u)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.level t node).eval
      (Twin.Body.Kernel.term.Terms.level t node).entry q = Result.ok (out, rest)) :
    t.level node = Result.ok out ∧ out.2.scope = t.scope ∧
      LevelArenaWF out.2.u.levels ∧ Layered.Nbe.LevelMapFlatOK out.2.u := by
  rw [Twin.Body.Kernel.term.Terms.level.eq_body] at run
  rw [term.Terms.level.eq_def]
  obtain ⟨⟨_, _⟩, _, level, run⟩ := body_bind_ok run
  have source := term.Universes.level_src levels.mem levelMap legal level
  rw [source, bind_ok]
  cases Result.ok_injective (body_lift_ok run).1
  exact ⟨rfl, rfl, (Layered.Nbe.universes_level_spec levels source).1,
    Layered.Nbe.universes_level_uFlat levelMap source⟩

open Lean Elab Tactic Meta in
local elab "guardShapeBind " run:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName run.getId
  let some (_, lhs, _) := (← instantiateMVars decl.type).eq? | throwError "expected a run"
  unless lhs.isAppOf ``Body.eval do throwError "expected a body evaluation"
  let body := (lhs.getArg! (lhs.getAppNumArgs - 3)).consumeMData
  unless body.isAppOf ``Body.bind do throwError "expected a bound body"

set_option hygiene false in
local macro "expectPackageShape" : tactic => `(tactic| (
  strictReplay
    repeat' first
      | exact (body_lift_ok run).1
      | (guardShapeBind run
         obtain ⟨_, _, ctors, run⟩ := body_bind_ok run
         rw [builtins.ctors_match_src names legal ctors, bind_ok]
         obtain ⟨_, front⟩ := body_prefix _ _ ctors
         replace legal := allReplies_suffix (front ▸ legal))
      | (guardShapeBind run
         obtain ⟨_, _, readName, run⟩ := body_bind_ok run
         erw [arena_index_transfer .ArcStr names.base legal readName, bind_ok]
         obtain ⟨_, front⟩ := body_prefix _ _ readName
         replace legal := allReplies_suffix (front ▸ legal))
      | (guardShapeBind run
         obtain ⟨pool, lifted, run⟩ := body_bind_lift_ok run
         have eq : ev.names = pool := Result.ok_injective lifted
         subst pool
         simp only [env.Environment.impl.names, bind_ok])
      | (guardShapeBind run
         obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
         erw [lifted, bind_ok])
      | (split
         all_goals first
           | replace run := (body_dite_pos (by assumption)).symm.trans run
           | replace run := (body_dite_neg (by assumption)).symm.trans run)
      | dsimp only at run ⊢
))

private theorem validation_bind_post {α β : Type} {x : Result α} {y : α}
    {f : α → Result β} {out : β} {P : Prop}
    (first : x = .ok y) (next : f y = .ok out ∧ P) : (Aeneas.Std.bind x f) = .ok out ∧ P := by
  rw [first, bind_ok]
  exact next

set_option maxHeartbeats 8000000 in
-- Replay each reserved shape and track the backing of the returned universe map.
set_option pp.maxSteps 500 in
/-- Replay mapped validation and keep the backing of the universe map for the next declaration. -/
theorem builtins.validate_inductive_flat_run {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {row : env.Decl} {out : ReservedVerdict × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (kind : row.kind ≠ .Axiom)
    (names : ArenaWF ev.names) (nameMap : NameMapFlatOK ev)
    (declMap : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (terms : TermStoreWF t.scope) (levels : LevelArenaWF t.u.levels)
    (levelMap : Layered.Nbe.LevelMapFlatOK t.u)
    (hints : HintBasesFlatOK t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.validate t ev ctx row).eval
      (Twin.Body.Kernel.builtins.validate t ev ctx row).entry q = Result.ok (out, rest)) :
    builtins.validate t ev ctx row = Result.ok out ∧ Layered.Nbe.LevelMapFlatOK out.2.u := by
  rw [Twin.Body.Kernel.builtins.validate.eq_body] at run
  rw [builtins.validate.eq_def]
  obtain ⟨pool, getNames, run⟩ := body_bind_lift_ok run
  have nameEq : ev.names = pool := Result.ok_injective getNames
  subst pool
  rw [getNames, bind_ok]
  obtain ⟨_, castName, run⟩ := body_bind_lift_ok run
  rw [castName, bind_ok]
  obtain ⟨_, _, inspect, run⟩ := body_bind_ok run
  erw [arena_index_transfer .ArcStr names.base legal inspect, bind_ok]
  obtain ⟨_, front⟩ := body_prefix _ _ inspect
  replace legal := allReplies_suffix (front ▸ legal)
  obtain ⟨nm, nameRef, run⟩ := body_bind_lift_ok run
  rw [nameRef, bind_ok]
  obtain ⟨_, quotientRun, run⟩ := body_bind_lift_ok run
  rw [quotientRun, bind_ok]
  obtain ⟨shapeFound, shapeRun, run⟩ := body_bind_lift_ok run
  rw [shapeRun, bind_ok]
  obtain ⟨route, fromShape, run⟩ := body_bind_lift_ok run
  rw [fromShape, bind_ok]
  cases route with
  | inr fallback =>
    have returned := (body_lift_ok run).1
    refine ⟨returned, ?_⟩
    cases Result.ok_injective returned
    unwind fromShape
    all_goals cases Result.ok_injective fromShape <;> exact levelMap
  | inl shape =>
    dsimp only at run ⊢
    by_cases unsafeFlag : row.unsafe_ = true
    · rw [ite_eq_left unsafeFlag]
      have returned := (body_lift_ok ((body_dite_pos unsafeFlag).symm.trans run)).1
      refine ⟨returned, ?_⟩
      unwind returned
      cases Result.ok_injective returned
      exact levelMap
    rw [ite_eq_right unsafeFlag]
    replace run := (body_dite_neg unsafeFlag).symm.trans run
    by_cases partialFlag : row.partial = true
    · rw [ite_eq_left partialFlag]
      have returned := (body_lift_ok ((body_dite_pos partialFlag).symm.trans run)).1
      refine ⟨returned, ?_⟩
      unwind returned
      cases Result.ok_injective returned
      exact levelMap
    rw [ite_eq_right partialFlag]
    replace run := (body_dite_neg partialFlag).symm.trans run
    cases shape with
    | none =>
      have returned := (body_lift_ok run).1
      refine ⟨returned, ?_⟩
      unwind returned
      all_goals
        cases Result.ok_injective returned
        all_goals exact levelMap
    | some shape =>
      obtain ⟨arity, shape⟩ := shape
      simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
      by_cases arityMismatch : (row.params.len != arity) = true
      · erw [ite_eq_left arityMismatch]
        have returned := (body_lift_ok ((body_dite_pos arityMismatch).symm.trans run)).1
        refine ⟨returned, ?_⟩
        unwind returned
        cases Result.ok_injective returned
        exact levelMap
      erw [ite_eq_right arityMismatch]
      replace run := (body_dite_neg arityMismatch).symm.trans run
      obtain ⟨step, _, shapeMatch, run⟩ := body_bind_ok run
      suffices shapeSource : _ = Result.ok step by
        refine validation_bind_post shapeSource ?_
        obtain ⟨_, front⟩ := body_prefix _ _ shapeMatch
        replace legal := allReplies_suffix (front ▸ legal)
        cases step with
        | inr fallback =>
          have returned := (body_lift_ok run).1
          refine ⟨returned, ?_⟩
          cases Result.ok_injective returned
          cases shape <;> cases hKind : row.kind <;> dsimp only at shapeSource
          all_goals
            unwind shapeSource
            all_goals
              cases Result.ok_injective shapeSource
              all_goals exact levelMap
        | inl _ =>
          have nonAxiom : shape ≠ .Axiom := by
            intro h
            subst shape
            cases hKind : row.kind
            all_goals try (exact kind hKind)
            all_goals
              unwind shapeSource
              cases Result.ok_injective shapeSource
          have shapeMain : builtins.ReservedInductiveName nm := by
            refine reserved_inductive_name_of_shape (shape := shape) (arity := arity) ?_ nonAxiom
            have eq : shapeFound = some (arity, shape) := by
              unwind fromShape
              all_goals cases Result.ok_injective fromShape <;> rfl
            exact shapeRun.trans (congrArg Result.ok eq)
          obtain ⟨⟨t', u⟩, _, build, run⟩ := body_bind_ok run
          have ⟨universeSource, scope, nextLevels, nextMap⟩ :
              (if arity = 1#usize then do
                let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) row.params 0#usize
                let (u, t) ← t.level (.Param i)
                Result.ok (t, u)
              else Result.ok (t, 0#u32)) = Result.ok (t', u) ∧ t'.scope = t.scope ∧
                LevelArenaWF t'.u.levels ∧ Layered.Nbe.LevelMapFlatOK t'.u := by
            by_cases one : arity = 1#usize
            · rw [ite_eq_left one]
              have build := (body_dite_pos one).symm.trans build
              obtain ⟨_, read, run⟩ := body_bind_lift_ok build
              erw [read, bind_ok]
              obtain ⟨⟨_, _⟩, _, level, run⟩ := body_bind_ok run
              have ⟨source, scope, nextLevels, nextMap⟩ := expected_parameter_flat_src levels levelMap legal level
              rw [source, bind_ok]
              have eq := (body_lift_ok run).1
              cases Result.ok_injective eq
              exact ⟨rfl, scope, nextLevels, nextMap⟩
            · rw [ite_eq_right one]
              have eq := (body_lift_ok ((body_dite_neg one).symm.trans build)).1
              cases Result.ok_injective eq
              exact ⟨rfl, rfl, levels, levelMap⟩
          erw [universeSource, bind_ok]
          obtain ⟨_, front⟩ := body_prefix _ _ build
          replace legal := allReplies_suffix (front ▸ legal)
          obtain ⟨⟨base, spare⟩, _, taken, run⟩ := body_bind_ok run
          obtain ⟨_, _, reset, takeDone⟩ := body_bind_ok taken
          have times := (body_lift_ok takeDone).1
          have takeSource : core.mem.take term.Terms.Insts.CoreDefaultDefault t' =
              Result.ok (base, spare) := by
            unfold core.mem.take
            exact (bind_ok_of (term.Terms.Insts.CoreDefaultDefault.default_src legal reset)).trans times
          refine validation_bind_post takeSource ?_
          have baseEq : base = t' := (Prod.mk.inj (Result.ok_injective times)).1.symm
          subst base
          simp only [Aeneas.Std.uncurry_apply_pair]
          obtain ⟨_, front⟩ := body_prefix _ _ taken
          replace legal := allReplies_suffix (front ▸ legal)
          obtain ⟨st, _, create, run⟩ := body_bind_ok run
          have store := nbe.Store.Insts.CoreDefaultDefault.default_src legal create
          rw [store, bind_ok]
          obtain ⟨_, front⟩ := body_prefix _ _ create
          replace legal := allReplies_suffix (front ▸ legal)
          obtain ⟨_, copied, run⟩ := body_bind_lift_ok run
          rw [copied, bind_ok]
          obtain ⟨ck, _, mk, run⟩ := body_bind_ok run
          obtain ⟨source, initialTerms, initialEnv, initialUniverses⟩ :=
            check.Checker.new_fresh_normalize_budget_src (fresh_default_store store) nameMap legal mk
          change check.Checker.new t' ev ctx st _ = Result.ok (withBudget ck sourceBudget) at source
          rw [source, bind_ok]
          obtain ⟨_, front⟩ := body_prefix _ _ mk
          replace legal := allReplies_suffix (front ▸ legal)
          obtain ⟨⟨verdict, checked⟩, _, signatureRun, run⟩ := body_bind_ok run
          have storeScope := congrArg term.Terms.scope initialTerms |>.trans scope
          have hints' : HintBasesFlatOK ck.en.t.scope.hints := by rw [storeScope]; exact hints
          have wf : EvalTransferWF ck.en :=
            ⟨storeScope.symm ▸ terms, initialTerms.symm ▸ nextLevels.mem, initialTerms.symm ▸ nextMap,
              hints'.heads, hints'.previous, initialEnv.symm ▸ names, initialEnv.symm ▸ declMap,
              initialEnv.symm ▸ nameMap, initialUniverses.symm ▸ (Layered.Nbe.Physical.store_default_levels store).mem,
              initialUniverses.symm ▸ (Layered.Nbe.store_default_spec store).1.clearable.uFlat⟩
          obtain ⟨signature, checkedMap⟩ :=
            check_signature_for_budget_of_expected_post (budget := sourceBudget)
              (fun next => Layered.Nbe.LevelMapFlatOK next.en.t.u) (fun legal expected => by
              obtain ⟨eq, post, _⟩ := builtins.expected_type_inductive_flat_src
                (budget := sourceBudget) shapeMain wf (initialTerms.symm ▸ nextLevels) legal expected
              exact ⟨eq, fun _ _ => post.storeWF, post.termLevelMapFlat⟩) legal signatureRun
          rw [signature, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair, check.Checker.into_parts.eq_def, nbe.Engine.into_parts.eq_def, bind_ok]
          have returned := (body_lift_ok run).1
          change Aeneas.Std.bind (checked.into_parts) (fun p => Result.ok (verdict, p.1)) = _ at returned
          rw [check.Checker.into_parts.eq_def, nbe.Engine.into_parts.eq_def, bind_ok] at returned
          refine ⟨returned, ?_⟩
          cases Result.ok_injective returned
          exact checkedMap

      clear run
      revert shapeMatch
      cases shape <;> cases hKind : row.kind <;> intro run <;> dsimp only at run ⊢
      all_goals first | exact (kind hKind).elim | expectPackageShape

/-- Replay validation of a non-axiom row with guarded reads of the mapped store. -/
theorem builtins.validate_inductive_flat_src {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {row : env.Decl} {out : ReservedVerdict × term.Terms}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (kind : row.kind ≠ .Axiom)
    (names : ArenaWF ev.names) (nameMap : NameMapFlatOK ev)
    (declMap : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (terms : TermStoreWF t.scope) (levels : LevelArenaWF t.u.levels)
    (levelMap : Layered.Nbe.LevelMapFlatOK t.u)
    (hints : HintBasesFlatOK t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.builtins.validate t ev ctx row).eval
      (Twin.Body.Kernel.builtins.validate t ev ctx row).entry q = Result.ok (out, rest)) :
    builtins.validate t ev ctx row = Result.ok out :=
  (builtins.validate_inductive_flat_run kind names nameMap declMap terms levels levelMap hints legal run).1

end MappedInductiveSignature

end Leap.Host.Transfer
