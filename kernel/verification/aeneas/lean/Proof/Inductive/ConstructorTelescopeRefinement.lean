import Proof.Inductive.CheckedExtractionCount
import Proof.Inductive.CheckerSort

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Every successful constructor callback supplies a parameter or a newly allocated field; it never stops on a Π. -/
theorem constructor_callback_supplies {next before position domain value after closure back}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut
      next (before, position, domain) = ok (.Ok value, after, closure, back)) : value.isSome = true := by
  unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut at call
  rcases next with ⟨np, params, result, inds, levels, names, flag⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  repeat' dependency_step call
  all_goals first | (cases Result.ok_injective call; rfl) | cases Result.ok_injective call

/-- Accepted constructor callbacks retain either the parameter's inference and positive comparison, or the field's sort check, accepted universe guard, positivity check and actual local allocation. Structural guards retain each intervening checker state. -/
private theorem constructor_callback_raw_calls {np params result inds levels names flag before count domain handle after closure back}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, result, inds, levels, names, flag) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back)) :
    (∃ parameter type inferred compared,
      Slice.index_usize params count = ok parameter ∧
      check.Checker.infer before parameter false = ok inferred ∧ inferred.1 = .Ok type ∧
      check.Checker.defeq inferred.2 domain type = ok compared ∧ compared.1 = .Ok true ∧
      after = compared.2 ∧ handle = parameter ∧ count.val < np.val) ∨
    (∃ level sorted positive success,
      check.Checker.infer_sort before domain false = ok sorted ∧ sorted.1 = .Ok level ∧
      (universe.Terms.level_eq sorted.2.en.t result 0#u32 = ok true ∨
        universe.Terms.level_le sorted.2.en.t level result = ok true) ∧
      inductive.positive sorted.2 domain inds params levels = ok positive ∧ positive.1 = .Ok success ∧
      check.Checker.local positive.2 domain none = ok (handle, after)) := by
  unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut at call
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  repeat' dependency_step call
  all_goals cases Result.ok_injective call
  all_goals simp_all only
  all_goals first
    | exact .inl ⟨_, _, _, _, by first | assumption | rfl, by first | assumption | rfl, by first | assumption | rfl, by first | assumption | rfl, by first | assumption | rfl, rfl, rfl, by scalar_tac⟩
    | exact .inr ⟨_, _, _, _, by first | assumption | rfl, by first | assumption | rfl,
        by first | exact .inl (by assumption) | exact .inr (by assumption),
        by first | assumption | rfl, by first | assumption | rfl, by first | assumption | rfl⟩

/-- An accepted constructor callback exposes the exact successful checking and allocation calls used by its two branches. -/
theorem constructor_callback_calls {np params result inds levels names flag before count domain handle after closure back}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, result, inds, levels, names, flag) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back)) :
    (∃ parameter type inferred,
      Slice.index_usize params count = ok parameter ∧
      check.Checker.infer before parameter false = ok (.Ok type, inferred) ∧
      check.Checker.defeq inferred domain type = ok (.Ok true, after) ∧ handle = parameter) ∨
    (∃ level sorted positive,
      check.Checker.infer_sort before domain false = ok (.Ok level, sorted) ∧
      (universe.Terms.level_eq sorted.en.t result 0#u32 = ok true ∨
        universe.Terms.level_le sorted.en.t level result = ok true) ∧
      inductive.positive sorted domain inds params levels = ok (.Ok (), positive) ∧
      check.Checker.local positive domain none = ok (handle, after)) := by
  rcases constructor_callback_raw_calls call with
    ⟨parameter, type, inferred, compared, parameterCall, inference, inferredOk, comparison, comparedOk, rfl, equal, _⟩ |
    ⟨level, sorted, positive, success, inference, sortedOk, universeGuard, positivity, positiveOk, allocation⟩
  · exact .inl ⟨parameter, type, inferred.2, parameterCall,
      inference.trans (congrArg ok (Prod.ext inferredOk rfl)),
      comparison.trans (congrArg ok (Prod.ext comparedOk rfl)), equal⟩
  · cases success
    exact .inr ⟨level, sorted.2, positive.2,
      inference.trans (congrArg ok (Prod.ext sortedOk rfl)), universeGuard,
      positivity.trans (congrArg ok (Prod.ext positiveOk rfl)), allocation⟩

/-- A callback beyond the shared parameter prefix has an actual field sort
check and an accepted universe guard before positivity and local allocation. -/
theorem constructor_callback_field_calls {np params result inds levels names flag before count domain handle after closure back}
    (field : np.val ≤ count.val)
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, result, inds, levels, names, flag) (before, count, domain) =
        ok (.Ok (some handle), after, closure, back)) :
    ∃ level sorted positive,
      check.Checker.infer_sort before domain false = ok (.Ok level, sorted) ∧
      (universe.Terms.level_eq sorted.en.t result 0#u32 = ok true ∨
        universe.Terms.level_le sorted.en.t level result = ok true) ∧
      inductive.positive sorted domain inds params levels = ok (.Ok (), positive) ∧
      check.Checker.local positive domain none = ok (handle, after) := by
  rcases constructor_callback_raw_calls call with
    ⟨parameter, type, inferred, compared, parameterCall, inference, inferredOk, comparison, comparedOk, equal, handleEq, bound⟩ |
    ⟨level, sorted, positive, success, inference, sortedOk, universeGuard, positivity, positiveOk, allocation⟩
  · omega
  · cases success
    exact ⟨level, sorted.2, positive.2,
      inference.trans (congrArg ok (Prod.ext sortedOk rfl)), universeGuard,
      positivity.trans (congrArg ok (Prod.ext positiveOk rfl)), allocation⟩

/-- The constructor loop's stateful step certificate covers the actual domain substitution and successful callback. Its invariant may record the evaluator world, ghost and active checker frame, as well as captured metadata. It is assumed only at the checker state before substitution and is re-established at the callback's actual result. -/
def ConstructorTelescopeStep
    (valid : inductive.check_ctor.closure → List ConLeche.Expr → check.Checker → Prop)
    (initialTerms : term.Terms) (environment : env.Environment) (assignment : U32 → Option ConLeche.Expr) : Prop :=
  ∀ before next values accumulated domainHandle domain terms type handle after next' back,
    valid next accumulated before → before.en.env = environment →
    ReadingExtends initialTerms before.en.t environment environment →
    Terms.StoreInvariant before.en.t environment assignment →
    List.Forall₂ (ExprReads before.en.t environment assignment) values.val accumulated →
    ExprReads before.en.t environment assignment domainHandle type →
    term.Terms.subst_many before.en.t domainHandle values.deref = ok (domain, terms) →
    inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut8CheckerUsizeU32ResultOptionU32Error.call_mut
      next ({en := {before.en with t := terms}}, alloc.vec.Vec.len values, domain) =
        ok (.Ok (some handle), after, next', back) →
    after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment assignment ∧
    ReadingExtends before.en.t after.en.t environment environment ∧
    ∃ value, ExprReads after.en.t environment assignment handle value ∧
      valid next' (accumulated ++ [value]) after

/-- The actual specialized constructor loop refines simultaneous substitution and full Π-prefix opening. Source readings, store invariants and evaluator-state certificates follow the actual callback sequence. -/
theorem constructor_telescope_loop_refines
    (valid : inductive.check_ctor.closure → List ConLeche.Expr → check.Checker → Prop)
    (environment : env.Environment) (assignment : U32 → Option ConLeche.Expr)
    {initialTerms : term.Terms} (step : ConstructorTelescopeStep valid initialTerms environment assignment) :
    ∀ back before next values body out rest after closure finalBack accumulated source,
      before.en.env = environment → valid next accumulated before →
      ReadingExtends initialTerms before.en.t environment environment →
      Terms.StoreInvariant before.en.t environment assignment →
      ExprReads before.en.t environment assignment body source →
      List.Forall₂ (ExprReads before.en.t environment assignment) values.val accumulated →
      check.Checker.telescope01check_ctorclosure_loop back before next values body =
        ok (.Ok (out, rest), after, closure, finalBack) →
      after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment assignment ∧
      ReadingExtends before.en.t after.en.t environment environment ∧
      ∃ suffix result, TelescopeOpened (fun _ _ value => value.isSome = true) accumulated source suffix result ∧
        List.Forall₂ (ExprReads after.en.t environment assignment) out.val (accumulated ++ suffix) ∧
        ExprReads after.en.t environment assignment rest result := by
  partial_induct check.Checker.telescope01check_ctorclosure_loop
  intro rec ih back before next values body out rest after closure finalBack accumulated source envEq nextValid initialGrowth hw input inputs h
  have inputs' : List.Forall₂ (ExprReads before.en.t environment assignment) values.deref.val accumulated := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using inputs
  rcases next with ⟨np, params, level, inds, levels, names, flag⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨node, indexed, h⟩ := bind_eq_ok h
  have stored : (arenaData before.en.t.scope.nodes)[body.val]? = some node := by
    simpa using Terms.node_index indexed
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node input
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | pi domainRead bodyRead =>
    obtain ⟨⟨domain, terms⟩, substitution, h⟩ := bind_eq_ok h
    obtain ⟨⟨verdict, middle, next', callbackBack⟩, call, h⟩ := bind_eq_ok h
    cases verdict with
    | Err error => simp at h
    | Ok raw =>
      have supplied := constructor_callback_supplies call
      cases raw with
      | none => cases supplied
      | some handle =>
        obtain ⟨envMiddle, invMiddle, firstGrowth, value, valueRead, validNext⟩ :=
          step before _ values accumulated _ domain terms _ handle middle next' callbackBack nextValid envEq
            initialGrowth hw inputs domainRead substitution call
        obtain ⟨pushed, push, h⟩ := bind_eq_ok h
        have inputTail := bodyRead.mono firstGrowth
        have valuesRead : List.Forall₂ (ExprReads middle.en.t environment assignment)
            pushed.val (accumulated ++ [value]) := by
          rw [Levels.vec_push_val push]
          exact List.rel_append (inputs.imp (fun _ _ r => r.mono firstGrowth)) (.cons valueRead .nil)
        obtain ⟨envAfter, invAfter, tailGrowth, suffix, result, opened, outputRead, resultRead⟩ :=
          ih _ _ _ _ _ _ _ _ _ _ _ _ envMiddle validNext
            (Terms.readingExtends_trans initialGrowth firstGrowth) invMiddle inputTail valuesRead h
        exact ⟨envAfter, invAfter, Terms.readingExtends_trans firstGrowth tailGrowth,
          value :: suffix, result, .step rfl opened,
          by simpa only [List.append_assoc, List.singleton_append] using outputRead, resultRead⟩
  | bound | free | sort | const | app | lam | letE | proj | nat | str =>
    obtain ⟨⟨result, finalTerms⟩, substitution, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨_, growth, resultRead⟩ := Terms.subst_many_of_memo (values := values.deref) hw.terms hw.scopes.block hw.scopes.subst
      input inputs' substitution
    refine ⟨envEq, hw.subst_many (values := values.deref) input inputs' substitution, growth, [], _, .exhausted ?_,
      by simpa using inputs.imp (fun _ _ r => r.mono growth), resultRead⟩
    intro a b impossible
    cases impossible

/-- Public constructor telescope opening starts from the actual initial state and retains each returned source reading and the complete store invariant. -/
theorem constructor_telescope_refines {valid environment assignment before next body out rest after closure source}
    (step : ConstructorTelescopeStep valid before.en.t environment assignment)
    (environmentEq : before.en.env = environment) (nextValid : valid next [] before)
    (invariant : Terms.StoreInvariant before.en.t environment assignment)
    (reading : ExprReads before.en.t environment assignment body source)
    (call : check.Checker.telescope01check_ctorclosure before body next = ok (.Ok (out, rest), after, closure)) :
    after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment assignment ∧
    ReadingExtends before.en.t after.en.t environment environment ∧
    ∃ values result, TelescopeOpened (fun _ _ value => value.isSome = true) [] source values result ∧
      List.Forall₂ (ExprReads after.en.t environment assignment) out.val values ∧
      ExprReads after.en.t environment assignment rest result := by
  unfold check.Checker.telescope01check_ctorclosure at call
  rcases next with ⟨np, params, result, inds, levels, names, flag⟩
  obtain ⟨⟨verdict, checked, finalClosure, back⟩, loop, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  simpa only [List.nil_append] using constructor_telescope_loop_refines valid environment assignment step _ before _ _ body
    out rest after _ back [] source environmentEq nextValid ⟨.refl _, .refl _, .refl _⟩ invariant reading
    (by simp [alloc.vec.Vec.new]) loop

/-- Constructor checking retains an actual successful check and its complete telescope certificate for every remaining constructor. The checker-state invariant follows the actual successful calls. -/
theorem check_ctors_loop_telescope_certificates (inds : Slice inductive.Ind) (params levels names : Slice U32) (result : U32)
    (sources : inductive.Ctor → ConLeche.Expr) (state : check.Checker → Prop)
    (certify : ∀ before after ctor reflexive, state before →
      inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after) →
      state after ∧ Nonempty (CheckedConstructorTelescope before ctor inds params levels result names (sources ctor))) :
    ∀ iter before seen reflexive after,
      inductive.check_ctors_loop inds params levels names iter before result seen = ok (.Ok reflexive, after) →
      state before → state after ∧
      ∀ ctor ∈ iter.slice.val.drop iter.i, ∃ start finish flag,
        inductive.check_ctor start ctor inds params levels result names = ok (.Ok flag, finish) ∧
        Nonempty (CheckedConstructorTelescope start ctor inds params levels result names (sources ctor)) := by
  partial_induct inductive.check_ctors_loop
  intro rec ih iter before seen reflexive after h initial
  dsimp only at h
  obtain ⟨⟨item, next⟩, step, h⟩ := bind_eq_ok h
  have remaining := slice_next_remaining inductive.Ctor _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective h
    exact ⟨initial, by simp [remaining]⟩
  | some ctor =>
    obtain ⟨⟨checked, middle⟩, call, h⟩ := bind_eq_ok h
    cases checked with
    | Err error => simp at h
    | Ok flag =>
      obtain ⟨middleValid, certificate⟩ := certify before middle ctor flag initial call
      cases flag <;> dsimp! only at h
      all_goals
        obtain ⟨finalValid, tail⟩ := ih _ _ _ _ _ h middleValid
        refine ⟨finalValid, ?_⟩
        dsimp only at remaining
        rw [remaining]
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨before, middle, _, call, certificate⟩
        · exact tail item member

/-- Public constructor checking supplies the source count equation for every constructor while threading the invariant from its initial checker. -/
theorem check_ctors_telescope_counts {before after ctors inds params levels result names reflexive}
    (sources : inductive.Ctor → ConLeche.Expr) (state : check.Checker → Prop) (initial : state before)
    (certify : ∀ before after ctor reflexive, state before →
      inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after) →
      state after ∧ Nonempty (CheckedConstructorTelescope before ctor inds params levels result names (sources ctor)))
    (checked : inductive.check_ctors before ctors inds params levels result names = ok (.Ok reflexive, after)) :
    state after ∧ ∀ ctor ∈ ctors.val, ∃ first,
      Slice.index_usize inds 0#usize = ok first ∧ piArity (sources ctor) = first.params.val + ctor.fields.val := by
  unfold inductive.check_ctors at checked
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at checked
  obtain ⟨finalValid, sites⟩ := check_ctors_loop_telescope_certificates inds params levels names result sources state
    certify _ _ _ _ _ checked initial
  refine ⟨finalValid, ?_⟩
  intro ctor member
  obtain ⟨start, finish, flag, call, ⟨certificate⟩⟩ := sites ctor (by simpa using member)
  exact ⟨certificate.first, certificate.headCall, certificate.count call⟩

/-- Actual constructor checks establish the representable field-count invariant from their source telescope certificates, without generation's separately allocated fields. -/
theorem check_ctors_fields_bound {before after ctors inds params levels result names reflexive}
    (sources : inductive.Ctor → ConLeche.Expr) (state : check.Checker → Prop) (initial : state before)
    (certify : ∀ before after ctor reflexive, state before →
      inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after) →
      state after ∧ Nonempty (CheckedConstructorTelescope before ctor inds params levels result names (sources ctor)))
    (checked : inductive.check_ctors before ctors inds params levels result names = ok (.Ok reflexive, after)) :
    state after ∧ ∀ ctor ∈ ctors.val, ctor.fields.val ≤ U32.max := by
  unfold inductive.check_ctors at checked
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at checked
  obtain ⟨finalValid, sites⟩ := check_ctors_loop_telescope_certificates inds params levels names result sources state
    certify _ _ _ _ _ checked initial
  refine ⟨finalValid, ?_⟩
  intro ctor member
  obtain ⟨start, finish, flag, call, ⟨certificate⟩⟩ := sites ctor (by simpa using member)
  exact certificate.fields_bound call

/-- The evaluator's sort-check contract supplies the initial source-aware telescope state and invariant. Only preservation through constructor callbacks is a separate telescope premise. -/
theorem check_ctor_telescope_certificate {W evaluatorNames G Δ before after ctor inds params levels result names reflexive source assignment}
    (core : ∀ world, Needs.EvaluatorCore world evaluatorNames)
    (gate : Needs.NativeTermsFrame)
    (invariant : Nbe.Inv W G Δ evaluatorNames before.en)
    (store : Terms.StoreInvariant before.en.t before.en.env assignment)
    (covers : CoversLocals before.en assignment)
    (reading : ExprReads before.en.t before.en.env assignment ctor.d.ty source)
    (scope : Needs.TermScoping W Δ ctor.d.ty)
    (callbackStorage : ∀ first inferred level world ghost frame,
      Slice.index_usize inds 0#usize = ok first →
      check.Checker.infer_sort before ctor.d.ty true = ok (.Ok level, inferred) →
      Nbe.Inv world ghost frame evaluatorNames inferred.en →
      Terms.StoreInvariant inferred.en.t before.en.env assignment →
      ReadingExtends before.en.t inferred.en.t before.en.env before.en.env →
      ∃ valid, valid (first.params, params, result, inds, levels, names, false) [] inferred ∧
        ConstructorTelescopeStep valid inferred.en.t before.en.env assignment)
    (checked : inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after)) :
    Nonempty (CheckedConstructorTelescope before ctor inds params levels result names source) := by
  obtain ⟨first, inferred, level, opened, closure, values, tail, headCall, inferCall, telescopeCall, _⟩ :=
    check_ctor_opened_fields checked
  obtain ⟨world, extension, environment, _, nodes, levelsGrowth, carry, _, ghost, frame, _, _, inv, _, _⟩ :=
    checker_infer_sort_spec core gate inferCall invariant (inv_closed invariant) store.terms
      invariant.store.rootEnv (by trivial) scope level rfl
  dsimp only at environment
  have growth : ReadingExtends before.en.t inferred.en.t before.en.env before.en.env :=
    ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levelsGrowth, .refl _⟩
  have stored : Terms.StoreInvariant inferred.en.t before.en.env assignment := by
    simpa only [environment] using carry assignment covers store
  obtain ⟨valid, initial, step⟩ := callbackStorage first inferred level world ghost frame
    headCall inferCall inv stored growth
  obtain ⟨openedEnvironment, openedInvariant, _, expressions, residual, opening, fieldReadings, _⟩ :=
    constructor_telescope_refines step environment initial stored (reading.mono growth) telescopeCall
  exact ⟨⟨first, inferred, level, opened, closure, values, tail, assignment, expressions, residual,
    store, reading, headCall, inferCall, telescopeCall, by simpa only [openedEnvironment] using openedInvariant,
    opening, by simpa only [openedEnvironment] using fieldReadings⟩⟩

end Kernel.Proof.Inductive
