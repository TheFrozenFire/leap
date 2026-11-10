import Proof.Inductive.CheckedExtractionCount
import Proof.Inductive.ConstructorCallback
import Proof.Inductive.CheckerSort

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The constructor loop's stateful step certificate covers the actual domain substitution and successful callback. Its invariant may record the evaluator world, ghost and active checker frame, as well as captured metadata. It is assumed only at the checker state before substitution and is re-established at the callback's actual result. -/
def ConstructorTelescopeStep
    (valid : inductive.check_ctor.closure → List ConLeche.Expr → check.Checker → Prop)
    (initialTerms : term.Terms) (environment : env.Environment) (assignment : U32 → Option ConLeche.Expr) : Prop :=
  ∀ before next values accumulated domainHandle domain terms type handle after next' back back1 back2 back3,
    valid next accumulated before → before.en.env = environment →
    ReadingExtends initialTerms before.en.t environment environment →
    Terms.StoreInvariant before.en.t environment assignment →
    List.Forall₂ (ExprReads before.en.t environment assignment) values.val accumulated →
    ExprReads before.en.t environment assignment domainHandle type →
    term.Terms.subst_many before.en.t domainHandle values.deref = ok (domain, terms) →
    inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      next ({en := {before.en with t := terms}}, alloc.vec.Vec.len values, domain) =
        ok (.Ok (some handle), after, next', back, back1, back2, back3) →
    after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment assignment ∧
    ReadingExtends before.en.t after.en.t environment environment ∧
    ∃ value, ExprReads after.en.t environment assignment handle value ∧
      valid next' (accumulated ++ [value]) after

/-- The actual specialized constructor loop refines simultaneous substitution and full Π-prefix opening. Source readings, store invariants and evaluator-state certificates follow the actual callback sequence. -/
theorem constructor_telescope_loop_refines
    (valid : inductive.check_ctor.closure → List ConLeche.Expr → check.Checker → Prop)
    (environment : env.Environment) (assignment : U32 → Option ConLeche.Expr)
    {initialTerms : term.Terms} (step : ConstructorTelescopeStep valid initialTerms environment assignment) :
    ∀ back back1 back2 back3 before next values body out rest after closure final final1 final2 final3 accumulated
      source,
      before.en.env = environment → valid next accumulated before →
      ReadingExtends initialTerms before.en.t environment environment →
      Terms.StoreInvariant before.en.t environment assignment →
      ExprReads before.en.t environment assignment body source →
      List.Forall₂ (ExprReads before.en.t environment assignment) values.val accumulated →
      check.Checker.telescope01check_ctorclosure_loop back back1 back2 back3 before next values body =
        ok (.Ok (out, rest), after, closure, final, final1, final2, final3) →
      after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment assignment ∧
      ReadingExtends before.en.t after.en.t environment environment ∧
      ∃ suffix result, TelescopeOpened (fun _ _ value => value.isSome = true) accumulated source suffix result ∧
        List.Forall₂ (ExprReads after.en.t environment assignment) out.val (accumulated ++ suffix) ∧
        ExprReads after.en.t environment assignment rest result := by
  partial_induct check.Checker.telescope01check_ctorclosure_loop
  intro rec ih back back1 back2 back3 before next values body out rest after closure final final1 final2 final3
    accumulated source envEq nextValid initialGrowth hw input inputs h
  have inputs' : List.Forall₂ (ExprReads before.en.t environment assignment) values.deref.val accumulated := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using inputs
  rcases next with ⟨np, params, opened, result, inds, levels, recursiveFields, names, flag, shapes⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨node, indexed, h⟩ := bind_eq_ok h
  have stored : (arenaData before.en.t.scope.nodes)[body.val]? = some node := by
    simpa using Terms.node_index indexed hw.terms.nodes
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node input
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | pi domainRead bodyRead =>
    obtain ⟨⟨domain, terms⟩, substitution, h⟩ := bind_eq_ok h
    obtain ⟨⟨verdict, middle, next', callbackBack, callbackBack1, callbackBack2, callbackBack3⟩, call, h⟩ :=
      bind_eq_ok h
    cases verdict with
    | Err error => simp at h
    | Ok raw =>
      have supplied := constructor_callback_supplies call
      cases raw with
      | none => cases supplied
      | some handle =>
        obtain ⟨envMiddle, invMiddle, firstGrowth, value, valueRead, validNext⟩ :=
          step before _ values accumulated _ domain terms _ handle middle next' callbackBack callbackBack1 callbackBack2
            callbackBack3 nextValid envEq
            initialGrowth hw inputs domainRead substitution call
        obtain ⟨pushed, push, h⟩ := bind_eq_ok h
        have inputTail := bodyRead.mono firstGrowth
        have valuesRead : List.Forall₂ (ExprReads middle.en.t environment assignment)
            pushed.val (accumulated ++ [value]) := by
          rw [Levels.vec_push_val push]
          exact List.rel_append (inputs.imp (fun _ _ r => r.mono firstGrowth)) (.cons valueRead .nil)
        obtain ⟨envAfter, invAfter, tailGrowth, suffix, result, opened, outputRead, resultRead⟩ :=
          ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ envMiddle validNext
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
theorem constructor_telescope_refines {valid environment assignment before next body out rest after closure closure1 closure2
    closure3 source}
    (step : ConstructorTelescopeStep valid before.en.t environment assignment)
    (environmentEq : before.en.env = environment) (nextValid : valid next [] before)
    (invariant : Terms.StoreInvariant before.en.t environment assignment)
    (reading : ExprReads before.en.t environment assignment body source)
    (call : check.Checker.telescope01check_ctorclosure before body next =
      ok (.Ok (out, rest), after, closure, closure1, closure2, closure3)) :
    after.en.env = environment ∧ Terms.StoreInvariant after.en.t environment assignment ∧
    ReadingExtends before.en.t after.en.t environment environment ∧
    ∃ values result, TelescopeOpened (fun _ _ value => value.isSome = true) [] source values result ∧
      List.Forall₂ (ExprReads after.en.t environment assignment) out.val values ∧
      ExprReads after.en.t environment assignment rest result := by
  unfold check.Checker.telescope01check_ctorclosure at call
  rcases next with ⟨np, params, opened, result, inds, levels, recursiveFields, names, flag, shapes⟩
  obtain ⟨⟨verdict, checked, finalClosure, back, back1, back2, back3⟩, loop, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  simpa only [List.nil_append] using constructor_telescope_loop_refines valid environment assignment step _ _ _ _ before _
    _ body out rest after _ back back1 back2 back3 [] source environmentEq nextValid ⟨.refl _, .refl _, .refl _⟩ invariant reading
    (by simp [alloc.vec.Vec.new]) loop

/-- Constructor checking retains an actual successful check and its complete telescope certificate for every remaining constructor. The checker-state invariant follows the actual successful calls. -/
theorem check_ctors_loop_telescope_certificates (inds : Slice inductive.Ind) (params levels names : Slice U32) (result : U32)
    (sources : inductive.Ctor → ConLeche.Expr) (state : check.Checker → Prop)
    (certify : ∀ before after ctor reflexive, state before →
      inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after) →
      state after ∧ Nonempty (CheckedConstructorTelescope before ctor inds params levels result names (sources ctor))) :
    ∀ iter before seen shapes outcome after,
      inductive.check_ctors_loop inds params levels names iter before result seen shapes = ok (.Ok outcome, after) →
      state before → state after ∧
      ∀ ctor ∈ iter.slice.val.drop iter.i, ∃ start finish flag,
        inductive.check_ctor start ctor inds params levels result names = ok (.Ok flag, finish) ∧
        Nonempty (CheckedConstructorTelescope start ctor inds params levels result names (sources ctor)) := by
  partial_induct inductive.check_ctors_loop
  intro rec ih iter before seen shapes outcome after h initial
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
      rcases flag with ⟨reflexive, fieldShapes⟩
      cases reflexive <;> dsimp! only at h
      all_goals
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨finalValid, tail⟩ := ih _ _ _ _ _ _ h middleValid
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
    certify _ _ _ _ _ _ checked initial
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
    certify _ _ _ _ _ _ checked initial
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
      ∃ valid, valid (first.params, params, alloc.vec.Vec.new U32, result, inds, levels, alloc.vec.Vec.new U32, names,
        false, alloc.vec.Vec.new (Option U32)) [] inferred ∧
        ConstructorTelescopeStep valid inferred.en.t before.en.env assignment)
    (checked : inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after)) :
    Nonempty (CheckedConstructorTelescope before ctor inds params levels result names source) := by
  obtain ⟨first, inferred, level, opened, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure, values, tail,
    headCall, inferCall, telescopeCall, _⟩ :=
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
  exact ⟨⟨first, inferred, level, opened, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure, values, tail,
    assignment, expressions, residual,
    store, reading, headCall, inferCall, telescopeCall, by simpa only [openedEnvironment] using openedInvariant,
    opening, by simpa only [openedEnvironment] using fieldReadings⟩⟩

end Kernel.Proof.Inductive
