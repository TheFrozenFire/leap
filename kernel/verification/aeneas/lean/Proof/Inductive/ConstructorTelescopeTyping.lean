import Proof.Inductive.ConcreteConstructorTelescope
import Proof.Inductive.StoredSyntax

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- Each field callback retains its actual sort inference and conditional
universe bound in the complete output state. The guard is interpreted in the
store where it executes, before positivity can allocate further locals. -/
theorem constructor_callback_field_checked
    {names before after np params opened result inds levels recursiveFields sourceNames flag shapes position domain
      handle closure back back1 back2 back3 expression resultLevel openedBinders}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (field : np.val ≤ position.val)
    (domainRead : ExprReads before.en.t before.en.env (localTypes state.context) domain expression)
    (resultRead : LevelReads before.en.env.name_keys before.en.t.u.levels result resultLevel)
    (openedLocals : List.Forall₂ (OpenedLocal state) opened.val openedBinders)
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, opened, result, inds, levels, recursiveFields, sourceNames, flag, shapes) (before, position, domain) =
        ok (.Ok (some handle), after, closure, back, back1, back2, back3)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ code level, InferD target.world target.frame .io (.mk id []) domain code ∧
        WhnfD target.world target.frame code (.sort (fun valuation => level.eval valuation)) ∧
        (¬ LevelEq resultLevel .zero → LevelLE level resultLevel) ∧
        ∃ index, OpenedLocal target handle ⟨index, expression⟩ := by
  obtain ⟨levelHandle, sorted, positive, shape, allocated, sorting, guard, positivity, allocation, shaped⟩ :=
    constructor_callback_field_calls field call
  obtain ⟨sortedState, sortingGrowth, code, level, typing, reduced, levelRead⟩ :=
    constructorState_infer_sort_checked core gate state domainRead sorting
  have resultRead' := resultRead.mono sortingGrowth.reading.names sortingGrowth.reading.levels
  have bound := constructor_field_level_guard sortedState.store.terms.levels levelRead resultRead' sortedState.store.terms.levels.zero_reads guard
  obtain ⟨positiveState, positivityGrowth, recursive⟩ := positive_constructorState names core readback gate
    inds params levels _ _ _ _ _ _ positivity sortedState _ (sortingGrowth.expr domainRead)
  obtain ⟨allocatedState, allocationGrowth, _, handleOpened⟩ := constructorState_local_opened gate positiveState
    (positivityGrowth.expr (sortingGrowth.expr domainRead)) allocation
  have growth := positivityGrowth.trans allocationGrowth
  obtain ⟨target, closingGrowth⟩ : ∃ target : ConstructorState names after,
      ConstructorStateExtension allocatedState target := by
    rcases shaped with ⟨_, same, _⟩ | ⟨family, xs, binders, closed, outcome, bindersEq, closing, _⟩
    · subst same
      exact ⟨allocatedState, .refl _⟩
    · obtain ⟨fresh, freshBinders, familyExpression, xsEq, freshOpened, _, familyRead⟩ := recursive family xs outcome
      exact constructor_field_bind gate allocatedState allocationGrowth
        (openedLocals.imp fun _ _ entry => entry.extend (sortingGrowth.trans growth)) freshOpened familyRead
        (by simpa [alloc.vec.Vec.new, xsEq] using bindersEq) closing
  have growth := growth.trans closingGrowth
  exact ⟨target, sortingGrowth.trans growth, code, level, growth.derives typing,
    growth.derives reduced, bound, positiveState.context.length, handleOpened.extend closingGrowth⟩

/-- The actual full constructor-signature check survives all telescope substitutions, positivity callbacks and field allocations. The final state retains the original signature's check and its sort witness; no fresh inference of an opened codomain is asserted. -/
theorem check_ctor_concrete_typing {names before after ctor inds params levels result sourceNames reflexive expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env noLocals ctor.d.ty expression)
    (parameters : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal state parameter binder)
    (call : inductive.check_ctor before ctor inds params levels result sourceNames = ok (.Ok reflexive, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      (∃ (type : CVal) (level : ConLeche.Level), InferD target.world target.frame .full (.mk id []) ctor.d.ty type ∧
        WhnfD target.world target.frame type (.sort (fun valuation => level.eval valuation))) ∧
      Nonempty (CheckedConstructorType target.world state.frame.params ctor.d.ty) := by
  obtain ⟨first, inferred, level, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure, values, tail,
    headCall, inferCall, telescopeCall⟩ := check_ctor_telescope_final call
  have active : ExprReads before.en.t before.en.env (localTypes state.context) ctor.d.ty expression :=
    exprReads_assignment_mono reading (by intro index type impossible; cases impossible)
  obtain ⟨sorted, sortingGrowth, type, sort, checked, reduced, _⟩ :=
    constructorState_infer_sort_checked core gate state active inferCall
  have paramsRead : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal sorted parameter binder := by
    intro parameter member
    obtain ⟨binder, opened⟩ := parameters parameter member
    exact ⟨binder, opened.extend sortingGrowth⟩
  obtain ⟨target, openingGrowth, _⟩ := constructor_telescope_state core readback gate sorted
    (sortingGrowth.expr active) paramsRead (by simp [alloc.vec.Vec.new]) telescopeCall
  have growth := sortingGrowth.trans openingGrowth
  have finalCheck := openingGrowth.derives checked
  have finalSort := openingGrowth.derives reduced
  have finalReading := reading.mono growth.reading
  exact ⟨target, growth, ⟨type, sort, finalCheck, finalSort⟩,
    ⟨checkedConstructorType_of_inv target.invariant finalReading
      ⟨target.frame, type, growth.frame.params, finalCheck⟩⟩⟩

/-- Every constructor's initial full signature check is retained in the final loop world, even when later constructors allocate locals and syntax. -/
theorem check_ctors_loop_concrete_typing (names : verified_arena.Arena env.NameKey)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (inds : Slice inductive.Ind) (params levels sourceNames : Slice U32)
    (result : U32) (sources : inductive.Ctor → ConLeche.Expr) :
    ∀ iter before seen shapes outcome after,
      inductive.check_ctors_loop inds params levels sourceNames iter before result seen shapes =
        ok (.Ok outcome, after) →
      ∀ state : ConstructorState names before,
      (∀ ctor ∈ iter.slice.val.drop iter.i,
        ExprReads before.en.t before.en.env noLocals ctor.d.ty (sources ctor)) →
      (∀ parameter ∈ params.val, ∃ binder, OpenedLocal state parameter binder) →
      ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
        ∀ ctor ∈ iter.slice.val.drop iter.i,
          Nonempty (CheckedConstructorType target.world state.frame.params ctor.d.ty) := by
  partial_induct inductive.check_ctors_loop
  intro rec ih iter before seen shapes outcome after call state readings parameters
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining inductive.Ctor _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective call
    refine ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _,
      TermsWorldExtends.refl _ _ _, List.prefix_refl _, .refl _, .refl _ _, rfl⟩, ?_⟩
    simp [remaining]
  | some ctor =>
    dsimp only at remaining
    rw [remaining] at readings
    obtain ⟨⟨checked, middle⟩, checking, call⟩ := bind_eq_ok call
    cases checked with
    | Err error => simp at call
    | Ok flag =>
      obtain ⟨current, firstGrowth, _, ⟨certificate⟩⟩ := check_ctor_concrete_typing core readback gate state
        (readings ctor (by simp)) parameters checking
      have tailReadings : ∀ item ∈ next.slice.val.drop next.i,
          ExprReads middle.en.t middle.en.env noLocals item.d.ty (sources item) := by
        intro item member
        exact (readings item (by simp [member])).mono firstGrowth.reading
      have nextParameters : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal current parameter binder := by
        intro parameter member
        obtain ⟨binder, opened⟩ := parameters parameter member
        exact ⟨binder, opened.extend firstGrowth⟩
      rcases flag with ⟨reflexive, fieldShapes⟩
      cases reflexive <;> dsimp! only at call
      all_goals
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨target, tailGrowth, certificates⟩ := ih _ _ _ _ _ _ call current tailReadings nextParameters
        refine ⟨target, firstGrowth.trans tailGrowth, ?_⟩
        rw [remaining]
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨certificate.mono tailGrowth.worldReading tailGrowth.world.toWorldExtends⟩
        · simpa only [firstGrowth.frame.params] using certificates item member

/-- The public constructor loop establishes current-world signature certificates directly from its executed checks and complete readable starting state. -/
theorem check_ctors_concrete_typing {names before after ctors inds params levels result sourceNames reflexive}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (sources : inductive.Ctor → ConLeche.Expr)
    (readings : ∀ ctor ∈ ctors.val, ExprReads before.en.t before.en.env noLocals ctor.d.ty (sources ctor))
    (parameters : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal state parameter binder)
    (call : inductive.check_ctors before ctors inds params levels result sourceNames = ok (.Ok reflexive, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∀ ctor ∈ ctors.val, Nonempty (CheckedConstructorType target.world state.frame.params ctor.d.ty) := by
  unfold inductive.check_ctors at call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at call
  simpa only [List.drop_zero] using check_ctors_loop_concrete_typing names core readback gate inds params levels
    sourceNames result sources _ _ _ _ _ _ call state (by simpa using readings) parameters

/-- A field's actual sort inference, universe guard and allocated local in a
readable constructor state. The domain is the result of the telescope's actual
simultaneous substitution; the inference is retained rather than repeated. -/
structure ConstructorFieldTyping {names checker} (state : ConstructorState names checker)
    (handle result : U32) where
  domain : U32
  expression : ConLeche.Expr
  index : Nat
  level : ConLeche.Level
  resultLevel : ConLeche.Level
  code : CVal
  domainRead : ExprReads checker.en.t checker.en.env (localTypes state.context) domain expression
  localRead : ExprReads checker.en.t checker.en.env (localTypes state.context) handle
    (.fvar index expression)
  resultRead : LevelReads checker.en.env.name_keys checker.en.t.u.levels result resultLevel
  inference : InferD state.world state.frame .io (.mk id []) domain code
  sort : WhnfD state.world state.frame code (.sort (fun valuation => level.eval valuation))
  bound : ¬ LevelEq resultLevel .zero → LevelLE level resultLevel

/-- Later telescope callbacks preserve every earlier field's original sort
inference, exact annotation and conditional universe bound. -/
def ConstructorFieldTyping.mono {names before after handle result}
    {source : ConstructorState names before} {target : ConstructorState names after}
    (certificate : @ConstructorFieldTyping names before source handle result)
    (growth : ConstructorStateExtension source target) : ConstructorFieldTyping target handle result where
  domain := certificate.domain
  expression := certificate.expression
  index := certificate.index
  level := certificate.level
  resultLevel := certificate.resultLevel
  code := certificate.code
  domainRead := growth.expr certificate.domainRead
  localRead := growth.expr certificate.localRead
  resultRead := certificate.resultRead.mono growth.reading.names growth.reading.levels
  inference := growth.derives certificate.inference
  sort := growth.derives certificate.sort
  bound := certificate.bound

/-- Sort certificates are indexed by the actual returned telescope handles,
after the common parameter prefix. Positivity's scratch locals do not count as
constructor fields. -/
def ConstructorFieldsTyped {names checker} (state : ConstructorState names checker)
    (nparams : Usize) (result : U32) (values : alloc.vec.Vec U32) : Prop :=
  ∀ position handle, values.val[position]? = some handle → nparams.val ≤ position →
    Nonempty (ConstructorFieldTyping state handle result)

theorem ConstructorFieldsTyped.mono {names before after np result values}
    {source : ConstructorState names before} {target : ConstructorState names after}
    (fields : @ConstructorFieldsTyped names before source np result values)
    (growth : ConstructorStateExtension source target) : ConstructorFieldsTyped target np result values := by
  intro position handle present field
  obtain ⟨certificate⟩ := fields position handle present field
  exact ⟨certificate.mono growth⟩

/-- A metadata field index selects an actual opened handle with its source
annotation, sort witness and conditional universe bound. Only parameter
handles precede the fields in this vector; positivity scratch locals are
outside this indexing. -/
theorem ConstructorFieldsTyped.field {names checker state np result values count index}
    (fields : @ConstructorFieldsTyped names checker state np result values)
    (length : values.val.length = np.val + count)
    (within : index < count) :
    ∃ handle, values.val[np.val + index]? = some handle ∧
      Nonempty (ConstructorFieldTyping state handle result) := by
  have bounded : np.val + index < values.val.length := by omega
  refine ⟨values.val[np.val + index], List.getElem?_eq_getElem bounded, ?_⟩
  exact fields _ _ (List.getElem?_eq_getElem bounded) (by omega)

private theorem constructor_callback_field_prefix {np params opened result inds levels recursiveFields sourceNames flag
    shapes before position domain handle after closure back back1 back2 back3}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, opened, result, inds, levels, recursiveFields, sourceNames, flag, shapes) (before, position, domain) =
        ok (.Ok (some handle), after, closure, back, back1, back2, back3)) :
    closure.1 = np ∧ closure.2.2.2.1 = result := by
  obtain ⟨_, _, _, _, same, _⟩ := constructor_callback_closure call
  rw [same]
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The executable constructor telescope accumulates a sort certificate for
each field, at its returned position, while preserving all preceding field
certificates through domain substitutions and positivity checking. -/
theorem constructor_telescope_loop_field_typing (names : verified_arena.Arena env.NameKey)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) :
    ∀ back back1 back2 back3 before next values body out rest after closure final final1 final2 final3 accumulated
      source,
      check.Checker.telescope01check_ctorclosure_loop back back1 back2 back3 before next values body =
        ok (.Ok (out, rest), after, closure, final, final1, final2, final3) →
      ∀ state : ConstructorState names before,
      ExprReads before.en.t before.en.env (localTypes state.context) body source →
      List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context)) values.val accumulated →
      (∀ parameter ∈ next.2.1.val, ∃ binder, OpenedLocal state parameter binder) →
      (∃ binders, List.Forall₂ (OpenedLocal state) next.2.2.1.val binders) →
      (∃ level, LevelReads before.en.env.name_keys before.en.t.u.levels next.2.2.2.1 level) →
      ConstructorFieldsTyped state next.1 next.2.2.2.1 values →
      ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
        ConstructorFieldsTyped target next.1 next.2.2.2.1 out := by
  partial_induct check.Checker.telescope01check_ctorclosure_loop
  intro rec ih back back1 back2 back3 before next values body out rest after closure final final1 final2 final3
    accumulated source call state input inputs parameters openedLocals resultRead fields
  have inputs' : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context))
      values.deref.val accumulated := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using inputs
  rcases next with ⟨np, params, opened, result, inds, levels, recursiveFields, sourceNames, flag, shapes⟩
  obtain ⟨openedBinders, openedLocals⟩ := openedLocals
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at call
  obtain ⟨node, indexed, call⟩ := bind_eq_ok call
  have stored : (arenaData before.en.t.scope.nodes)[body.val]? = some node := by
    simpa using Terms.node_index indexed state.store.terms.nodes
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node input
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | pi domainRead bodyRead =>
    obtain ⟨⟨domain, terms⟩, substitution, call⟩ := bind_eq_ok call
    obtain ⟨⟨verdict, middle, next', callbackBack, callbackBack1, callbackBack2, callbackBack3⟩, callback, call⟩ :=
      bind_eq_ok call
    cases verdict with
    | Err error => simp at call
    | Ok raw =>
      have supplied := constructor_callback_supplies callback
      cases raw with
      | none => cases supplied
      | some handle =>
        obtain ⟨substituted, substitutionGrowth, substitutedRead⟩ :=
          constructorState_subst_many gate state domainRead inputs' substitution
        have substitutedParameters : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal substituted parameter binder := by
          intro parameter member
          obtain ⟨binder, opened⟩ := parameters parameter member
          exact ⟨binder, opened.extend substitutionGrowth⟩
        have substitutedOpened := openedLocals.imp fun _ _ entry => entry.extend substitutionGrowth
        obtain ⟨resultLevel, resultReading⟩ := resultRead
        have substitutedResult := resultReading.mono substitutionGrowth.reading.names substitutionGrowth.reading.levels
        have callbackFields : ∃ current : ConstructorState names middle,
            ConstructorStateExtension substituted current ∧
            (∃ binder, OpenedLocal current handle binder) ∧
            (np.val ≤ values.val.length → Nonempty (ConstructorFieldTyping current handle result)) := by
          by_cases field : np.val ≤ values.val.length
          · obtain ⟨current, growth, code, level, inference, sorted, bound, index, handleOpened⟩ :=
              constructor_callback_field_checked core readback gate substituted
                (by simpa [alloc.vec.Vec.len] using field) substitutedRead substitutedResult substitutedOpened callback
            exact ⟨current, growth, ⟨_, handleOpened⟩, fun _ => ⟨{
              domain := domain, expression := _, index := index, level := level,
              resultLevel := resultLevel, code := code, domainRead := growth.expr substitutedRead,
              localRead := handleOpened.1, resultRead := substitutedResult.mono growth.reading.names growth.reading.levels,
              inference := inference, sort := sorted, bound := bound }⟩⟩
          · obtain ⟨current, growth, binder, handleOpened⟩ :=
              constructor_callback_state core readback gate substituted substitutedRead substitutedParameters
                substitutedOpened callback
            exact ⟨current, growth, ⟨binder, handleOpened⟩, fun impossible => (field impossible).elim⟩
        obtain ⟨current, callbackGrowth, ⟨binder, handleOpened⟩, checkedField⟩ := callbackFields
        have firstGrowth := substitutionGrowth.trans callbackGrowth
        obtain ⟨pushed, push, call⟩ := bind_eq_ok call
        have pushedRead : List.Forall₂ (ExprReads middle.en.t middle.en.env (localTypes current.context))
            pushed.val (accumulated ++ [binder.expr]) := by
          rw [Levels.vec_push_val push]
          exact List.rel_append (inputs.imp (fun _ _ reading => firstGrowth.expr reading)) (.cons handleOpened.1 .nil)
        have sameParameters := constructor_callback_parameters callback
        obtain ⟨sameCount, sameResult⟩ := constructor_callback_field_prefix callback
        have nextOpened : ∃ binders, List.Forall₂ (OpenedLocal current) next'.2.2.1.val binders := by
          obtain ⟨opened', _, _, _, same, openedEq, _⟩ := constructor_callback_closure callback
          rw [same]
          refine ⟨openedBinders ++ [binder], ?_⟩
          rw [openedEq]
          exact List.rel_append (openedLocals.imp fun _ _ entry => entry.extend firstGrowth) (.cons handleOpened .nil)
        have pushedFields : ConstructorFieldsTyped current next'.1 next'.2.2.2.1 pushed := by
          rw [sameCount, sameResult]
          intro position selected present field
          rw [Levels.vec_push_val push] at present
          by_cases earlier : position < values.val.length
          · rw [List.getElem?_append_left earlier] at present
            exact (fields.mono firstGrowth) position selected present field
          · have last : position = values.val.length := by
              have bound := (List.getElem?_eq_some_iff.mp present).1
              simp only [List.length_append, List.length_singleton] at bound
              omega
            subst position
            simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at present
            subst selected
            exact checkedField field
        obtain ⟨target, tailGrowth, checked⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call current
          (firstGrowth.expr bodyRead) pushedRead (by
            rw [sameParameters]
            intro parameter member
            obtain ⟨binder, opened⟩ := parameters parameter member
            exact ⟨binder, opened.extend firstGrowth⟩) nextOpened
          (by rw [sameResult]; exact ⟨resultLevel,
            resultReading.mono firstGrowth.reading.names firstGrowth.reading.levels⟩) pushedFields
        exact ⟨target, firstGrowth.trans tailGrowth, by simpa only [sameCount, sameResult] using checked⟩
  | bound | free | sort | const | app | lam | letE | proj | nat | str =>
    obtain ⟨⟨result, finalTerms⟩, substitution, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨target, growth, _⟩ := constructorState_subst_many gate state input inputs' substitution
    exact ⟨target, growth, fields.mono growth⟩

/-- The public constructor telescope issues the field-sort certificates from
its actual callbacks, beginning with the empty argument vector. -/
theorem constructor_telescope_field_typing {names before next body out rest after closure closure1 closure2 closure3
    source}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) body source)
    (parameters : ∀ parameter ∈ next.2.1.val, ∃ binder, OpenedLocal state parameter binder)
    (opened : next.2.2.1.val = [])
    (resultRead : ∃ level, LevelReads before.en.env.name_keys before.en.t.u.levels next.2.2.2.1 level)
    (call : check.Checker.telescope01check_ctorclosure before body next =
      ok (.Ok (out, rest), after, closure, closure1, closure2, closure3)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ConstructorFieldsTyped target next.1 next.2.2.2.1 out := by
  unfold check.Checker.telescope01check_ctorclosure at call
  rcases next with ⟨np, params, openedHandles, result, inds, levels, recursiveFields, sourceNames, flag, shapes⟩
  obtain ⟨⟨verdict, checked, finalClosure, back, back1, back2, back3⟩, loop, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact constructor_telescope_loop_field_typing names core readback gate
    _ _ _ _ before _ _ body out rest after _ back back1 back2 back3 [] source loop state reading
    (by simp [alloc.vec.Vec.new]) parameters ⟨[], by simp only [opened]; exact .nil⟩ resultRead
    (by intro position handle present
        simp [alloc.vec.Vec.val, alloc.vec.Vec.new, alloc.vec.Vec.from, Slice.from_val] at present)

/-- Constructor acceptance supplies its original full signature check and the
sort checks for exactly the returned parameter-and-field vector. The final
metadata guard fixes the vector's length; no target inference after substitution
or later generated-rule check is used. -/
theorem check_ctor_concrete_field_typing
    {names before after ctor inds params levels result sourceNames reflexive expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env noLocals ctor.d.ty expression)
    (parameters : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal state parameter binder)
    (resultRead : ∃ level, LevelReads before.en.env.name_keys before.en.t.u.levels result level)
    (call : inductive.check_ctor before ctor inds params levels result sourceNames = ok (.Ok reflexive, after)) :
    ∃ (target : ConstructorState names after), ConstructorStateExtension state target ∧
      Nonempty (CheckedConstructorType target.world state.frame.params ctor.d.ty) ∧
      ∃ first inferred sort openedClosure recursiveClosure reflexiveClosure shapesClosure values tail,
        Slice.index_usize inds 0#usize = ok first ∧
        check.Checker.infer_sort before ctor.d.ty true = ok (.Ok sort, inferred) ∧
        check.Checker.telescope01check_ctorclosure inferred ctor.d.ty
          (first.params, params, alloc.vec.Vec.new U32, result, inds, levels, alloc.vec.Vec.new U32, sourceNames, false,
            alloc.vec.Vec.new (Option U32)) =
          ok (.Ok (values, tail), after, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure) ∧
        values.val.length = first.params.val + ctor.fields.val ∧
        ConstructorFieldsTyped target first.params result values := by
  obtain ⟨first, inferred, sort, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure, values, tail,
    headCall, inferCall, telescopeCall⟩ := check_ctor_telescope_final call
  have active : ExprReads before.en.t before.en.env (localTypes state.context) ctor.d.ty expression :=
    exprReads_assignment_mono reading (by intro index type impossible; cases impossible)
  obtain ⟨sorted, sortingGrowth, type, level, checked, reduced, _⟩ :=
    constructorState_infer_sort_checked core gate state active inferCall
  obtain ⟨target, openingGrowth, fields⟩ := constructor_telescope_field_typing core readback gate sorted
    (sortingGrowth.expr active) (by
      intro parameter member
      obtain ⟨binder, opened⟩ := parameters parameter member
      exact ⟨binder, opened.extend sortingGrowth⟩) (by simp [alloc.vec.Vec.new])
    (by
      obtain ⟨level, reading⟩ := resultRead
      exact ⟨level, reading.mono sortingGrowth.reading.names sortingGrowth.reading.levels⟩) telescopeCall
  have growth := sortingGrowth.trans openingGrowth
  refine ⟨target, growth, ⟨checkedConstructorType_of_inv target.invariant (reading.mono growth.reading)
    ⟨target.frame, type, growth.frame.params, openingGrowth.derives checked⟩⟩,
    first, inferred, sort, openedClosure, recursiveClosure, reflexiveClosure, shapesClosure, values, tail, headCall,
    inferCall, telescopeCall, ?_, fields⟩
  obtain ⟨first', inferred', level', opened', openedClosure', recursiveClosure', reflexiveClosure', shapesClosure',
    values', tail', head', inference', opening', count⟩ := check_ctor_opened_fields call
  cases Result.ok_injective (headCall.symm.trans head')
  cases Result.ok_injective (inferCall.symm.trans inference')
  cases Result.ok_injective (telescopeCall.symm.trans opening')
  exact count

/-- Constructor-loop execution retains each signature's full check and every
field's sort and universe bound, indexed by that constructor's actual opened
vector. Later constructors only transport this evidence. -/
theorem check_ctors_loop_field_typing (names : verified_arena.Arena env.NameKey)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (inds : Slice inductive.Ind) (params levels sourceNames : Slice U32)
    (result : U32) (sources : inductive.Ctor → ConLeche.Expr) :
    ∀ iter before seen shapes outcome after,
      inductive.check_ctors_loop inds params levels sourceNames iter before result seen shapes =
        ok (.Ok outcome, after) →
      ∀ state : ConstructorState names before,
      (∀ ctor ∈ iter.slice.val.drop iter.i,
        ExprReads before.en.t before.en.env noLocals ctor.d.ty (sources ctor)) →
      (∀ parameter ∈ params.val, ∃ binder, OpenedLocal state parameter binder) →
      (∃ level, LevelReads before.en.env.name_keys before.en.t.u.levels result level) →
      ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
        ∀ ctor ∈ iter.slice.val.drop iter.i,
          Nonempty (CheckedConstructorType target.world state.frame.params ctor.d.ty) ∧
          ∃ first values,
            Slice.index_usize inds 0#usize = ok first ∧
            values.val.length = first.params.val + ctor.fields.val ∧
            ConstructorFieldsTyped target first.params result values := by
  partial_induct inductive.check_ctors_loop
  intro rec ih iter before seen shapes outcome after call state readings parameters resultRead
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining inductive.Ctor _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective call
    exact ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _, .refl _ _ _,
      List.prefix_refl _, .refl _, .refl _ _, rfl⟩, by simp [remaining]⟩
  | some ctor =>
    dsimp only at remaining
    rw [remaining] at readings
    obtain ⟨⟨checked, middle⟩, checking, call⟩ := bind_eq_ok call
    cases checked with
    | Err error => simp at call
    | Ok flag =>
      obtain ⟨current, firstGrowth, ⟨signature⟩, first, inferred, sort, openedClosure, recursiveClosure,
        reflexiveClosure, shapesClosure, values, tail, head, inference, opening, count, fields⟩ :=
        check_ctor_concrete_field_typing core readback gate state
          (readings ctor (by simp)) parameters resultRead checking
      have nextReadings : ∀ item ∈ next.slice.val.drop next.i,
          ExprReads middle.en.t middle.en.env noLocals item.d.ty (sources item) := by
        intro item member
        exact (readings item (by simp [member])).mono firstGrowth.reading
      have nextParameters : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal current parameter binder := by
        intro parameter member
        obtain ⟨binder, opened⟩ := parameters parameter member
        exact ⟨binder, opened.extend firstGrowth⟩
      have nextResult : ∃ level, LevelReads middle.en.env.name_keys middle.en.t.u.levels result level := by
        obtain ⟨level, reading⟩ := resultRead
        exact ⟨level, reading.mono firstGrowth.reading.names firstGrowth.reading.levels⟩
      rcases flag with ⟨reflexive, fieldShapes⟩
      cases reflexive <;> dsimp! only at call
      all_goals
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨target, lastGrowth, certificates⟩ :=
          ih _ _ _ _ _ _ call current nextReadings nextParameters nextResult
        refine ⟨target, firstGrowth.trans lastGrowth, ?_⟩
        rw [remaining]
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨⟨signature.mono lastGrowth.worldReading lastGrowth.world.toWorldExtends⟩,
            first, values, head, count, fields.mono lastGrowth⟩
        · simpa only [firstGrowth.frame.params] using certificates item member

/-- The actual complete constructor phase produces all signature sources and
all opened field-sort checks from its entry state, source readings and result
level. Neither per-constructor nor per-field certificates are inputs. -/
theorem check_ctors_concrete_field_typing
    {names before after ctors inds params levels result sourceNames reflexive}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (sources : inductive.Ctor → ConLeche.Expr)
    (readings : ∀ ctor ∈ ctors.val, ExprReads before.en.t before.en.env noLocals ctor.d.ty (sources ctor))
    (parameters : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal state parameter binder)
    (resultRead : ∃ level, LevelReads before.en.env.name_keys before.en.t.u.levels result level)
    (call : inductive.check_ctors before ctors inds params levels result sourceNames = ok (.Ok reflexive, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∀ ctor ∈ ctors.val,
        Nonempty (CheckedConstructorType target.world state.frame.params ctor.d.ty) ∧
        ∃ first values,
          Slice.index_usize inds 0#usize = ok first ∧
          values.val.length = first.params.val + ctor.fields.val ∧
          ConstructorFieldsTyped target first.params result values := by
  unfold inductive.check_ctors at call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at call
  simpa only [List.drop_zero] using check_ctors_loop_field_typing names core readback gate inds params levels
    sourceNames result sources _ _ _ _ _ _ call state (by simpa using readings) parameters resultRead

end Kernel.Proof.Inductive
