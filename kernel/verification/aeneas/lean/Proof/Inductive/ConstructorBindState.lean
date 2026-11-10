import Proof.Inductive.ConstructorState
import Proof.Inductive.ConstructorCallback
import Proof.Inductive.ConsecutiveLocals
import Proof.Inductive.CheckerBinding
import Proof.Inductive.ExportLevelInvariant
import Proof.Terms.IndexBound

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-! # Binder closure in constructor checking

Binding locals into a Π or λ telescope appends syntax only. It keeps the
checker's evaluator invariant and the constructor state, with the closed
term read over the binders' telescope. -/

private def CountBound (t : term.Terms) : Prop :=
  ArenaWF t.scope.nodes ∧ (arenaData t.scope.nodes).length ≤ U32.max

private theorem node_bound {t t' node result} (bounded : CountBound t)
    (call : term.Terms.node t node = ok (result, t')) : CountBound t' :=
  ⟨Terms.public_node_arena_wf bounded.1 call, Terms.node_count_bound bounded.1 bounded.2 call⟩

private theorem bind_loop1_bound (v : alloc.vec.Vec (U32 × Option U32)) (lambda : Bool) :
    ∀ iter t body out, check.Checker.bind_loop1 iter t v body lambda = ok out → CountBound t → CountBound out.1 := by
  partial_induct check.Checker.bind_loop1
  intro rec ih iter t body out call bounded
  dsimp only at call
  obtain ⟨⟨item, next⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none => cases Result.ok_injective call; exact bounded
  | some handle =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at call
    obtain ⟨node, _, call⟩ := bind_eq_ok call
    cases node
    case Free index =>
      try dsimp only at call
      obtain ⟨⟨abstracted, terms⟩, abstraction, call⟩ := bind_eq_ok call
      have abstractedBound := Terms.abstract_free_count_bound bounded.1 bounded.2 abstraction
      try dsimp only at call
      try simp only [lift, bind_ok] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      try dsimp only at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      try dsimp only at call
      obtain ⟨⟨closed, terms'⟩, construction, call⟩ := bind_eq_ok call
      try dsimp only at call
      exact ih _ _ _ _ call (node_bound abstractedBound construction)
    all_goals simp at call

private theorem bind_loop0_bound (environment : env.Environment) (store : nbe.Store) (params : alloc.vec.Vec U32)
    (locals : alloc.vec.Vec (U32 × Option U32)) (scope : U32) (known : nbe.Known) (eager : Bool) (d depth : U32)
    (probe : Option U32) (exhausted aborted : Bool) (lambda : Bool) (first last first' last' lo : U32) :
    ∀ iter t body out, check.Checker.bind_loop0 iter t environment store params locals scope known eager d depth probe
      exhausted aborted body lambda first last first' last' lo = ok out → CountBound t → CountBound out.1 := by
  partial_induct check.Checker.bind_loop0
  intro rec ih iter t body out call bounded
  dsimp only at call
  obtain ⟨⟨item, next⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none => cases Result.ok_injective call; exact bounded
  | some index =>
    try simp only [lift, bind_ok] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    try dsimp only at call
    obtain ⟨⟨terms, type'⟩, abstraction, call⟩ := bind_eq_ok call
    have abstractedBound : CountBound terms := by
      split at abstraction
      · obtain ⟨_, _, abstraction⟩ := bind_eq_ok abstraction
        obtain ⟨⟨abstracted, terms''⟩, ranged, abstraction⟩ := bind_eq_ok abstraction
        cases Result.ok_injective abstraction
        exact Terms.abstract_range_count_bound bounded.1 bounded.2 ranged
      · cases Result.ok_injective abstraction
        exact bounded
    try dsimp only at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    try dsimp only at call
    obtain ⟨⟨closed, terms'⟩, construction, call⟩ := bind_eq_ok call
    try dsimp only at call
    exact ih _ _ _ _ call (node_bound abstractedBound construction)

/-- Binder closure keeps the syntax representation and the reserved source-index bound. -/
theorem checker_bind_count_bound {before after vars body lambda closed}
    (bounded : ArenaWF before.en.t.scope.nodes ∧ (arenaData before.en.t.scope.nodes).length ≤ U32.max)
    (call : check.Checker.bind before vars body lambda = ok (closed, after)) :
    ArenaWF after.en.t.scope.nodes ∧ (arenaData after.en.t.scope.nodes).length ≤ U32.max := by
  have bounded' : CountBound before.en.t := bounded
  suffices goal : CountBound after.en.t from goal
  unfold check.Checker.bind at call
  obtain ⟨firstVar, _, call⟩ := bind_eq_ok call
  obtain ⟨lastVar, _, call⟩ := bind_eq_ok call
  have fallback : ∀ s, s = Sum.inl () →
      (match s with
        | Sum.inl _ => do
          let i ← core.slice.Slice.iter vars
          let iter ← core.iter.traits.iterator.Iterator.rev.trait_default
            (core.iter.traits.iterator.IteratorSliceIter U32)
            (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U32) i
          let (t, body1) ← check.Checker.bind_loop1 iter before.en.t before.en.locals body lambda
          ok (body1, ({ en := { before.en with t } } : check.Checker))
        | Sum.inr p => ok p) = ok (closed, after) → CountBound after.en.t := by
    intro s same run
    subst same
    dsimp only at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨terms, closed'⟩, loop, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact bind_loop1_bound _ _ _ _ _ _ loop bounded'
  obtain ⟨chosen, choice, call⟩ := bind_eq_ok call
  cases firstVar with
  | none =>
    cases Result.ok_injective choice
    exact fallback _ rfl call
  | some first =>
    dsimp only at choice
    obtain ⟨inner, innerCall, choice⟩ := bind_eq_ok choice
    cases lastVar with
    | none =>
      cases Result.ok_injective innerCall
      cases Result.ok_injective choice
      exact fallback _ rfl call
    | some last =>
      dsimp only at innerCall
      obtain ⟨consecutive, _, innerCall⟩ := bind_eq_ok innerCall
      cases consecutive with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at innerCall
        cases Result.ok_injective innerCall
        cases Result.ok_injective choice
        exact fallback _ rfl call
      | true =>
        simp only [↓reduceIte] at innerCall
        obtain ⟨lo, _, innerCall⟩ := bind_eq_ok innerCall
        obtain ⟨hi, _, innerCall⟩ := bind_eq_ok innerCall
        obtain ⟨⟨abstracted, terms⟩, ranged, innerCall⟩ := bind_eq_ok innerCall
        have rangedBound := Terms.abstract_range_count_bound bounded.1 bounded.2 ranged
        try dsimp only at innerCall
        try simp only [lift, bind_ok] at innerCall
        obtain ⟨_, _, innerCall⟩ := bind_eq_ok innerCall
        obtain ⟨_, _, innerCall⟩ := bind_eq_ok innerCall
        obtain ⟨⟨terms', closed'⟩, loop, innerCall⟩ := bind_eq_ok innerCall
        try dsimp only at innerCall
        cases Result.ok_injective innerCall
        cases Result.ok_injective choice
        cases Result.ok_injective call
        exact bind_loop0_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop rangedBound

private theorem meta_eq_of_reads {m m' : scope_backend.Meta} {x : ConLeche.Expr}
    (first : Terms.MetaReads m x) (second : Terms.MetaReads m' x) : m = m' := by
  rcases m with ⟨loose, mask, free, polymorphic⟩
  rcases m' with ⟨loose', mask', free', polymorphic'⟩
  have sameLoose : loose = loose' := UScalar.eq_of_val_eq (first.loose.trans second.loose.symm)
  have sameMask : mask = mask' := by
    have bits : mask.bv = mask'.bv := first.mask.trans second.mask.symm
    rcases mask with ⟨maskBits⟩
    rcases mask' with ⟨maskBits'⟩
    change maskBits = maskBits' at bits
    rw [bits]
  have sameFree : free = free' := UScalar.eq_of_val_eq (first.free.trans second.free.symm)
  have samePolymorphic : polymorphic = polymorphic' := first.polymorphic.trans second.polymorphic.symm
  subst sameLoose sameMask sameFree samePolymorphic
  rfl

/-- Metadata is determined by the readings of its nodes, so appending syntax keeps the existing metadata. -/
theorem meta_prefix_of_reads {t t' environment environment' locals}
    (before : Terms.TermsWF t environment locals) (after : Terms.TermsWF t' environment' locals)
    (growth : ReadingExtends t t' environment environment')
    (bound : (arenaData t.scope.nodes).length ≤ U32.max) :
    arenaData t.scope.meta <+: arenaData t'.scope.meta := by
  apply prefix_of_arenaExtends
  intro i m found
  have below : i < (arenaData t.scope.nodes).length := by
    rw [before.lengths]
    exact (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨node, nodeAt⟩ : ∃ node, (arenaData t.scope.nodes)[i]? = some node :=
    ⟨_, List.getElem?_eq_getElem below⟩
  let handle : U32 := U32.ofNatCore i (by scalar_tac)
  have handleVal : handle.val = i := U32.ofNatCore_val_eq _
  obtain ⟨x, reading⟩ := before.reads handle node (by rw [handleVal]; exact nodeAt)
  have read := before.metadata handle x m reading (by rw [handleVal]; exact found)
  have nodeAt' := growth.nodes _ _ nodeAt
  have below' : i < (arenaData t'.scope.meta).length := by
    rw [← after.lengths]
    exact (List.getElem?_eq_some_iff.mp nodeAt').1
  obtain ⟨m', found'⟩ : ∃ m', (arenaData t'.scope.meta)[i]? = some m' := ⟨_, List.getElem?_eq_getElem below'⟩
  have read' := after.metadata handle x m' (reading.mono growth) (by rw [handleVal]; exact found')
  rw [found', meta_eq_of_reads read' read]

/-- The local types of a binder telescope, as its readings determine them. -/
noncomputable def binderTypes (binders : List Local) (n : Nat) : ConLeche.Expr :=
  ((binders.find? (fun binder => binder.id == n)).map Local.type).getD (.sort .zero)

theorem binderTypes_agree {t environment locals context vars binders}
    (readings : List.Forall₂ (BinderReading t environment locals context) vars binders) :
    ∀ binder ∈ binders, binderTypes binders binder.id = binder.type := by
  intro binder member
  obtain ⟨found, foundEq⟩ : ∃ found, binders.find? (fun b => b.id == binder.id) = some found :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨binder, member, by simp⟩)
  have foundMember := List.mem_of_find?_eq_some foundEq
  have sameId : found.id = binder.id := by simpa using List.find?_some foundEq
  obtain ⟨handle, handleMember, handleRead⟩ := forall₂_mem_right readings member
  obtain ⟨foundHandle, foundHandleMember, foundRead⟩ := forall₂_mem_right readings foundMember
  obtain ⟨var, _, _, idEq, _, typed, _, _⟩ := handleRead
  obtain ⟨var', _, _, idEq', _, typed', _, _⟩ := foundRead
  have sameVar : var' = var := UScalar.eq_of_val_eq (by omega)
  subst sameVar
  simp only [binderTypes, foundEq, Option.map_some, Option.getD_some]
  exact Option.some.inj (typed'.symm.trans typed)

private theorem fvar_reads {t environment locals handle n type}
    (reading : ExprReads t environment locals handle (.fvar n type)) :
    ∃ var : U32, var.val = n ∧ (arenaData t.scope.nodes)[handle.val]? = some (.Free var) ∧ locals var = some type := by
  generalize same : ConLeche.Expr.fvar n type = x at reading
  cases reading with
  | free stored typed =>
    simp only [ConLeche.Expr.fvar.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨_, rfl, stored, typed⟩
  | _ => cases same

/-- An opened local reads as a binder of the checker's local context under the ambient assignment. -/
theorem OpenedLocal.binderReading {names checker handle binder} {state : ConstructorState names checker}
    (opened : OpenedLocal state handle binder) :
    BinderReading checker.en.t checker.en.env state.ambient.assignment checker.en.locals handle binder := by
  obtain ⟨reading, entry⟩ := opened
  obtain ⟨var, varEq, stored, typed⟩ := fvar_reads (by simpa only [Local.expr] using reading)
  have below : var.val < state.context.length := by
    rw [varEq]
    exact (List.getElem?_eq_some_iff.mp entry).1
  have localsBelow : var.val < checker.en.locals.val.length := by
    rw [state.telescope.1]
    exact below
  have localEntry : checker.en.locals.val[var.val]? = some checker.en.locals.val[var.val] :=
    List.getElem?_eq_getElem localsBelow
  have contextEntry : state.context[var.val]? = some ⟨binder.type, none⟩ := by rw [varEq]; exact entry
  obtain ⟨typeRead, _, _⟩ := state.telescope.2 var.val _ _ localEntry contextEntry
  refine ⟨var, checker.en.locals.val[var.val].1, checker.en.locals.val[var.val].2, varEq.symm, stored, ?_, ?_,
    state.ambient.reads (exprReads_context_prefix typeRead (List.take_prefix _ _))⟩
  · simp only [AmbientLocals.assignment, state.ambient.agrees _ _ typed]
  · exact localEntry

private theorem binder_handles_bound {t environment locals context vars binders}
    (readings : List.Forall₂ (BinderReading t environment locals context) vars binders)
    (distinct : (binders.map Local.id).Nodup) : vars.length ≤ (arenaData t.scope.nodes).length := by
  let f : U32 → Nat := fun handle =>
    match (arenaData t.scope.nodes)[handle.val]? with
    | some (.Free var) => var.val
    | _ => 0
  have facts : vars.map f = binders.map Local.id ∧ ∀ handle ∈ vars, handle.val < (arenaData t.scope.nodes).length := by
    clear distinct
    induction readings with
    | nil => simp
    | cons reading _ ih =>
      obtain ⟨var, _, _, idEq, stored, _⟩ := reading
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, ih.1, idEq, f, stored]
      · intro handle member
        rcases List.mem_cons.mp member with rfl | member
        · exact (List.getElem?_eq_some_iff.mp stored).1
        · exact ih.2 handle member
  have handles : vars.Nodup := List.Nodup.of_map f (facts.1 ▸ distinct)
  have values : (vars.map (·.val)).Nodup := handles.map (fun a b same => UScalar.eq_of_val_eq same)
  have inside : vars.map (·.val) ⊆ List.range (arenaData t.scope.nodes).length := by
    intro n member
    obtain ⟨handle, handleMember, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (facts.2 handle handleMember)
  simpa using (values.subperm inside).length_le

/-- Binder closure over readable locals, with the reserved source-index bound standing in for a bound on the binder count: consecutive locals are distinct syntax nodes. -/
theorem checker_bind_spec_counted {before after vars handle out lambda locals expr binders}
    (types : Nat → ConLeche.Expr)
    (hi : Levels.NamesInjective before.en.env.name_keys)
    (hw : Terms.StoreInvariant before.en.t before.en.env locals)
    (hr : ExprReads before.en.t before.en.env locals handle expr)
    (count : (arenaData before.en.t.scope.nodes).length ≤ U32.max)
    (readings : List.Forall₂ (BinderReading before.en.t before.en.env locals before.en.locals) vars.val binders)
    (agreement : ∀ binder ∈ binders, types binder.id = binder.type)
    (h : check.Checker.bind before vars handle lambda = ok (out, after)) :
    after = {en := {before.en with t := after.en.t}} ∧
    Terms.StoreInvariant after.en.t before.en.env locals ∧
    ReadingExtends before.en.t after.en.t before.en.env before.en.env ∧
    ExprReads after.en.t before.en.env locals out
      (if lambda then bindLambda binders expr else bindPi binders expr) := by
  by_cases bounded : vars.val.length ≤ U32.max
  · exact checker_bind_spec types hi hw hr bounded readings agreement h
  have accepted := h
  unfold check.Checker.bind at h
  simp only [core.slice.Slice.first, core.slice.Slice.last, bind_ok] at h
  have nonempty : 0 < vars.val.length := by omega
  have binderNonempty : 0 < binders.length := by rw [← readings.length_eq]; exact nonempty
  have first : vars.val.head? = some (vars.val[0]'nonempty) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem nonempty]
  have last : vars.val.getLast? = some (vars.val[vars.val.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp only [first, last, bind_ok] at h
  simp only [Aeneas.Std.bind_assoc, bind_ok] at h
  obtain ⟨flag, hc, h⟩ := bind_eq_ok h
  cases flag with
  | false => exact checker_bind_nonconsecutive_spec hi hw hr readings hc accepted
  | true =>
    exfalso
    have ids := checker_consecutive_spec readings hw.terms.nodes binderNonempty hc
    have distinct : (binders.map Local.id).Nodup := by
      unfold List.Nodup
      apply List.pairwise_iff_getElem.mpr
      intro i j hi' hj' lt
      simp only [List.getElem_map]
      rw [ids i (by simpa using hi'), ids j (by simpa using hj')]
      omega
    have handles := binder_handles_bound readings distinct
    omega

/-- Binder closure over opened locals keeps the constructor state and reads the closed term over the binders' telescope. -/
theorem constructorState_bind {names before after vars body lambda closed binders expression}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) body expression)
    (opened : List.Forall₂ (OpenedLocal state) vars.val binders)
    (call : check.Checker.bind before vars body lambda = ok (closed, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      target.context = state.context ∧
      ExprReads after.en.t after.en.env state.ambient.assignment closed
        (if lambda then bindLambda binders expression else bindPi binders expression) := by
  have readings := opened.imp (fun _ _ entry => entry.binderReading)
  have viewBound := state.invariant.termStore.choose_spec.2.2.2.2
  obtain ⟨shape, store, growth, closedRead⟩ := checker_bind_spec_counted (binderTypes binders)
    state.invariant.world.namesInjective state.store (state.ambient.reads reading) viewBound readings
    (binderTypes_agree readings) call
  have count := checker_bind_count_bound ⟨state.store.terms.nodes, viewBound⟩ call
  have nodes := prefix_of_arenaExtends growth.nodes
  have levels := prefix_of_arenaExtends growth.levels
  have metas := meta_prefix_of_reads state.store.terms store.terms growth viewBound
  obtain ⟨extension, valid⟩ := inv_withTerms gate state.invariant nodes metas levels store.terms count.2
  have engine : after.en = {before.en with t := after.en.t} := by rw [shape]
  let target : ConstructorState names after :=
    ⟨worldWithTerms state.world before.en after.en.t, state.ghost, state.frame, state.context, state.ambient,
      by rw [engine]; exact valid, by rw [engine]; exact store,
      by rw [engine]; exact localContextReads_mono state.telescope growth⟩
  refine ⟨target, ⟨by rw [engine], nodes, levels, extension, List.prefix_refl _, .refl _, ?_, rfl⟩, rfl, ?_⟩
  · have storeEq : after.en.s = before.en.s := by rw [engine]
    simpa only [storeEq] using EvaluatorIssuance.refl state.ghost before.en.s
  · have environmentEq : after.en.env = before.en.env := by rw [engine]
    rw [environmentEq]
    exact closedRead

theorem ConstructorStateExtension.refl {names checker} (state : ConstructorState names checker) :
    ConstructorStateExtension state state :=
  ⟨rfl, List.prefix_refl _, List.prefix_refl _, .refl _ _ _, List.prefix_refl _, .refl _, .refl _ _, rfl⟩

/-- A recursive field's shape closes positivity's family application over the opened locals and positivity's argument locals, keeping the constructor state. -/
theorem constructor_field_bind {names positive allocated after opened family arguments closed openedBinders
    argumentBinders familyExpression} {binders : alloc.vec.Vec U32}
    (gate : Needs.NativeTermsFrame) {positiveState : ConstructorState names positive}
    (allocatedState : ConstructorState names allocated)
    (allocationGrowth : ConstructorStateExtension positiveState allocatedState)
    (openedLocals : List.Forall₂ (OpenedLocal allocatedState) opened openedBinders)
    (argumentLocals : List.Forall₂ (OpenedLocal positiveState) arguments argumentBinders)
    (familyRead : ExprReads positive.en.t positive.en.env (localTypes positiveState.context) family familyExpression)
    (bindersEq : binders.val = opened ++ arguments)
    (closing : check.Checker.bind allocated binders.deref family false = ok (closed, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension allocatedState target := by
  have bindersOpened : List.Forall₂ (OpenedLocal allocatedState) binders.deref.val
      (openedBinders ++ argumentBinders) := by
    have values : binders.deref.val = opened ++ arguments := by
      simpa [alloc.vec.Vec.deref] using bindersEq
    rw [values]
    exact List.rel_append openedLocals (argumentLocals.imp fun _ _ entry => entry.extend allocationGrowth)
  obtain ⟨target, closingGrowth, _, _⟩ := constructorState_bind gate allocatedState
    (exprReads_context_prefix (familyRead.mono allocationGrowth.reading) allocationGrowth.context)
    bindersOpened closing
  exact ⟨target, closingGrowth⟩

/-- Both successful constructor-callback branches preserve the complete readable state and return a handle reading an opened local: a block parameter or the new field local. A recursive field's shape closes its family application over the opened locals and positivity's argument locals. -/
theorem constructor_callback_state {names before after np params opened result inds levels recursiveFields sourceNames
    flag shapes position domain handle closure back back1 back2 back3 expression openedBinders}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (domainRead : ExprReads before.en.t before.en.env (localTypes state.context) domain expression)
    (parameters : ∀ parameter ∈ params.val, ∃ binder, OpenedLocal state parameter binder)
    (openedLocals : List.Forall₂ (OpenedLocal state) opened.val openedBinders)
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, opened, result, inds, levels, recursiveFields, sourceNames, flag, shapes) (before, position, domain) =
        ok (.Ok (some handle), after, closure, back, back1, back2, back3)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ binder, OpenedLocal target handle binder := by
  by_cases below : position.val < np.val
  · obtain ⟨type, inferred, selected, inference, comparison⟩ := constructor_callback_parameter_calls below call
    have member : handle ∈ params.val := by
      have entry : params.val[position.val]? = some handle := by
        unfold Slice.index_usize at selected
        split at selected <;> simp_all
      obtain ⟨bound, equal⟩ := List.getElem?_eq_some_iff.mp entry
      rw [← equal]
      exact List.getElem_mem bound
    obtain ⟨binder, parameterOpened⟩ := parameters handle member
    obtain ⟨inferredState, inferenceGrowth, typeExpr, typeRead⟩ :=
      constructorState_infer core readback state parameterOpened.1 inference
    have domainRead := exprReads_context_prefix (domainRead.mono inferenceGrowth.reading) inferenceGrowth.context
    obtain ⟨target, comparisonGrowth⟩ := constructorState_defeq core inferredState domainRead typeRead comparison
    have extension := inferenceGrowth.trans comparisonGrowth
    exact ⟨target, extension, binder, parameterOpened.extend extension⟩
  · obtain ⟨level, sorted, positive, shape, allocated, sorting, _, positivity, allocation, shaped⟩ :=
      constructor_callback_field_calls (Nat.le_of_not_lt below) call
    obtain ⟨sortedState, sortingGrowth⟩ := constructorState_infer_sort core gate state domainRead sorting
    have sortedRead := exprReads_context_prefix (domainRead.mono sortingGrowth.reading) sortingGrowth.context
    obtain ⟨positiveState, positivityGrowth, recursive⟩ :=
      positive_constructorState names core readback gate inds params levels _ _ _ _ _ _ positivity sortedState _
        sortedRead
    have positiveRead := exprReads_context_prefix (sortedRead.mono positivityGrowth.reading) positivityGrowth.context
    obtain ⟨allocatedState, allocationGrowth, _, handleOpened⟩ :=
      constructorState_local_opened gate positiveState positiveRead allocation
    rcases shaped with ⟨_, same, _⟩ | ⟨family, xs, binders, closed, outcome, bindersEq, closing, _⟩
    · subst same
      exact ⟨allocatedState, (sortingGrowth.trans positivityGrowth).trans allocationGrowth, _, handleOpened⟩
    · have chain := (sortingGrowth.trans positivityGrowth).trans allocationGrowth
      obtain ⟨fresh, freshBinders, familyExpression, xsEq, freshOpened, _, familyRead⟩ := recursive family xs outcome
      obtain ⟨target, closingGrowth⟩ := constructor_field_bind gate allocatedState allocationGrowth
        (openedLocals.imp fun _ _ entry => entry.extend chain) freshOpened familyRead
        (by simpa [alloc.vec.Vec.new, xsEq] using bindersEq) closing
      exact ⟨target, chain.trans closingGrowth, _, handleOpened.extend closingGrowth⟩

/-- Constructor callbacks retain their parameter slice. -/
theorem constructor_callback_parameters {before after np params opened result inds levels recursiveFields sourceNames flag
    shapes position domain handle closure back back1 back2 back3}
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut11CheckerUsizeU32ResultOptionU32Error.call_mut
      (np, params, opened, result, inds, levels, recursiveFields, sourceNames, flag, shapes) (before, position, domain) =
        ok (.Ok (some handle), after, closure, back, back1, back2, back3)) : closure.2.1 = params := by
  obtain ⟨_, _, _, _, same, _⟩ := constructor_callback_closure call
  rw [same]

end Kernel.Proof.Inductive
