import Proof.Inductive.ConstructorScopes
import Proof.Inductive.SubstitutionInvariant
import Proof.Inductive.ConstructorMutations

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- The source-readable active telescope and complete invariants at a constructor-checking state. -/
structure ConstructorState (names : verified_arena.Arena env.NameKey) (checker : check.Checker) where
  world : World
  ghost : Ghost
  frame : Ctx
  context : List Spec.LocalDecl
  ambient : AmbientLocals context
  invariant : Inv world ghost frame names checker.en
  store : Terms.StoreInvariant checker.en.t checker.en.env ambient.assignment
  telescope : LocalContextReads checker.en.t checker.en.env checker.en.locals.val context

/-- Constructor checking appends syntax and active local declarations without changing installed declarations or existing source readings. -/
structure ConstructorStateExtension {names before after}
    (source : ConstructorState names before) (target : ConstructorState names after) : Prop where
  environment : after.en.env = before.en.env
  nodes : arenaData before.en.t.scope.nodes <+: arenaData after.en.t.scope.nodes
  levels : arenaData before.en.t.u.levels <+: arenaData after.en.t.u.levels
  world : TermsWorldExtends source.world target.world before.en.t after.en.t before.en.env
  context : source.context <+: target.context
  frame : FrameExtends source.frame target.frame
  issuance : EvaluatorIssuance source.ghost target.ghost before.en.s after.en.s
  depth : target.frame.depth = source.frame.depth

theorem ConstructorStateExtension.reading {names before after source target}
    (extension : @ConstructorStateExtension names before after source target) :
    ReadingExtends before.en.t after.en.t before.en.env after.en.env :=
  ⟨arenaExtends_of_prefix extension.nodes, arenaExtends_of_prefix extension.levels,
    by rw [extension.environment]; exact .refl _⟩

/-- The arena readings of a checker phase agree with its source and target worlds. -/
theorem ConstructorStateExtension.worldReading {names before after source target}
    (extension : @ConstructorStateExtension names before after source target) :
    ReadingExtends source.world.terms target.world.terms source.world.environment target.world.environment := by
  rw [← source.invariant.world.storage, ← target.invariant.world.storage,
    ← source.invariant.world.environment, ← target.invariant.world.environment]
  exact extension.reading

theorem ConstructorStateExtension.trans {names before middle after source current target}
    (first : @ConstructorStateExtension names before middle source current)
    (second : @ConstructorStateExtension names middle after current target) :
    ConstructorStateExtension source target := by
  have world : TermsWorldExtends current.world target.world middle.en.t after.en.t before.en.env := by
    simpa only [first.environment] using second.world
  have growth : ReadingExtends middle.en.t after.en.t before.en.env before.en.env :=
    ⟨arenaExtends_of_prefix second.nodes, arenaExtends_of_prefix second.levels, .refl _⟩
  exact ⟨second.environment.trans first.environment, first.nodes.trans second.nodes,
    first.levels.trans second.levels, first.world.trans world first.nodes first.levels growth,
    first.context.trans second.context,
    ⟨second.frame.params.trans first.frame.params,
      fun index declaration present => second.frame.locals _ _ (first.frame.locals _ _ present)⟩,
    first.issuance.trans second.issuance, second.depth.trans first.depth⟩

/-- Actual checks in a constructor state persist through its syntax, world and local-frame extension. -/
theorem ConstructorStateExtension.derives {names before after source target form}
    (extension : @ConstructorStateExtension names before after source target)
    (checked : Derives source.world source.frame form) : Derives target.world target.frame form :=
  extension.world.toWorldExtends.derives (inv_closed source.invariant) (checked.locals_mono extension.frame)

/-- A successful checker postcondition re-establishes the complete readable constructor state without changing its explicit telescope. -/
theorem constructorState_post {α names before after result Q}
    (state : ConstructorState names before)
    (post : @CheckerPost α state.world names state.ghost state.frame before.en
      (.Ok result, after.en) state.ambient.assignment Q) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      target.context = state.context ∧ Q target.world target.frame target.ghost
        (Rd.ofEngine names after.en) result := by
  obtain ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, storage, checked⟩ := post result rfl
  have targetTelescope : LocalContextReads after.en.t after.en.env after.en.locals.val state.context := by
    rw [locals]
    exact localContextReads_mono state.telescope
      ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, by rw [environment]; exact .refl _⟩
  let target : ConstructorState names after :=
    ⟨world, ghost, frame, state.context, state.ambient, valid,
      carry _ (by intro index bound; rfl) state.store, targetTelescope⟩
  exact ⟨target, ⟨environment, nodes, levels, extension, List.prefix_refl _, hf.extends_, storage.issuance, hf.depth⟩, rfl, checked⟩

theorem exprReads_context_prefix {terms environment before after handle expression}
    (reading : ExprReads terms environment (localTypes before) handle expression)
    (extension : before <+: after) : ExprReads terms environment (localTypes after) handle expression := by
  apply exprReads_assignment_mono reading
  intro index type assigned
  obtain ⟨declaration, entry, equal⟩ := Option.map_eq_some_iff.mp assigned
  obtain ⟨suffix, rfl⟩ := extension
  exact Option.map_eq_some_iff.mpr ⟨declaration,
    by simpa only [List.getElem?_append_left (List.getElem?_eq_some_iff.mp entry).1] using entry, equal⟩

/-- A handle reading an active value-free local of a constructor state, as its telescope binder. -/
def OpenedLocal {names checker} (state : ConstructorState names checker) (handle : U32) (binder : Local) : Prop :=
  ExprReads checker.en.t checker.en.env (localTypes state.context) handle binder.expr ∧
    state.context[binder.id]? = some ⟨binder.type, none⟩

theorem OpenedLocal.extend {names before after handle binder} {source : ConstructorState names before}
    {target : ConstructorState names after} (opened : OpenedLocal source handle binder)
    (extension : ConstructorStateExtension source target) : OpenedLocal target handle binder := by
  obtain ⟨reading, entry⟩ := opened
  refine ⟨exprReads_context_prefix (reading.mono extension.reading) extension.context, ?_⟩
  obtain ⟨tail, same⟩ := extension.context
  rw [← same, List.getElem?_append_left (List.getElem?_eq_some_iff.mp entry).1]
  exact entry

/-- Weak-head exposure preserves the constructor state and returns a reading in its active telescope. -/
theorem constructorState_whnf {names before after term result expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) term expression)
    (call : check.Checker.whnf before term = ok (.Ok result, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ expr, ExprReads after.en.t after.en.env (localTypes target.context) result expr := by
  obtain ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, storage, expr, resultRead, scopeBound, scopedTerm⟩ :=
    checker_whnf_scoped core readback call state.invariant state.ambient state.store.terms state.telescope
      reading state.invariant.store.rootEnv (by trivial) result rfl
  have targetTelescope : LocalContextReads after.en.t after.en.env after.en.locals.val state.context := by
    rw [locals]
    exact localContextReads_mono state.telescope
      ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, by rw [environment]; exact .refl _⟩
  let target : ConstructorState names after :=
    ⟨world, ghost, frame, state.context, state.ambient, valid,
      carry _ (by intro index bound; rfl) state.store, targetTelescope⟩
  exact ⟨target, ⟨environment, nodes, levels, extension, List.prefix_refl _, hf.extends_, storage.issuance, hf.depth⟩, expr, resultRead⟩

/-- Parameter inference preserves the constructor state and exposes its inferred type in the active telescope. -/
theorem constructorState_infer {names before after term checking result expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) term expression)
    (call : check.Checker.infer before term checking = ok (.Ok result, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ expr, ExprReads after.en.t after.en.env (localTypes target.context) result expr := by
  obtain ⟨target, extension, context, code, expr, typing, resultRead, readback⟩ := constructorState_post state
    (checker_infer_spec core readback call state.invariant (inv_closed state.invariant) state.ambient
      state.store.terms state.telescope state.invariant.store.rootEnv (by trivial)
      (checker_input_scoping_of_inv state.invariant state.telescope reading))
  exact ⟨target, extension, expr, by simpa only [context] using resultRead⟩

/-- Sort inference preserves its actual check, sort reduction and exported universe reading in the complete final constructor state. -/
theorem constructorState_infer_sort_checked {names before after term checking result expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (gate : Needs.NativeTermsFrame)
    (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) term expression)
    (call : check.Checker.infer_sort before term checking = ok (.Ok result, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∃ code level,
        InferD target.world target.frame (if checking then .full else .io) (.mk id []) term code ∧
        WhnfD target.world target.frame code (.sort (fun valuation => level.eval valuation)) ∧
        LevelReads after.en.env.name_keys after.en.t.u.levels result level := by
  obtain ⟨target, extension, _, checked⟩ := constructorState_post state
    (checker_infer_sort_spec core gate call state.invariant (inv_closed state.invariant) state.store.terms
      state.invariant.store.rootEnv (by trivial)
      (checker_input_scoping_of_inv state.invariant state.telescope reading))
  exact ⟨target, extension, checked⟩

/-- Sort inference preserves the constructor state at the actual requested checking grade. -/
theorem constructorState_infer_sort {names before after term checking result expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (gate : Needs.NativeTermsFrame)
    (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) term expression)
    (call : check.Checker.infer_sort before term checking = ok (.Ok result, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target := by
  obtain ⟨target, extension, _⟩ := constructorState_infer_sort_checked core gate state reading call
  exact ⟨target, extension⟩

/-- Parameter comparison preserves the constructor state with both operands read in its active telescope. -/
theorem constructorState_defeq {names before after left right result leftExpr rightExpr}
    (core : ∀ world, Needs.EvaluatorCore world names) (state : ConstructorState names before)
    (leftRead : ExprReads before.en.t before.en.env (localTypes state.context) left leftExpr)
    (rightRead : ExprReads before.en.t before.en.env (localTypes state.context) right rightExpr)
    (call : check.Checker.defeq before left right = ok (.Ok result, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target := by
  obtain ⟨target, extension, _⟩ := constructorState_post state
    (checker_defeq_terms_spec core call state.invariant (inv_closed state.invariant) state.store.terms
      state.invariant.store.rootEnv (by trivial)
      (checker_input_scoping_of_inv state.invariant state.telescope leftRead)
      (checker_input_scoping_of_inv state.invariant state.telescope rightRead))
  exact ⟨target, extension⟩

/-- Field allocation extends the state and exposes its exact new local reading. -/
theorem constructorState_local {names before after type handle expression}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) type expression)
    (call : check.Checker.local before type none = ok (handle, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ExprReads after.en.t after.en.env (localTypes target.context) handle
        (.fvar state.context.length expression) := by
  obtain ⟨world, extension, valid, store, telescope, resultRead⟩ :=
    checker_field_local_inv gate state.invariant state.ambient state.store state.telescope reading call
  obtain ⟨index, length, entries, interned, shape⟩ := checker_local_shape call
  obtain ⟨nodes, metadata, universes⟩ := Terms.node_prefix interned
  have environment : after.en.env = before.en.env := by rw [shape]
  let target : ConstructorState names after :=
    ⟨world, state.ghost, {state.frame with termLocals := after.en.locals.val},
      state.context ++ [⟨expression, none⟩], state.ambient.append ⟨expression, none⟩,
      valid, by simpa only [environment] using store, telescope⟩
  exact ⟨target, ⟨environment, nodes, by rw [universes], extension, List.prefix_append _ _,
    ⟨rfl, fun _ _ present => present⟩, by
      have storeEq : after.en.s = before.en.s := by rw [shape]
      simpa only [storeEq] using EvaluatorIssuance.refl state.ghost before.en.s, rfl⟩, resultRead⟩

/-- Local allocation appends a value-free local to the active telescope; its handle reads as that local. -/
theorem constructorState_local_opened {names before after type handle expression}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) type expression)
    (call : check.Checker.local before type none = ok (handle, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      target.context = state.context ++ [⟨expression, none⟩] ∧
      OpenedLocal target handle ⟨state.context.length, expression⟩ := by
  obtain ⟨world, extension, valid, store, telescope, resultRead⟩ :=
    checker_field_local_inv gate state.invariant state.ambient state.store state.telescope reading call
  obtain ⟨index, length, entries, interned, shape⟩ := checker_local_shape call
  obtain ⟨nodes, metadata, universes⟩ := Terms.node_prefix interned
  have environment : after.en.env = before.en.env := by rw [shape]
  let target : ConstructorState names after :=
    ⟨world, state.ghost, {state.frame with termLocals := after.en.locals.val},
      state.context ++ [⟨expression, none⟩], state.ambient.append ⟨expression, none⟩,
      valid, by simpa only [environment] using store, telescope⟩
  exact ⟨target, ⟨environment, nodes, by rw [universes], extension, List.prefix_append _ _,
    ⟨rfl, fun _ _ present => present⟩, by
      have storeEq : after.en.s = before.en.s := by rw [shape]
      simpa only [storeEq] using EvaluatorIssuance.refl state.ghost before.en.s, rfl⟩, rfl,
    resultRead, by simp [target]⟩

private theorem locallyScoped_lift {expression : ConLeche.Expr} {bound amount cutoff}
    (scopeBound : LocallyScoped bound expression) :
    LocallyScoped bound (expression.liftLooseBVars amount cutoff) := by
  induction expression generalizing cutoff <;> simp_all [ConLeche.Expr.liftLooseBVars, LocallyScoped]
  split <;> trivial

private theorem locallyScoped_subst {expression argument : ConLeche.Expr} {bound depth}
    (bodyScope : LocallyScoped bound expression) (argumentScope : LocallyScoped bound argument) :
    LocallyScoped bound (expression.instantiate1Lift argument depth) := by
  induction expression generalizing depth <;> simp_all [ConLeche.Expr.instantiate1Lift, LocallyScoped]
  repeat' split
  all_goals first | trivial | exact locallyScoped_lift argumentScope

/-- Positivity's actual body substitution preserves the state and its active result reading, using lifted substitution for open de Bruijn arguments. -/
theorem constructorState_subst {names before body argument result terms expression value}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) body expression)
    (input : ExprReads before.en.t before.en.env (localTypes state.context) argument value)
    (call : term.Terms.subst before.en.t body argument = ok (result, terms)) :
    ∃ target : ConstructorState names {en := {before.en with t := terms}},
      ConstructorStateExtension state target ∧
      ExprReads terms before.en.env (localTypes target.context) result (expression.instantiate1Lift value 0) := by
  obtain ⟨extension, valid, store, resultRead⟩ := checker_subst_inv gate state.invariant state.store
    (state.ambient.reads reading) (state.ambient.reads input) call
  obtain ⟨nodes, metadata, universes⟩ := subst_prefix call
  have growth : ReadingExtends before.en.t terms before.en.env before.en.env :=
    ⟨arenaExtends_of_prefix nodes, by rw [universes]; exact .refl _, .refl _⟩
  let target : ConstructorState names {en := {before.en with t := terms}} :=
    ⟨worldWithTerms state.world before.en terms, state.ghost, state.frame, state.context,
      state.ambient, valid, store, localContextReads_mono state.telescope growth⟩
  exact ⟨target, ⟨rfl, nodes, by rw [universes], extension, List.prefix_refl _, .refl _, .refl _ _, rfl⟩,
    state.ambient.active_reads resultRead (locallyScoped_subst
      (exprReads_locallyScoped state.telescope reading) (exprReads_locallyScoped state.telescope input))⟩

private theorem locallyScoped_many {expression : ConLeche.Expr} {arguments : List ConLeche.Expr} {bound depth}
    (bodyScope : LocallyScoped bound expression)
    (argumentScopes : ∀ argument ∈ arguments, LocallyScoped bound argument) :
    LocallyScoped bound (Terms.instantiateMany arguments depth expression) := by
  induction expression generalizing depth <;> simp_all [Terms.instantiateMany, LocallyScoped]
  repeat' split
  all_goals first | trivial | exact locallyScoped_lift (argumentScopes _ (List.getElem_mem _))

/-- Constructor telescope domain substitution preserves the readable state and its exact active source interpretation. -/
theorem constructorState_subst_many {names before body arguments result terms expression values}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) body expression)
    (inputs : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context)) arguments.val values)
    (call : term.Terms.subst_many before.en.t body arguments = ok (result, terms)) :
    ∃ target : ConstructorState names {en := {before.en with t := terms}},
      ConstructorStateExtension state target ∧
      ExprReads terms before.en.env (localTypes target.context) result (Terms.instantiateMany values 0 expression) := by
  obtain ⟨extension, valid, store, resultRead⟩ := checker_subst_many_inv gate state.invariant state.store
    (state.ambient.reads reading) (inputs.imp (fun _ _ input => state.ambient.reads input)) call
  obtain ⟨nodes, metadata, universes⟩ := subst_many_prefix call
  have growth : ReadingExtends before.en.t terms before.en.env before.en.env :=
    ⟨arenaExtends_of_prefix nodes, by rw [universes]; exact .refl _, .refl _⟩
  have scopes : ∀ value ∈ values, LocallyScoped state.context.length value := by
    have allScopes : ∀ {handles values},
        List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context)) handles values →
        ∀ value ∈ values, LocallyScoped state.context.length value := by
      intro handles values related
      induction related with
      | nil => simp
      | cons input tail ih =>
        intro value member
        rcases List.mem_cons.mp member with rfl | member
        · exact exprReads_locallyScoped state.telescope input
        · exact ih value member
    exact allScopes inputs
  let target : ConstructorState names {en := {before.en with t := terms}} :=
    ⟨worldWithTerms state.world before.en terms, state.ghost, state.frame, state.context,
      state.ambient, valid, store, localContextReads_mono state.telescope growth⟩
  exact ⟨target, ⟨rfl, nodes, by rw [universes], extension, List.prefix_refl _, .refl _, .refl _ _, rfl⟩,
    state.ambient.active_reads resultRead
      (locallyScoped_many (exprReads_locallyScoped state.telescope reading) scopes)⟩

private theorem exprReads_pi_parts {terms environment assignment handle domain body expression}
    (reading : ExprReads terms environment assignment handle expression)
    (stored : (arenaData terms.scope.nodes)[handle.val]? = some (.Pi domain body)) :
    ∃ a b, ExprReads terms environment assignment domain a ∧ ExprReads terms environment assignment body b := by
  obtain ⟨node, entry, shape⟩ := Terms.exprReads_node reading
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | pi domainRead bodyRead => exact ⟨_, _, domainRead, bodyRead⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Every accepted positivity check preserves the complete constructor state along its actual recursive path, including leaked local declarations and the substituted recursive body. A recursive result extends the binder handles by the value-free locals it opened, after every active local, and returns a family application readable in the final state. -/
theorem positive_constructorState (names : verified_arena.Arena env.NameKey)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (inds : Slice inductive.Ind) (params levels : Slice U32) :
    ∀ before term earlier xs outcome after,
      inductive.positive before term inds params levels earlier xs = ok (.Ok outcome, after) →
      ∀ state : ConstructorState names before, ∀ expression,
        ExprReads before.en.t before.en.env (localTypes state.context) term expression →
        ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
          ∀ family ys, outcome = some (family, ys) → ∃ fresh binders familyExpression,
            ys.val = xs.val ++ fresh ∧ List.Forall₂ (OpenedLocal target) fresh binders ∧
            (∀ binder ∈ binders, state.context.length ≤ binder.id) ∧
            ExprReads after.en.t after.en.env (localTypes target.context) family familyExpression := by
  intro before term earlier
  revert before term
  partial_induct inductive.positive
  intro rec ih before term xs outcome after call state expression reading
  dsimp only at call
  obtain ⟨⟨verdict, normalized⟩, normalization, call⟩ := bind_eq_ok call
  cases verdict with
  | Err error => simp at call
  | Ok result =>
    obtain ⟨current, chain, resultExpression, currentRead⟩ :=
      constructorState_whnf core readback state reading normalization
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    simp only [Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at call
    repeat' first
      | (guard_cursor_call call check.Checker.local
         obtain ⟨⟨handle, allocated⟩, allocation, call⟩ := bind_eq_ok call
         have stored := Terms.node_index (by assumption) current.store.terms.nodes
         simp only [U32.cast_Usize_val_eq] at stored
         obtain ⟨domainExpression, bodyExpression, domainRead, bodyRead⟩ := exprReads_pi_parts currentRead stored
         obtain ⟨allocatedState, allocationGrowth, allocatedContext, handleOpened⟩ :=
           constructorState_local_opened gate current domainRead allocation
         have handleAbove : state.context.length ≤ current.context.length := chain.context.length_le
         have bodyRead := exprReads_context_prefix (bodyRead.mono allocationGrowth.reading) allocationGrowth.context
         have chain := chain.trans allocationGrowth
         let current := allocatedState)
      | (guard_cursor_call call alloc.vec.Vec.push
         obtain ⟨pushedXs, pushXs, call⟩ := bind_eq_ok call)
      | (guard_cursor_call call Kernel.term.Terms.subst
         obtain ⟨⟨body, terms⟩, substitution, call⟩ := bind_eq_ok call
         obtain ⟨substitutedState, substitutionGrowth, substitutedRead⟩ :=
           constructorState_subst gate current bodyRead handleOpened.1 substitution
         have handleOpened := handleOpened.extend substitutionGrowth
         have chain := chain.trans substitutionGrowth
         let current := substitutedState)
      | (guard_cursor_call call inductive.ind_app
         obtain ⟨⟨application, inspected⟩, inspection, call⟩ := bind_eq_ok call
         have same := ind_app_checker_unchanged inspection
         subst inspected)
      | dependency_step call
    all_goals first
      | (guard_hyp substitutedRead : _
         obtain ⟨target, tail, recursive⟩ := ih _ _ _ _ _ call current _ substitutedRead
         refine ⟨target, chain.trans tail, ?_⟩
         intro family ys same
         obtain ⟨rest, binders, familyExpression, restEq, restOpened, restAbove, familyRead⟩ :=
           recursive family ys same
         refine ⟨handle :: rest, _ :: binders, familyExpression, ?_, .cons (handleOpened.extend tail) restOpened, ?_,
           familyRead⟩
         · rw [restEq, Levels.vec_push_val pushXs]
           simp
         · intro binder member
           rcases List.mem_cons.mp member with rfl | member
           · exact handleAbove
           · have grown := restAbove binder member
             have prefixLength : state.context.length ≤ current.context.length := chain.context.length_le
             omega)
      | (cases Result.ok_injective call
         refine ⟨current, chain, ?_⟩
         intro family ys same
         cases same
         all_goals exact ⟨[], [], resultExpression, by simp, .nil, by simp, currentRead⟩)
      | cases Result.ok_injective call

end Kernel.Proof.Inductive
