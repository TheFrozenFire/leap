import Proof.Inductive.ConstructorState
import Proof.Inductive.CheckingEvidence
import Proof.Inductive.IndependentPositive
import Proof.Inductive.Independence
import Proof.Inductive.FamilyApplication

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-! # Positivity from the executed check

An accepted `inductive.positive` run is an `IndependentPositive` derivation in
the interpreted checking phase. Each weak-head step is the checker's actual
reduction; occurrence, independence and family recognition are the executed
syntax scans. The weak-head results' local support is the premise
`ConstructorWhnfSupport`. -/

theorem LocalSupport.mono {allowed allowed' : List Nat} (sub : ∀ i ∈ allowed, i ∈ allowed') :
    ∀ {e : ConLeche.Expr}, LocalSupport allowed e → LocalSupport allowed' e := by
  intro e
  induction e <;> simp_all [LocalSupport]

theorem LocalSupport.instantiate1 {allowed : List Nat} {v : ConLeche.Expr} (value : LocalSupport allowed v) :
    ∀ {b : ConLeche.Expr} (k : Nat), LocalSupport allowed b → LocalSupport allowed (b.instantiate1 v k) := by
  intro b
  induction b with
  | bvar i =>
    intro k _
    simp only [ConLeche.Expr.instantiate1]
    split
    · exact value
    · split <;> trivial
  | _ => intro k support; simp_all [ConLeche.Expr.instantiate1, LocalSupport]

/-- **The weak-head results of constructor checking stay within their inputs' locals**: a checker reduction of an expression supported in `allowed`, whose locals carry no values and have types supported in `allowed`, reads back to an expression supported in `allowed`. -/
def ConstructorWhnfSupport (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ (before after : check.Checker) term result (state : ConstructorState names before)
    (target : ConstructorState names after) expression resultExpr (allowed : List Nat),
    check.Checker.whnf before term = ok (.Ok result, after) →
    ConstructorStateExtension state target →
    ExprReads before.en.t before.en.env (localTypes state.context) term expression →
    ExprReads after.en.t after.en.env (localTypes target.context) result resultExpr →
    (∀ i ∈ allowed, ∃ type, state.context[i]? = some ⟨type, none⟩ ∧ LocalSupport allowed type) →
    LocalSupport allowed expression → LocalSupport allowed resultExpr

/-- The checker's weak-head call extends the constructor state, keeps its frame depth, and is an interpreted weak-head step in every active telescope of the state supporting its input and result. -/
theorem constructorState_whnf_interpreted {names before after term result expression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) term expression)
    (call : check.Checker.whnf before term = ok (.Ok result, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      target.frame.depth = state.frame.depth ∧
      ∃ resultExpr, ExprReads after.en.t after.en.env (localTypes target.context) result resultExpr ∧
        ∀ active : List Local, (∀ binder ∈ active, state.context[binder.id]? = some ⟨binder.type, none⟩) →
          state.frame.depth = 0 →
          LocalSupport (active.map Local.id) expression → LocalSupport (active.map Local.id) resultExpr →
          (Checking.interpretation before.en.env state.frame.params).whnf active expression resultExpr := by
  obtain ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, storage, exposed⟩ :=
    checker_whnf_spec core readback call state.invariant (inv_closed state.invariant) state.ambient state.store.terms
      state.telescope state.invariant.store.rootEnv (by trivial)
      (checker_input_scoping_of_inv state.invariant state.telescope reading) result rfl
  dsimp only at environment locals nodes levels wf exposed
  have growth : ReadingExtends before.en.t after.en.t before.en.env after.en.env :=
    ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, by rw [environment]; exact .refl _⟩
  have targetTelescope : LocalContextReads after.en.t after.en.env after.en.locals.val state.context := by
    rw [locals]
    exact localContextReads_mono state.telescope growth
  let target : ConstructorState names after :=
    ⟨world, ghost, frame, state.context, state.ambient, valid,
      carry _ (by intro index bound; rfl) state.store, targetTelescope⟩
  have targetExtension : ConstructorStateExtension state target :=
    ⟨environment, nodes, levels, extension, List.prefix_refl _, hf.extends_, storage.issuance⟩
  rcases exposed with same | ⟨value, normal, expr, evaluation, reduction, resultRead, reification⟩
  · subst same
    refine ⟨target, targetExtension, hf.depth, expression, reading.mono growth, ?_⟩
    intro active activeTypes depth support _
    have judged := (CodeCheckingFrame.ofInv valid (hf.depth.trans depth) rfl targetTelescope activeTypes).whnf_identity
      support (reading.mono growth)
    simpa only [environment, hf.extends_.params] using judged
  · refine ⟨target, targetExtension, hf.depth, expr, resultRead, ?_⟩
    intro active activeTypes depth support resultSupport
    have judged := (CodeCheckingFrame.ofInv valid (hf.depth.trans depth) rfl targetTelescope activeTypes).whnf
      support resultSupport (reading.mono growth) evaluation reduction reification
    simpa only [environment, hf.extends_.params] using judged

/-- Field-style allocation extends the state by exactly one value-free local declaration and keeps the engine depth. -/
theorem constructorState_local_exact {names before after type handle expression}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) type expression)
    (call : check.Checker.local before type none = ok (handle, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      target.context = state.context ++ [⟨expression, none⟩] ∧ after.en.d = before.en.d ∧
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
      simpa only [storeEq] using EvaluatorIssuance.refl state.ghost before.en.s⟩, rfl, by rw [shape], resultRead⟩

private abbrev positiveNameIterator :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter inductive.Ind)
    inductive.positive.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32

private theorem collect_positive_names_loop :
    ∀ iter acc out, alloc.vec.FromIteratorVec.iterToList positiveNameIterator iter acc = ok out →
      out = acc.reverse ++ (iter.iter.slice.val.drop iter.iter.i).map (·.d.name) := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro rec ih iter acc out h
  dsimp only at h
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
    StdModel.mapIterator StdModel.mapNext at h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok,
      inductive.positive.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32.call_mut] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [bind_ok] at h
    change rec ⟨{ iter.iter with i := iter.iter.i + 1 }, ()⟩
      (iter.iter.slice.val[iter.iter.i].d.name :: acc) = ok out at h
    have hi := ih _ _ _ h
    rw [List.drop_eq_getElem_cons hbound, List.map_cons]
    simpa [List.reverse_cons, List.append_assoc] using hi
  · simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    have hi : iter.iter.slice.val.length ≤ iter.iter.i := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hi]

private theorem positive_names_spec {inds : Slice inductive.Ind} {names : alloc.vec.Vec U32}
    (h : core.iter.traits.iterator.Iterator.collect.default positiveNameIterator
      (core.iter.traits.collect.FromIteratorVec U32) ⟨⟨inds, 0⟩, ()⟩ = ok names) :
    (alloc.vec.Vec.deref names).val = inds.val.map (·.d.name) := by
  unfold core.iter.traits.iterator.Iterator.collect.default
    core.iter.traits.collect.FromIteratorVec alloc.vec.FromIteratorVec.from_iter at h
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at h
  obtain ⟨list, collection, h⟩ := bind_eq_ok h
  have order := collect_positive_names_loop _ _ _ collection
  split at h
  · cases Result.ok_injective h; simpa [alloc.vec.Vec.deref] using order
  · simp at h

private theorem context_prefix_entry {context context' : List Spec.LocalDecl} (extension : context <+: context')
    {i : Nat} {d} (entry : context[i]? = some d) : context'[i]? = some d := by
  obtain ⟨suffix, rfl⟩ := extension
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp entry).1]
  exact entry

/-- The readings a positivity run carries along its recursion, at one constructor state. -/
structure PositiveContext (names : verified_arena.Arena env.NameKey) {checker : check.Checker}
    (state : ConstructorState names checker) (environment : env.Environment) (parameters : List ConLeche.Name)
    (params levels earlier : Slice U32) (levelValues : List ConLeche.Level) (paramValues : List ConLeche.Expr)
    (avoid : List Nat) (active : List Local) : Prop where
  environment_eq : checker.en.env = environment
  params_eq : state.frame.params = parameters
  depth : checker.en.d.val = 0
  activeTypes : ∀ binder ∈ active, state.context[binder.id]? = some ⟨binder.type, none⟩
  typesSupported : ∀ binder ∈ active, LocalSupport (active.map Local.id) binder.type
  levelReads : List.Forall₂ (LevelReads environment.name_keys checker.en.t.u.levels) levels.val levelValues
  paramReads : List.Forall₂ (ExprReads checker.en.t environment (localTypes state.context)) params.val paramValues
  earlierReads : ∀ a ∈ avoid, ∃ field ∈ earlier.val, ∃ type,
    ExprReads checker.en.t environment (localTypes state.context) field (.fvar a type)

theorem PositiveContext.extend {names before after environment parameters params levels earlier levelValues paramValues
    avoid active} {source : ConstructorState names before} {target : ConstructorState names after}
    (context : PositiveContext names source environment parameters params levels earlier levelValues paramValues
      avoid active)
    (extension : ConstructorStateExtension source target) (depth : after.en.d.val = 0) :
    PositiveContext names target environment parameters params levels earlier levelValues paramValues avoid active := by
  have environment_eq : after.en.env = environment := extension.environment.trans context.environment_eq
  have transport : ∀ {handle expression},
      ExprReads before.en.t environment (localTypes source.context) handle expression →
      ExprReads after.en.t environment (localTypes target.context) handle expression := by
    intro handle expression reading
    have original : ExprReads before.en.t before.en.env (localTypes source.context) handle expression := by
      rw [context.environment_eq]; exact reading
    have moved := exprReads_context_prefix (original.mono extension.reading) extension.context
    rwa [environment_eq] at moved
  refine ⟨environment_eq, extension.frame.params.trans context.params_eq, depth,
    fun binder member => context_prefix_entry extension.context (context.activeTypes binder member),
    context.typesSupported, ?_, context.paramReads.imp fun _ _ reading => transport reading, ?_⟩
  · refine context.levelReads.imp fun _ _ reading => ?_
    have names := extension.reading.names
    rw [← context.environment_eq] at reading ⊢
    have moved := reading.mono names extension.reading.levels
    rwa [extension.environment] at moved
  · intro a member
    obtain ⟨field, fieldMember, type, reading⟩ := context.earlierReads a member
    exact ⟨field, fieldMember, type, transport reading⟩

theorem PositiveContext.frameDepth {names checker environment parameters params levels earlier levelValues paramValues
    avoid active} {state : ConstructorState names checker}
    (context : PositiveContext names state environment parameters params levels earlier levelValues paramValues
      avoid active) : state.frame.depth = 0 :=
  state.invariant.frame.depth.trans context.depth

/-- **An accepted positivity check is an independent positivity derivation**: along its executed recursion, each weak-head step is the checker's interpreted reduction, member occurrences and earlier recursive locals are excluded by the executed scans, and a recursive field ends in a recognized family application. -/
theorem positive_independent (names : verified_arena.Arena env.NameKey)
    (evaluatorCore : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (support : ConstructorWhnfSupport names)
    (inds : Slice inductive.Ind) (params levels : Slice U32)
    {environment : env.Environment} {parameters : List ConLeche.Name} {nindices : ConLeche.Name → Nat}
    {memberNames : List ConLeche.Name} {levelValues : List ConLeche.Level} {paramValues : List ConLeche.Expr}
    (formers : FormersRead environment nindices inds memberNames)
    (injective : Levels.NamesInjective environment.name_keys) (avoid : List Nat) :
    ∀ before input earlier recursive after,
      inductive.positive before input inds params levels earlier = ok (.Ok recursive, after) →
      ∀ (state : ConstructorState names before) (active : List Local) expression,
        PositiveContext names state environment parameters params levels earlier levelValues paramValues avoid active →
        LocalSupport (active.map Local.id) expression →
        ExprReads before.en.t before.en.env (localTypes state.context) input expression →
        ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
          IndependentPositive (Checking.interpretation environment parameters) memberNames nindices levelValues
            paramValues avoid active expression recursive := by
  intro before input earlier
  revert before input
  partial_induct inductive.positive
  intro rec ih before input recursive after call state active expression context supported reading
  dsimp only at call
  obtain ⟨⟨verdict, normalized⟩, normalization, call⟩ := bind_eq_ok call
  cases verdict with
  | Err error => simp at call
  | Ok result =>
    obtain ⟨current, growth, sameDepth, resultExpr, resultRead, judged⟩ :=
      constructorState_whnf_interpreted evaluatorCore readback state reading normalization
    have engineDepth : normalized.en.d.val = 0 := by
      rw [← current.invariant.frame.depth, sameDepth, state.invariant.frame.depth]
      exact context.depth
    have currentContext := context.extend growth engineDepth
    have resultSupport : LocalSupport (active.map Local.id) resultExpr :=
      support _ _ _ _ state current _ _ _ normalization growth reading resultRead (by
        intro i member
        obtain ⟨binder, binderMember, rfl⟩ := List.mem_map.mp member
        exact ⟨binder.type, context.activeTypes binder binderMember, context.typesSupported binder binderMember⟩)
        supported
    have whnfStep : (Checking.interpretation environment parameters).whnf active expression resultExpr := by
      have step := judged active context.activeTypes context.frameDepth supported resultSupport
      rwa [context.environment_eq, context.params_eq] at step
    have currentStore := current.store.terms
    have ambientRead := current.ambient.reads resultRead
    have earlierAmbient : ∀ a ∈ avoid, ∃ field ∈ earlier.val, ∃ type,
        ExprReads normalized.en.t normalized.en.env current.ambient.assignment field (.fvar a type) := by
      intro a member
      obtain ⟨field, fieldMember, type, fieldRead⟩ := currentContext.earlierReads a member
      exact ⟨field, fieldMember, type, current.ambient.reads (by rw [currentContext.environment_eq]; exact fieldRead)⟩
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    obtain ⟨iterator, iteratorCall, call⟩ := bind_eq_ok call
    cases Result.ok_injective iteratorCall
    obtain ⟨mapped, mappedCall, call⟩ := bind_eq_ok call
    cases Result.ok_injective mappedCall
    obtain ⟨namesVec, namesCall, call⟩ := bind_eq_ok call
    have namesData := positive_names_spec namesCall
    have memberRead : MemberHandlesRead normalized.en.env (alloc.vec.Vec.deref namesVec) memberNames := by
      rw [currentContext.environment_eq]
      exact formers.memberHandlesRead injective namesData
    obtain ⟨occurrence, occurrenceCall, call⟩ := bind_eq_ok call
    cases occurrence with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      obtain ⟨independence, independenceCall, call⟩ := bind_eq_ok call
      cases independence with
      | Err error => simp at call
      | Ok _ =>
        simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at call
        obtain ⟨rfl, rfl⟩ := call
        refine ⟨current, growth, .absent whnfStep ?_ ?_⟩
        · exact has_occ_false currentStore.nodes memberRead occurrenceCall ambientRead
        · exact independent_avoids currentStore.nodes currentStore.metas currentStore.metadata earlierAmbient
            independenceCall ambientRead
    | true =>
      simp only [↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at call
      obtain ⟨node, nodeCall, call⟩ := bind_eq_ok call
      have stored : (arenaData normalized.en.t.scope.nodes)[result.val]? = some node := by
        simpa using Terms.node_index nodeCall currentStore.nodes
      obtain ⟨storedNode, entry, shape⟩ := Terms.exprReads_node resultRead
      have sameNode := Option.some.inj (entry.symm.trans stored)
      subst storedNode
      cases shape
      case pi domain body domainExpr bodyExpr domainRead bodyRead =>
        dsimp only at call
        obtain ⟨domainOccurrence, domainCall, call⟩ := bind_eq_ok call
        cases domainOccurrence with
        | true =>
          simp only [↓reduceIte] at call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          simp at call
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at call
          obtain ⟨domainIndependence, domainIndependenceCall, call⟩ := bind_eq_ok call
          cases domainIndependence with
          | Err error => simp at call
          | Ok _ =>
            dsimp only at call
            obtain ⟨⟨handle, allocated⟩, allocation, call⟩ := bind_eq_ok call
            obtain ⟨allocatedState, allocationGrowth, allocatedContext, allocatedDepth, handleRead⟩ :=
              constructorState_local_exact gate current domainRead allocation
            obtain ⟨⟨substituted, terms⟩, substitution, call⟩ := bind_eq_ok call
            have bodyAllocated := exprReads_context_prefix (bodyRead.mono allocationGrowth.reading)
              allocationGrowth.context
            obtain ⟨substitutedState, substitutionGrowth, substitutedRead⟩ :=
              constructorState_subst gate allocatedState bodyAllocated handleRead substitution
            rw [ConLeche.Expr.instantiate1Lift_eq_instantiate1 (by simp [ConLeche.Expr.looseBVarsBounded])]
              at substitutedRead
            let binder : Local := ⟨current.context.length, domainExpr⟩
            have fresh : binder.id ∉ active.map Local.id := by
              intro member
              obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
              have entry := currentContext.activeTypes other otherMember
              rw [same] at entry
              simp [binder] at entry
            have piSupport : LocalSupport (active.map Local.id) domainExpr ∧
                LocalSupport (active.map Local.id) bodyExpr := resultSupport
            have grow : ∀ i ∈ active.map Local.id, i ∈ (active ++ [binder]).map Local.id := by
              intro i member
              simp only [List.map_append, List.mem_append]
              exact .inl member
            have binderSupport : LocalSupport ((active ++ [binder]).map Local.id) binder.expr :=
              ⟨by simp, LocalSupport.mono grow piSupport.1⟩
            have nextContext : PositiveContext names substitutedState environment parameters params levels earlier
                levelValues paramValues avoid (active ++ [binder]) := by
              have extended := (currentContext.extend allocationGrowth (by rw [allocatedDepth]; exact engineDepth)).extend
                substitutionGrowth (by rw [allocatedDepth] at *; exact engineDepth)
              refine { extended with activeTypes := ?_, typesSupported := ?_ }
              · intro other member
                rcases List.mem_append.mp member with member | member
                · exact extended.activeTypes other member
                · rw [List.mem_singleton.mp member]
                  have entry : allocatedState.context[current.context.length]? = some ⟨domainExpr, none⟩ := by
                    rw [allocatedContext]; simp
                  exact context_prefix_entry substitutionGrowth.context entry
              · intro other member
                rcases List.mem_append.mp member with member | member
                · exact LocalSupport.mono grow (currentContext.typesSupported other member)
                · rw [List.mem_singleton.mp member]
                  exact LocalSupport.mono grow piSupport.1
            obtain ⟨target, tail, positive⟩ := ih _ _ _ _ call substitutedState (active ++ [binder]) _ nextContext
              (LocalSupport.instantiate1 binderSupport 0 (LocalSupport.mono grow piSupport.2)) substitutedRead
            refine ⟨target, (growth.trans allocationGrowth).trans (substitutionGrowth.trans tail),
              .function whnfStep ?_ ?_ rfl fresh positive⟩
            · exact has_occ_false currentStore.nodes memberRead domainCall (current.ambient.reads domainRead)
            · exact independent_avoids currentStore.nodes currentStore.metas currentStore.metadata earlierAmbient
                domainIndependenceCall (current.ambient.reads domainRead)
      all_goals
        dsimp only at call
        obtain ⟨⟨application, inspected⟩, inspection, call⟩ := bind_eq_ok call
        have same := ind_app_checker_unchanged inspection
        subst inspected
        cases application with
        | none =>
          simp only [core.option.Option.is_some] at call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          simp at call
        | some found =>
          obtain ⟨position, indices⟩ := found
          simp only [core.option.Option.is_some] at call
          obtain ⟨independence, independenceCall, call⟩ := bind_eq_ok call
          cases independence with
          | Err error => simp at call
          | Ok _ =>
            simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at call
            obtain ⟨rfl, rfl⟩ := call
            obtain ⟨member, arguments, -, family, -⟩ := ind_app_family currentStore.nodes resultRead
              (by rw [currentContext.environment_eq]; exact formers)
              (by rw [currentContext.environment_eq]; exact formers.memberHandles injective)
              (by rw [currentContext.environment_eq]; exact currentContext.levelReads)
              (by rw [currentContext.environment_eq]; exact currentContext.paramReads) inspection
            refine ⟨current, growth, .family whnfStep family ?_⟩
            exact independent_avoids currentStore.nodes currentStore.metas currentStore.metadata earlierAmbient
              independenceCall ambientRead

end Kernel.Proof.Inductive
