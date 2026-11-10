import Proof.Inductive.RuleApplicationCertificates
import Proof.Inductive.UniverseState
import Proof.Inductive.RestoreConstants
import Proof.Inductive.ArgumentSlices

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

/-- Successful required lookup is the same binding as optional declaration lookup. -/
theorem environment_get_lookup {environment handle declaration}
    (call : env.Environment.get environment handle = ok (.Ok declaration)) :
    lookupDecl environment handle = ok (some declaration) := by
  unfold env.Environment.get at call
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at call
  obtain ⟨found, lookup, call⟩ := bind_eq_ok call
  cases found with
  | none =>
    simp only [core.option.Option.map, bind_ok, core.option.Option.ok_or_else] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    simp at call
  | some raw =>
    simp only [core.option.Option.map, core.option.Option.ok_or_else,
      alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once] at call
    obtain ⟨mapped, mapping, call⟩ := bind_eq_ok call
    obtain ⟨inner, innerCall, mapping⟩ := bind_eq_ok mapping
    cases Result.ok_injective innerCall
    cases Result.ok_injective mapping
    dsimp! only at call
    cases Result.ok_injective call
    simpa only [lookupDecl] using lookup

/-- Constant construction retains the complete source state and records the
actual structural name and universe instance without evaluating the constant. -/
theorem constructorState_constant {names before handle cname levels universes result terms}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (injectiveNames : Levels.NamesInjective before.en.env.name_keys)
    (nameRead : CNameReads before.en.env handle cname)
    (levelRead : List.Forall₂ (LevelReads before.en.env.name_keys before.en.t.u.levels) levels.val universes)
    (run : term.Terms.constant before.en.t handle levels = ok (result, terms)) :
    ∃ target : ConstructorState names {en := {before.en with t := terms}},
      ConstructorStateExtension state target ∧ target.context = state.context ∧
      target.ghost = state.ghost ∧ target.frame = state.frame ∧
      ExprReads terms before.en.env (localTypes target.context) result (.const cname universes) := by
  obtain ⟨stored, growth, reading⟩ := constant_reading injectiveNames state.store nameRead levelRead run
  have construction := run
  unfold term.Terms.constant at construction
  obtain ⟨arguments, _, node⟩ := bind_eq_ok construction
  obtain ⟨nodes, metadata, universesEq⟩ := Terms.node_prefix node
  obtain ⟨extension, invariant⟩ := inv_withTerms gate state.invariant nodes metadata
    (by rw [universesEq]) stored.terms
    (Terms.node_count_bound (state.invariant.termStore.choose_spec.1.nodes) state.invariant.termStore.choose_spec.2.2.2.2 node)
  let target : ConstructorState names {en := {before.en with t := terms}} :=
    ⟨worldWithTerms state.world before.en terms, state.ghost, state.frame, state.context,
      state.ambient, invariant, stored, localContextReads_mono state.telescope growth⟩
  have active : ExprReads terms before.en.env (localTypes state.context) result (.const cname universes) :=
    state.ambient.active_reads reading (by trivial)
  exact ⟨target, ⟨rfl, nodes, by rw [universesEq], extension, List.prefix_refl _, .refl _, .refl _ _, rfl⟩,
    rfl, rfl, rfl, active⟩

private theorem forall₂_take {α β} {relation : α → β → Prop} {left right}
    (related : List.Forall₂ relation left right) (count : Nat) :
    List.Forall₂ relation (left.take count) (right.take count) := by
  induction related generalizing count with
  | nil => simp
  | cons head tail ih => cases count <;> simp_all

private theorem forall₂_drop {α β} {relation : α → β → Prop} {left right}
    (related : List.Forall₂ relation left right) (count : Nat) :
    List.Forall₂ relation (left.drop count) (right.drop count) := by
  induction related generalizing count with
  | nil => simp
  | cons head tail ih => cases count <;> simp_all

private theorem prefix_slice {α} {values : Slice α} {count result}
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α)
      values {«end» := count} = ok result) : result.val = values.val.take count.val := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.index _ _ = ok result at run
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at run
  split at run
  · cases Result.ok_injective run
    simp [List.slice]
  · simp at run

/-- All left-application construction runs from the actual field checkpoint.
The constructor and recursor constants, parameter/field applications and index
suffix lead to the exact left-inference input without a separate checkpoint invariant. -/
theorem RuleCheckCalls.left_state
    {application before rule after names constructorName recursorName constructorLevels recursorLevels
      parameters leading fields result}
    (gate : Needs.NativeTermsFrame) (calls : RuleCheckCalls application before rule after)
    (state : ConstructorState names calls.fieldChecker)
    (injectiveNames : Levels.NamesInjective calls.fieldChecker.en.env.name_keys)
    (constructorRead : CNameReads calls.fieldChecker.en.env calls.declaration.name constructorName)
    (recursorRead : CNameReads calls.fieldChecker.en.env application.name recursorName)
    (constructorUniverses : List.Forall₂
      (LevelReads calls.fieldChecker.en.env.name_keys calls.fieldChecker.en.t.u.levels)
      application.induct_levels.val constructorLevels)
    (recursorUniverses : List.Forall₂
      (LevelReads calls.fieldChecker.en.env.name_keys calls.fieldChecker.en.t.u.levels)
      application.levels.val recursorLevels)
    (parameterReadings : List.Forall₂
      (ExprReads calls.fieldChecker.en.t calls.fieldChecker.en.env (localTypes state.context))
      application.induct_args.val parameters)
    (prefixReadings : List.Forall₂
      (ExprReads calls.fieldChecker.en.t calls.fieldChecker.en.env (localTypes state.context))
      application.prefix.val leading)
    (fieldReadings : List.Forall₂
      (ExprReads calls.fieldChecker.en.t calls.fieldChecker.en.env (localTypes state.context))
      calls.fields.val fields)
    (resultRead : ExprReads calls.fieldChecker.en.t calls.fieldChecker.en.env (localTypes state.context)
      calls.fieldTail result) :
    ∃ target : ConstructorState names {en := {calls.fieldChecker.en with t := calls.lhsTerms}},
      ConstructorStateExtension state target ∧ ∃ expression,
        ExprReads calls.lhsTerms calls.fieldChecker.en.env (localTypes target.context) calls.lhs expression := by
  obtain ⟨argsWF, _, argsRead⟩ := Terms.spine_spec state.store.terms.nodes resultRead calls.resultSpineCall
  have indexReadings : List.Forall₂
      (ExprReads calls.fieldChecker.en.t calls.fieldChecker.en.env (localTypes state.context))
      calls.indexArguments.val (result.getAppArgs.drop calls.constructorParameters.val) := by
    rw [argument_suffix argsWF calls.resultArgumentsCall calls.indexSlice]
    exact forall₂_drop argsRead _
  have parameterReadings' : List.Forall₂
      (ExprReads calls.fieldChecker.en.t calls.fieldChecker.en.env (localTypes state.context))
      calls.parameterArguments.val (parameters.take calls.constructorParameters.val) := by
    rw [prefix_slice calls.parameterSlice]
    exact forall₂_take parameterReadings _
  obtain ⟨constant, constantGrowth, _, _, _, constantRead⟩ :=
    constructorState_constant gate state injectiveNames constructorRead constructorUniverses calls.constructorHeadCall
  obtain ⟨parametrized, parameterGrowth, _, _, _, parameterRead⟩ :=
    constructorState_apps gate constant injectiveNames constantRead
      (parameterReadings'.imp (fun _ _ reading => constantGrowth.expr reading)) calls.constructorParametersCall
  have firstGrowth := constantGrowth.trans parameterGrowth
  obtain ⟨constructed, fieldGrowth, _, _, _, constructedRead⟩ :=
    constructorState_apps gate parametrized injectiveNames parameterRead
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using
        fieldReadings.imp (fun _ _ reading => firstGrowth.expr reading)) calls.constructorFieldsCall
  have constructorGrowth := firstGrowth.trans fieldGrowth
  obtain ⟨recursor, recursorGrowth, _, _, _, recursorTermRead⟩ :=
    constructorState_constant gate constructed injectiveNames recursorRead
      (recursorUniverses.imp (fun _ _ reading => reading.mono constructorGrowth.reading.names
        constructorGrowth.reading.levels)) calls.recursorHeadCall
  have beforePrefix := constructorGrowth.trans recursorGrowth
  obtain ⟨prefixed, prefixGrowth, _, _, _, prefixRead⟩ :=
    constructorState_apps gate recursor injectiveNames recursorTermRead
      (prefixReadings.imp (fun _ _ reading => beforePrefix.expr reading)) calls.leftPrefixCall
  have beforeIndices := beforePrefix.trans prefixGrowth
  obtain ⟨indexed, indexGrowth, _, _, _, indexRead⟩ :=
    constructorState_apps gate prefixed injectiveNames prefixRead
      (indexReadings.imp (fun _ _ reading => beforeIndices.expr reading)) calls.leftIndicesCall
  obtain ⟨target, majorGrowth, _, _, _, majorRead⟩ :=
    constructorState_app gate indexed injectiveNames indexRead
      (((recursorGrowth.trans prefixGrowth).trans indexGrowth).expr constructedRead) calls.leftMajorCall
  exact ⟨target, ((beforeIndices.trans indexGrowth).trans majorGrowth), _, majorRead⟩

/-- A complete accepted rule check issues its actual RHS template from the input
checker state. Constructor specialization, telescope opening, both application
builders, both full inferences and the successful comparison are composed in
execution order; no later rule certificate or intermediate invariant is assumed. -/
theorem RuleCheckCalls.source_template
    {application before rule after names constructorName recursorName constructorLevels recursorLevels
      keys parameters leading constructorExpression rhsExpression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (calls : RuleCheckCalls application before rule after)
    (state : ConstructorState names before)
    (injectiveNames : Levels.NamesInjective before.en.env.name_keys)
    (constructorRead : CNameReads before.en.env calls.declaration.name constructorName)
    (recursorRead : CNameReads before.en.env application.name recursorName)
    (formalUniverses : Levels.ParamsRead before.en.env.name_keys calls.declaration.params.val keys)
    (constructorUniverses : List.Forall₂ (LevelReads before.en.env.name_keys before.en.t.u.levels)
      application.induct_levels.val constructorLevels)
    (recursorUniverses : List.Forall₂ (LevelReads before.en.env.name_keys before.en.t.u.levels)
      application.levels.val recursorLevels)
    (constructorType : ExprReads before.en.t before.en.env noLocals calls.declaration.ty constructorExpression)
    (rhsRead : ExprReads before.en.t before.en.env noLocals rule.rhs rhsExpression)
    (parameterReadings : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context))
      application.induct_args.val parameters)
    (prefixReadings : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context))
      application.prefix.val leading) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      FullCheckTemplate target.world state.frame.params rule.rhs ∧
      Nonempty (RuleApplicationEvidence target.world target.frame
        calls.lhs calls.appliedTerm calls.expected calls.actual) := by
  obtain ⟨instantiated, instanceGrowth, _, _, _, actual, actualRead, _⟩ :=
    constructorState_instantiate_levels (parameters := calls.declaration.params.deref)
      gate state injectiveNames constructorType
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using formalUniverses)
      constructorUniverses calls.instantiateCall
  obtain ⟨opened, openingGrowth, fields, result, fieldsRead, resultRead⟩ :=
    calls.field_state core readback gate instantiated actualRead (by
      intro handle member
      obtain ⟨expression, _, reading⟩ := forall₂_mem_left parameterReadings member
      exact ⟨expression, instanceGrowth.expr reading⟩)
  have fieldGrowth := instanceGrowth.trans openingGrowth
  have ctorNameRead := constructorRead.mono fieldGrowth.reading
  have recNameRead := recursorRead.mono fieldGrowth.reading
  obtain ⟨left, leftGrowth, expression, leftRead⟩ := calls.left_state gate opened
    (by simpa only [fieldGrowth.environment] using injectiveNames) ctorNameRead recNameRead
    (constructorUniverses.imp (fun _ _ read => read.mono fieldGrowth.reading.names fieldGrowth.reading.levels))
    (recursorUniverses.imp (fun _ _ read => read.mono fieldGrowth.reading.names fieldGrowth.reading.levels))
    (parameterReadings.imp (fun _ _ read => fieldGrowth.expr read))
    (prefixReadings.imp (fun _ _ read => fieldGrowth.expr read)) fieldsRead resultRead
  have toLeft := fieldGrowth.trans leftGrowth
  have rhsAtLeft : ExprReads calls.lhsTerms calls.fieldChecker.en.env (localTypes left.context)
      rule.rhs rhsExpression :=
    exprReads_assignment_mono (rhsRead.mono toLeft.reading) (by intro index type impossible; cases impossible)
  obtain ⟨target, checkingGrowth, evidence, template⟩ := calls.application_evidence core readback gate left
    (by simpa only [fieldGrowth.environment] using injectiveNames) leftRead rhsAtLeft
    (prefixReadings.imp (fun _ _ read => toLeft.expr read))
    (fieldsRead.imp (fun _ _ read => leftGrowth.expr read))
  have growth := toLeft.trans checkingGrowth
  exact ⟨target, growth, by simpa only [growth.frame.params] using template, evidence⟩

/-- Installed constructor syntax supplies its name, parameter readings and type
reading at the actual rule-check input. No constructor template is re-inferred. -/
theorem RuleCheckCalls.source_template_of_installed
    {application before rule after names recursorName constructorLevels recursorLevels
      parameters leading rhsExpression}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (calls : RuleCheckCalls application before rule after)
    (state : ConstructorState names before)
    (injectiveNames : Levels.NamesInjective before.en.env.name_keys)
    (recursorRead : CNameReads before.en.env application.name recursorName)
    (constructorUniverses : List.Forall₂ (LevelReads before.en.env.name_keys before.en.t.u.levels)
      application.induct_levels.val constructorLevels)
    (recursorUniverses : List.Forall₂ (LevelReads before.en.env.name_keys before.en.t.u.levels)
      application.levels.val recursorLevels)
    (rhsRead : ExprReads before.en.t before.en.env noLocals rule.rhs rhsExpression)
    (parameterReadings : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context))
      application.induct_args.val parameters)
    (prefixReadings : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context))
      application.prefix.val leading) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      FullCheckTemplate target.world state.frame.params rule.rhs := by
  obtain ⟨_, declarationRead⟩ := state.invariant.world.installedDecl (environment_get_lookup calls.declared)
  cases declarationRead with
  | decl signature _ =>
    obtain ⟨target, growth, checked, _⟩ := calls.source_template core readback gate state injectiveNames
      signature.nm recursorRead signature.params constructorUniverses recursorUniverses signature.type
      rhsRead parameterReadings prefixReadings
    exact ⟨target, growth, checked⟩

/-- The ordered pre-activation loop issues every stored RHS template from its
executed checks, preserving the final invariant and all earlier templates. -/
theorem RuleCheckSequence.source_templates
    {application before after rules names recursorName constructorLevels recursorLevels parameters leading}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (sequence : RuleCheckSequence application before rules after)
    (state : ConstructorState names before)
    (injectiveNames : Levels.NamesInjective before.en.env.name_keys)
    (recursorRead : CNameReads before.en.env application.name recursorName)
    (constructorUniverses : List.Forall₂ (LevelReads before.en.env.name_keys before.en.t.u.levels)
      application.induct_levels.val constructorLevels)
    (recursorUniverses : List.Forall₂ (LevelReads before.en.env.name_keys before.en.t.u.levels)
      application.levels.val recursorLevels)
    (rhsReadings : ∀ rule ∈ rules, ∃ expression,
      ExprReads before.en.t before.en.env noLocals rule.rhs expression)
    (parameterReadings : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context))
      application.induct_args.val parameters)
    (prefixReadings : List.Forall₂ (ExprReads before.en.t before.en.env (localTypes state.context))
      application.prefix.val leading) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ∀ rule ∈ rules, FullCheckTemplate target.world state.frame.params rule.rhs := by
  induction sequence generalizing constructorLevels recursorLevels parameters leading recursorName with
  | nil =>
    exact ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _, TermsWorldExtends.refl _ _ _,
      List.prefix_refl _, .refl _, .refl _ _, rfl⟩, by simp⟩
  | @cons before middle after rule rules call tail ih =>
    obtain ⟨calls⟩ := check_rule_applications_checked call
    obtain ⟨expression, rhsRead⟩ := rhsReadings rule (by simp)
    obtain ⟨current, firstGrowth, checked⟩ := calls.source_template_of_installed core readback gate state
      injectiveNames recursorRead constructorUniverses recursorUniverses rhsRead parameterReadings prefixReadings
    obtain ⟨target, lastGrowth, remaining⟩ := ih current
      (by simpa only [firstGrowth.environment] using injectiveNames)
      (recursorRead.mono firstGrowth.reading)
      (constructorUniverses.imp (fun _ _ read => read.mono firstGrowth.reading.names firstGrowth.reading.levels))
      (recursorUniverses.imp (fun _ _ read => read.mono firstGrowth.reading.names firstGrowth.reading.levels))
      (by intro rule member; obtain ⟨expression, reading⟩ := rhsReadings rule (by simp [member]);
          exact ⟨expression, reading.mono firstGrowth.reading⟩)
      (parameterReadings.imp (fun _ _ read => firstGrowth.expr read))
      (prefixReadings.imp (fun _ _ read => firstGrowth.expr read))
    refine ⟨target, firstGrowth.trans lastGrowth, ?_⟩
    intro selected member
    rcases List.mem_cons.mp member with rfl | member
    · exact checked.replay lastGrowth.world.toWorldExtends (inv_closed current.invariant)
    · simpa only [firstGrowth.frame.params] using remaining selected member

private theorem constant_universes {terms environment assignment handle constantName arguments expression}
    (node : (arenaData terms.scope.nodes)[handle.val]? = some (.Const constantName arguments))
    (reading : ExprReads terms environment assignment handle expression) :
    ∃ universes, List.Forall₂ (LevelReads environment.name_keys terms.u.levels)
      (universeIds arguments) universes := by
  cases reading <;> simp_all
  exact ⟨_, by assumption⟩

/-- The complete pre-activation recursor run issues its signature and every RHS
check from one entry state. Formal universe construction, signature inference,
local telescope opening, major-premise exposure and the ordered rule loop
preserve the final invariant and the original checking evidence. -/
theorem RecursorCheckCalls.source_templates
    {before declaration after names expression keys recursorName}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (calls : RecursorCheckCalls before declaration after)
    (state : ConstructorState names before)
    (injectiveNames : Levels.NamesInjective before.en.env.name_keys)
    (recursorRead : CNameReads before.en.env declaration.name recursorName)
    (parameterReadings : Levels.ParamsRead before.en.env.name_keys declaration.params.val keys)
    (signatureRead : ExprReads before.en.t before.en.env noLocals declaration.ty expression)
    (rhsReadings : ∀ rule ∈ calls.rules.val, ∃ expression,
      ExprReads before.en.t before.en.env noLocals rule.rhs expression) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      FullCheckTemplate target.world state.frame.params declaration.ty ∧
      ∀ rule ∈ calls.rules.val, FullCheckTemplate target.world state.frame.params rule.rhs := by
  obtain ⟨universes, universeGrowth, _, _, _, levelReadings⟩ :=
    constructorState_param_levels (parameters := declaration.params.deref) gate state
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using parameterReadings) calls.levelCall
  have activeRead : ExprReads before.en.t before.en.env (localTypes state.context)
      declaration.ty expression :=
    exprReads_assignment_mono signatureRead (by intro index type impossible; cases impossible)
  obtain ⟨signature, signatureGrowth, code, level, fullCheck, _, _⟩ :=
    constructorState_infer_sort_checked core gate universes (universeGrowth.expr activeRead) calls.signatureCheck
  have signatureTemplate : FullCheckTemplate signature.world state.frame.params declaration.ty :=
    ⟨signature.frame, code, (universeGrowth.trans signatureGrowth).frame.params, fullCheck⟩
  have toSignature := universeGrowth.trans signatureGrowth
  obtain ⟨opened, openingGrowth, arguments, major, body, argumentsRead, majorRead, _⟩ :=
    calls.rule_state core readback gate signature (toSignature.expr activeRead)
  have toRules := toSignature.trans openingGrowth
  obtain ⟨argsWF, headRead, argsRead⟩ := Terms.spine_spec opened.store.terms.nodes majorRead calls.majorSpineCall
  have majorStored : (arenaData calls.ruleChecker.en.t.scope.nodes)[calls.majorHead.val]? =
      some (.Const calls.application.induct calls.majorUniverses) := by
    simpa only [U32.cast_Usize_val_eq] using Terms.node_index calls.majorNode opened.store.terms.nodes
  obtain ⟨constructorLevels, constructorReadings⟩ := constant_universes majorStored headRead
  have constructorUniverses : List.Forall₂
      (LevelReads calls.ruleChecker.en.env.name_keys calls.ruleChecker.en.t.u.levels)
      calls.application.induct_levels.val constructorLevels := by
    rw [Terms.universe_args_slice calls.majorUniverseSlice]
    exact constructorReadings
  have inductArguments : List.Forall₂
      (ExprReads calls.ruleChecker.en.t calls.ruleChecker.en.env (localTypes opened.context))
      calls.application.induct_args.val major.getAppArgs := by
    rw [arguments_slice argsWF calls.majorArgumentSlice]
    exact argsRead
  have prefixArguments : List.Forall₂
      (ExprReads calls.ruleChecker.en.t calls.ruleChecker.en.env (localTypes opened.context))
      calls.application.prefix.val (arguments.take calls.prefixCount.val) := by
    rw [calls.recursorPrefix]
    have truncated := StdModel.vec_truncate_spec alloc.alloc.Global calls.leadingArguments calls.prefixCount
    rw [calls.prefixCall, WP.spec_ok] at truncated
    rw [show calls.prefixArguments.deref.val = calls.leadingArguments.val.take calls.prefixCount.val
      from by simpa only [alloc.vec.Vec.deref, Slice.from_val] using truncated.1]
    exact forall₂_take argumentsRead _
  have recursorUniverses : List.Forall₂
      (LevelReads calls.ruleChecker.en.env.name_keys calls.ruleChecker.en.t.u.levels)
      calls.application.levels.val (keys.map .param) := by
    rw [calls.recursorLevels]
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using
      levelReadings.imp (fun _ _ reading => reading.mono toRules.reading.names
        ((signatureGrowth.trans openingGrowth).reading.levels))
  obtain ⟨target, ruleGrowth, checked⟩ := calls.checked.source_templates core readback gate opened
    (by simpa only [toRules.environment] using injectiveNames)
    (by rw [calls.recursorName]; exact recursorRead.mono toRules.reading)
    constructorUniverses recursorUniverses
    (by intro rule member; obtain ⟨expression, reading⟩ := rhsReadings rule member
        exact ⟨expression, reading.mono toRules.reading⟩)
    inductArguments prefixArguments
  exact ⟨target, toRules.trans ruleGrowth,
    signatureTemplate.replay (openingGrowth.trans ruleGrowth).world.toWorldExtends (inv_closed signature.invariant),
    by simpa only [toRules.frame.params] using checked⟩

end Kernel.Proof.Inductive
