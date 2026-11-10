import Proof.Inductive.StoredSyntax
import Proof.Nbe.CheckedDeclarations
import Proof.Inductive.SuppliedRuleRefinement
import Proof.Inductive.SuppliedComparison
import Proof.Inductive.SuppliedStructuralRefinement

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

private theorem closed_reading_rebind {terms environment locals locals' handle expression}
    (reading : ExprReads terms environment locals handle expression)
    (closed : expression.hasFvar = false) :
    ExprReads terms environment locals' handle expression := by
  induction reading <;> simp_all [ConLeche.Expr.hasFvar]
  all_goals constructor <;> assumption

private theorem evalLevels_hasFvar (valuation : ConLeche.Name → Nat) (expression : ConLeche.Expr) :
    (Terms.evalLevels valuation expression).hasFvar = expression.hasFvar := by
  induction expression <;> simp_all [Terms.evalLevels, ConLeche.Expr.hasFvar]

private theorem closed_eval_reading_rebind {terms environment locals locals' handle expression}
    (reading : Terms.EvalExprReads terms environment locals handle expression)
    (closed : expression.hasFvar = false) :
    Terms.EvalExprReads terms environment locals' handle expression := by
  obtain ⟨representative, read, agreement⟩ := reading
  have sameSupport := congrArg ConLeche.Expr.hasFvar (agreement (fun _ => 0))
  simp only [evalLevels_hasFvar] at sameSupport
  exact ⟨representative, closed_reading_rebind read (sameSupport.trans closed), agreement⟩

/-- The actual universe-instantiation call connects a supplied raw RHS to its checked representative, including normalized level syntax. Its target reading is the installed raw body, not a different RHS. -/
theorem sourceBody_of_instantiate_levels
    {target source : World} {initial : term.Terms} {raw representative : U32}
    {parameters sourceParameters : List ConLeche.Name} {params levels : Slice U32} {expression : ConLeche.Expr}
    {locals : U32 → Option ConLeche.Expr}
    (names : Levels.NamesInjective source.environment.name_keys)
    (invariant : Terms.StoreInvariant initial source.environment locals)
    (rawRead : ExprReads initial source.environment noLocals raw expression)
    (installed : ExprReads target.terms target.environment noLocals raw expression)
    (paramsRead : List.Forall₂ (CNameReads source.environment) params.val parameters)
    (levelsRead : List.Forall₂ (LevelReads source.environment.name_keys initial.u.levels)
      levels.val (sourceParameters.map ConLeche.Level.param))
    (arity : parameters.length = sourceParameters.length)
    (hygiene : parameters = sourceParameters ∨ Terms.UniverseSupported parameters expression)
    (call : term.Terms.instantiate_levels initial raw params levels = ok (representative, source.terms)) :
    SourceBody target parameters raw source sourceParameters representative := by
  have closed := Terms.ExprReads.noLocals_hasFvar rawRead
  have ambientRead : ExprReads initial source.environment locals raw expression :=
    exprReads_assignment_mono rawRead (by intro i type assigned; simp [noLocals] at assigned)
  obtain ⟨_, _, _, representativeRead⟩ := Terms.instantiate_levels_of_memo names
    invariant.terms invariant.instances ambientRead closed paramsRead levelsRead call
  refine ⟨arity, expression, installed, closed_eval_reading_rebind representativeRead ?_, hygiene⟩
  simpa only [ConLeche.Expr.hasFvar_instantiateLevelParams] using closed

/-- A positive supplied-rule comparison retains the actual generated evaluation, supplied evaluation and conversion, with a finite explicit bound. All derivations remain in the checking world. -/
theorem CheckedConversion.ruleLink {W frame terms environment locals actual expected}
    (checked : CheckedConversion W frame (.mk id []) terms environment locals actual expected) :
    ∃ bound, RuleLink W frame expected actual bound := by
  obtain ⟨_, _, _, suppliedCode, generatedCode, _, _, _, suppliedEval, generatedEval, comparison⟩ := checked
  obtain ⟨generatedSize, generated⟩ := generatedEval.sized
  obtain ⟨suppliedSize, supplied⟩ := suppliedEval.sized
  rcases comparison with comparison | comparison
  · obtain ⟨comparisonSize, compared⟩ := comparison.sized
    exact ⟨generatedSize + suppliedSize + comparisonSize, .compared generated supplied (.inl compared)⟩
  · obtain ⟨comparisonSize, compared⟩ := comparison.sized
    exact ⟨generatedSize + suppliedSize + comparisonSize, .compared generated supplied (.inr compared)⟩

/-- The same successful comparison retains its actual full source check, under the formal parameters of the checking frame. -/
theorem CheckedConversion.fullCheckTemplate {W frame terms environment locals actual expected parameters}
    (checked : CheckedConversion W frame (.mk id []) terms environment locals actual expected)
    (params : frame.params = parameters) : FullCheckTemplate W parameters actual := by
  obtain ⟨type, _, _, _, _, inference, _⟩ := checked
  exact ⟨frame, type, params, inference⟩

/-- The positive structural fast path equates the installed body's universe instance with the generated representative. Equality comes from the actual structural comparison, rather than from replaying judgments through replacement. -/
theorem sourceBody_of_same_terms
    {target source parameters sourceParameters finalTerm actual generated expression}
    (arity : parameters.length = sourceParameters.length)
    (hygiene : parameters = sourceParameters ∨ Terms.UniverseSupported parameters expression)
    (installed : ExprReads target.terms target.environment noLocals finalTerm expression)
    (instantiated : Terms.EvalExprReads source.terms source.environment noLocals actual
      (expression.instantiateLevelParams parameters (sourceParameters.map .param)))
    (same : SameTerms source.terms source.environment noLocals actual generated) :
    SourceBody target parameters finalTerm source sourceParameters generated :=
  ⟨arity, expression, installed, same.evalReads instantiated, hygiene⟩

/-- A positive flag produced by supplied-rule comparison yields the source-body equality certificate for that exact indexed rule. Its equality is obtained from the proved flag invariant. -/
theorem sourceBody_of_positive_flag
    {target source parameters sourceParameters finalTerm actual expression rhss rules flags}
    {index : Nat} {generated : env.Rule}
    (sound : RuleFlagsSound source.terms source.environment noLocals rhss rules flags)
    (flag : flags[index]? = some true) (rhs : rhss[index]? = some actual)
    (rule : rules[index]? = some generated)
    (arity : parameters.length = sourceParameters.length)
    (hygiene : parameters = sourceParameters ∨ Terms.UniverseSupported parameters expression)
    (installed : ExprReads target.terms target.environment noLocals finalTerm expression)
    (instantiated : Terms.EvalExprReads source.terms source.environment noLocals actual
      (expression.instantiateLevelParams parameters (sourceParameters.map .param))) :
    SourceBody target parameters finalTerm source sourceParameters generated.rhs :=
  sourceBody_of_same_terms arity hygiene installed instantiated (sound index actual generated flag rhs rule)

/-- A structurally equal supplied body retains the generated rule's full check and an identity link of bound zero. The installed raw body is connected to that representative by its actual universe instantiation and structural comparison. -/
theorem checked_rule_of_same_terms
    {target source handle declaration rule sourceDeclaration original actual expression}
    (matching : ∃ names engine, StructuralWorldMatches source names engine) (nodes : source.SyntaxStored)
    (declared : source.decl handle = some sourceDeclaration)
    (recursor : ∃ np ni nm minors rules k parent,
      sourceDeclaration.kind = .Recursor np ni nm minors rules k parent ∧ original ∈ rules.val)
    (constructor : original.ctor = rule.ctor) (fields : original.nfields = rule.nfields)
    (arity : declaration.params.length = sourceDeclaration.params.length)
    (hygiene : declaration.params = sourceDeclaration.params ∨ Terms.UniverseSupported declaration.params expression)
    (installed : ExprReads target.terms target.environment noLocals rule.rhs expression)
    (instantiated : Terms.EvalExprReads source.terms source.environment noLocals actual
      (expression.instantiateLevelParams declaration.params (sourceDeclaration.params.map .param)))
    (same : SameTerms source.terms source.environment noLocals actual original.rhs)
    (generatedCheck : FullCheckTemplate source sourceDeclaration.params original.rhs) :
    Nonempty (CheckedRule target handle declaration rule) := by
  obtain ⟨frame, type, parameters, inference⟩ := generatedCheck
  exact ⟨⟨source, matching, nodes, sourceDeclaration, original, original.rhs, frame, 0, declared,
    recursor, constructor, fields, parameters,
    sourceBody_of_same_terms arity hygiene installed instantiated same,
    ⟨frame, type, parameters, inference⟩, ⟨frame, type, parameters, inference⟩, .same rfl⟩⟩

/-- A changed supplied body retains its own full check and the actual sized conversion to the generated rule. The source world is unchanged by certificate construction. -/
theorem checked_rule_of_conversion
    {target source handle declaration rule sourceDeclaration original actual frame terms environment locals}
    (matching : ∃ names engine, StructuralWorldMatches source names engine) (nodes : source.SyntaxStored)
    (declared : source.decl handle = some sourceDeclaration)
    (recursor : ∃ np ni nm minors rules k parent,
      sourceDeclaration.kind = .Recursor np ni nm minors rules k parent ∧ original ∈ rules.val)
    (constructor : original.ctor = rule.ctor) (fields : original.nfields = rule.nfields)
    (parameters : frame.params = sourceDeclaration.params)
    (installed : SourceBody target declaration.params rule.rhs source sourceDeclaration.params actual)
    (generatedCheck : FullCheckTemplate source sourceDeclaration.params original.rhs)
    (checked : CheckedConversion source frame (.mk id []) terms environment locals actual original.rhs) :
    Nonempty (CheckedRule target handle declaration rule) := by
  obtain ⟨bound, link⟩ := checked.ruleLink
  exact ⟨⟨source, matching, nodes, sourceDeclaration, original, actual, frame, bound, declared,
    recursor, constructor, fields, parameters, installed, generatedCheck,
    checked.fullCheckTemplate parameters, link⟩⟩

/-- Resolved supplied checking produces the final rule's source-world certificate in both actual code paths. Structural equality selects the checked generated representative; a changed RHS retains its own full check and the recorded positive conversion. The source-body premise is the syntax certificate established by the actual universe-instantiation call. -/
theorem checked_rule_of_resolved
    {target source handle declaration rule sourceDeclaration original actual frame}
    (matching : ∃ names engine, StructuralWorldMatches source names engine) (nodes : source.SyntaxStored)
    (declared : source.decl handle = some sourceDeclaration)
    (recursor : ∃ np ni nm minors rules k parent,
      sourceDeclaration.kind = .Recursor np ni nm minors rules k parent ∧ original ∈ rules.val)
    (constructor : original.ctor = rule.ctor) (fields : original.nfields = rule.nfields)
    (parameters : frame.params = sourceDeclaration.params)
    (installed : SourceBody target declaration.params rule.rhs source sourceDeclaration.params actual)
    (generatedCheck : FullCheckTemplate source sourceDeclaration.params original.rhs)
    (resolved : SameTerms source.terms source.environment noLocals actual original.rhs ∨
      CheckedConversion source frame (.mk id []) source.terms source.environment noLocals actual original.rhs) :
    Nonempty (CheckedRule target handle declaration rule) := by
  rcases resolved with same | compared
  · obtain ⟨arity, expression, raw, instantiated, hygiene⟩ := installed
    exact checked_rule_of_same_terms matching nodes declared recursor constructor fields arity hygiene raw instantiated same generatedCheck
  · exact checked_rule_of_conversion matching nodes declared recursor constructor fields parameters installed generatedCheck compared

/-- Every nonstructural supplied-rule check produces its full source template and a sized rule link from the actual accepted inference and conversion calls. Structural flags are retained for the separate syntax-equality certificate. -/
theorem SuppliedRuleChecks.recordedLinks {names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (readback : Needs.Readback names)
    {before after entries} (checks : SuppliedRuleChecks before entries after)
    {W G Δ context}
    (invariant : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (valid : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT (.mk id []))
    (scope : ∀ entry ∈ entries, Needs.TermScoping W Δ entry.1.1 ∧
      Needs.TermScoping W Δ entry.1.2.rhs) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world frame _ _ _ => List.Forall (fun entry => entry.2 = true ∨
        FullCheckTemplate world frame.params entry.1.1 ∧
          ∃ bound, RuleLink world frame entry.1.2.rhs entry.1.1 bound) entries) := by
  intro result positive
  obtain ⟨world, growth, environment, locals, nodes, levels, carry, wf, ghost, frame,
    hg, hf, inv, store, evidence⟩ :=
    checks.refines core readback invariant closed ambient valid telescope root trivial scope result positive
  refine ⟨world, growth, environment, locals, nodes, levels, carry, wf, ghost, frame,
    hg, hf, inv, store, ?_⟩
  exact evidence.imp fun _ entry => entry.elim Or.inl
    (fun checked => Or.inr ⟨checked.fullCheckTemplate rfl, checked.ruleLink⟩)

/-- Accepted supplied-rule checking establishes certificates for every installed raw rule, resolving all structural flags with their proved equality invariant. The generated templates are supplied independently of this checking phase. Only syntax instances and checked constructor/field metadata connect the final rules to their source representatives; no semantic world-agreement premise is used. -/
theorem SuppliedRuleChecks.certificates {names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (readback : Needs.Readback names)
    {before after rhss generated flags} (checks : SuppliedRuleChecks before ((rhss.zip generated).zip flags) after)
    {W G Δ target handle declaration sourceDeclaration installedRules}
    (invariant : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals [])
    (valid : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val [])
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT (.mk id []))
    (scope : ∀ entry ∈ ((rhss.zip generated).zip flags), Needs.TermScoping W Δ entry.1.1 ∧
      Needs.TermScoping W Δ entry.1.2.rhs)
    (declared : W.decl handle = some sourceDeclaration)
    (recursor : ∀ original ∈ generated, ∃ np ni nm minors rules k parent,
      sourceDeclaration.kind = .Recursor np ni nm minors rules k parent ∧ original ∈ rules.val)
    (parameters : Δ.params = sourceDeclaration.params)
    (templates : ∀ original ∈ generated, FullCheckTemplate W sourceDeclaration.params original.rhs)
    (sound : RuleFlagsSound before.en.t before.en.env noLocals rhss generated flags)
    (sources : ∀ rhs ∈ rhss, ∃ expression, ExprReads before.en.t before.en.env noLocals rhs expression)
    (bodies : List.Forall₂ (fun entry installed =>
      entry.1.2.ctor = installed.ctor ∧ entry.1.2.nfields = installed.nfields ∧
      SourceBody target declaration.params installed.rhs W sourceDeclaration.params entry.1.1)
      ((rhss.zip generated).zip flags) installedRules) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun _ _ _ _ _ => List.Forall (fun rule => Nonempty (CheckedRule target handle declaration rule)) installedRules) := by
  intro result positive
  obtain ⟨world, extension, environment, locals, nodes, levels, carry, wf, ghost, frame,
    hg, hf, inv, store, evidence⟩ :=
    checks.refines core readback invariant closed ambient valid telescope root trivial scope result positive
  have growth : ReadingExtends before.en.t after.en.t before.en.env after.en.env := by
    refine ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, ?_⟩
    rw [environment]
    exact .refl _
  have worldGrowth : ReadingExtends W.terms world.terms W.environment world.environment := by
    rw [← invariant.world.storage, ← inv.world.storage, ← invariant.world.environment, ← inv.world.environment]
    exact growth
  have storageEq : after.en.t = world.terms := inv.world.storage
  have environmentEq : after.en.env = world.environment := inv.world.environment
  refine ⟨world, extension, environment, locals, nodes, levels, carry, wf, ghost, frame,
    hg, hf, inv, store, ?_⟩
  rw [List.forall_iff_forall_mem]
  intro rule member
  obtain ⟨index, bound, equal⟩ := List.getElem_of_mem member
  subst rule
  have inputBound : index < ((rhss.zip generated).zip flags).length := by
    rw [bodies.length_eq]
    exact bound
  let entry := ((rhss.zip generated).zip flags)[index]
  have entryMember : entry ∈ ((rhss.zip generated).zip flags) := List.mem_of_getElem rfl
  have body := (List.forall₂_iff_get.mp bodies).2 index inputBound bound
  have originalMember : entry.1.2 ∈ generated :=
    (List.of_mem_zip (List.of_mem_zip entryMember).1).2
  have resolved : SameTerms world.terms world.environment noLocals entry.1.1 entry.1.2.rhs ∨
      CheckedConversion world frame (.mk id []) world.terms world.environment noLocals entry.1.1 entry.1.2.rhs := by
    have checked := (List.forall_iff_forall_mem.mp evidence) entry entryMember
    rcases checked with positive | compared
    · left
      have same := sound.coverage sources growth entry entryMember positive
      rw [storageEq, environmentEq] at same
      exact same
    · right
      change CheckedConversion world frame (.mk id []) after.en.t after.en.env noLocals _ _ at compared
      rw [storageEq, environmentEq] at compared
      exact compared
  exact checked_rule_of_resolved ⟨names, after.en, inv.world⟩ inv.syntaxStored
    (extension.decl handle sourceDeclaration declared) (recursor entry.1.2 originalMember)
    body.1 body.2.1 (hf.extends_.params.trans parameters) (body.2.2.source_mono worldGrowth)
    ((templates entry.1.2 originalMember).replay extension.toWorldExtends closed) resolved

end Kernel.Proof.Inductive
