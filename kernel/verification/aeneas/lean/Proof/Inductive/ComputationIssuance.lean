import Proof.Inductive.RuleIssuance
import Proof.Inductive.ConstructorRestart
import Proof.Inductive.StoredSyntax
import Proof.Inductive.DeclarationCheckingSequence
import Proof.Inductive.GeneratedRuleCertificates

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false

/-- Reused-store checker creation and the actual pre-activation recursor run
issue the signature and every RHS certificate. The complete output state reads
the parser's returned syntax, environment and store. -/
theorem check_recursor_rules_source_certificates
    {before after declaration names entry expression keys recursorName}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame)
    (state : ConstructorState names entry)
    (snapshot : entry.en.t = before.t ∧ entry.en.env = before.env ∧ entry.en.s = before.checks)
    (bounds : CheckerPhaseBounds state.ghost entry.en.s)
    (known : nbe.Known.new entry.en.env = ok state.world.known)
    (injectiveNames : Levels.NamesInjective before.env.name_keys)
    (recursorRead : CNameReads before.env declaration.name recursorName)
    (parameterReadings : Levels.ParamsRead before.env.name_keys declaration.params.val keys)
    (signatureRead : ExprReads before.t before.env noLocals declaration.ty expression)
    (rhsReadings : ∀ np ni nm minors rules k parent,
      declaration.kind = .Recursor np ni nm minors rules k parent →
      ∀ rule ∈ rules.val, ∃ expression, ExprReads before.t before.env noLocals rule.rhs expression)
    (run : inductive.check_recursor_rules before declaration = ok (.Ok (), after)) :
    ∃ (checked : check.Checker) (target : ConstructorState names checked),
      checked.en.t = after.t ∧ checked.en.env = after.env ∧ checked.en.s = after.checks ∧
      ReadingExtends before.t after.t before.env after.env ∧
      CheckingJobExtension state target ∧
      CheckerPhaseBounds target.ghost checked.en.s ∧
      (Nonempty (CheckedBody target.world keys declaration.ty) ∧
        FullCheckTemplate target.world keys declaration.ty) ∧
      ∀ np ni nm minors rules k parent,
        declaration.kind = .Recursor np ni nm minors rules k parent →
        ∀ rule ∈ rules.val, Nonempty (CheckedBody target.world keys rule.rhs) ∧
          FullCheckTemplate target.world keys rule.rhs := by
  obtain ⟨checker, checked, created, checkerEnvironment, checking, returned⟩ :=
    check_recursor_rules_checker run
  have created' : check.Checker.new entry.en.t entry.en.env entry.en.s declaration.params = ok checker := by
    simpa only [snapshot.1, snapshot.2.1, snapshot.2.2] using created
  obtain ⟨fresh, sameWorld, _, _, freshFrame, freshBounds⟩ := constructorState_fresh state
    bounds.contexts bounds.catalog bounds.scopes known
    (by
      rw [snapshot.2.1]
      exact parameterReadings.imp (fun _ _ reading => by
        obtain ⟨structuralName, read, equal⟩ := reading
        exact ⟨structuralName, read, equal⟩)) created'
  obtain ⟨termsEq, envEq, _⟩ := checker_new_shape created
  obtain ⟨calls⟩ := recursor_rules_preActivation_checks checking
  obtain ⟨target, growth, signature, rules⟩ := calls.source_templates core readback gate fresh
    (by simpa only [envEq] using injectiveNames)
    (by simpa only [envEq] using recursorRead)
    (by simpa only [envEq] using parameterReadings)
    (by simpa only [termsEq, envEq] using signatureRead)
    (by intro rule member
        obtain ⟨expression, reading⟩ := rhsReadings _ _ _ _ _ _ _ calls.kind rule member
        exact ⟨expression, by simpa only [termsEq, envEq] using reading⟩)
  have parameters : fresh.frame.params = keys := by rw [freshFrame]; rfl
  have targetEnvironment : checked.en.env = after.env := by
    rw [returned]
    exact growth.environment.trans checkerEnvironment
  have readingGrowth : ReadingExtends before.t checked.en.t before.env checked.en.env := by
    simpa only [termsEq, envEq] using growth.reading
  refine ⟨checked, target, by rw [returned], targetEnvironment, by rw [returned], ?_, ?_,
    growth.bounds freshBounds, ?_, ?_⟩
  · simpa only [returned, targetEnvironment] using readingGrowth
  · obtain ⟨initialTerms, initialEnvironment, _⟩ := checker_new_shape created'
    exact ⟨growth.environment.trans initialEnvironment,
      by simpa only [initialTerms] using growth.nodes,
      by simpa only [initialTerms] using growth.levels,
      by simpa only [sameWorld, initialTerms, initialEnvironment] using growth.world⟩
  · have checked : FullCheckTemplate target.world keys declaration.ty := by
      simpa only [parameters] using signature
    exact ⟨⟨checkedBody_of_inv target.invariant
      (by simpa only [returned, targetEnvironment] using signatureRead.mono readingGrowth) checked⟩, checked⟩
  · intro np ni nm minors rs k parent kind rule member
    have sameRules : rs = calls.rules := by
      have same := kind.symm.trans calls.kind
      cases same
      rfl
    rw [sameRules] at member
    obtain ⟨expression, reading⟩ := rhsReadings _ _ _ _ _ _ _ calls.kind rule member
    have checked : FullCheckTemplate target.world keys rule.rhs := by
      simpa only [parameters] using rules rule member
    exact ⟨⟨checkedBody_of_inv target.invariant (reading.mono readingGrowth) checked⟩, checked⟩

/-- Proposed recursor syntax has closed source readings before its rules are
activated, with one structural reading of each formal universe parameter. -/
def ProposedRecursorReads (terms : term.Terms) (environment : env.Environment)
    (declaration : env.Decl) : Prop :=
  ∃ recursorName parameters expression,
    CNameReads environment declaration.name recursorName ∧
    Levels.ParamsRead environment.name_keys declaration.params.val parameters ∧
    ExprReads terms environment noLocals declaration.ty expression ∧
    ∀ np ni nm minors rules k parent,
      declaration.kind = .Recursor np ni nm minors rules k parent →
      ∀ rule ∈ rules.val, ∃ expression, ExprReads terms environment noLocals rule.rhs expression

theorem ProposedRecursorReads.mono {terms target environment environment' declaration}
    (reading : ProposedRecursorReads terms environment declaration)
    (growth : ReadingExtends terms target environment environment') :
    ProposedRecursorReads target environment' declaration := by
  obtain ⟨recursorName, parameters, expression, nameRead, universes, typeRead, rules⟩ := reading
  refine ⟨recursorName, parameters, expression, nameRead.mono growth, ?_, typeRead.mono growth, ?_⟩
  · exact universes.imp (fun _ _ reading => by
      obtain ⟨structuralName, read, equal⟩ := reading
      exact ⟨structuralName, read.mono growth.names, equal⟩)
  · intro np ni nm minors rs k parent kind rule member
    obtain ⟨expression, reading⟩ := rules _ _ _ _ _ _ _ kind rule member
    exact ⟨expression, reading.mono growth⟩

/-- Source certificates for a proposed recursor, issued by its actual checking
run and independent of when the declaration activates its rules. -/
def PreActivationSources (world : World) (declaration : env.Decl) : Prop :=
  ∃ parameters, Levels.ParamsRead world.environment.name_keys declaration.params.val parameters ∧
    (Nonempty (CheckedBody world parameters declaration.ty) ∧
      FullCheckTemplate world parameters declaration.ty) ∧
    ∀ np ni nm minors rules k parent,
      declaration.kind = .Recursor np ni nm minors rules k parent →
      ∀ rule ∈ rules.val, Nonempty (CheckedBody world parameters rule.rhs) ∧
        FullCheckTemplate world parameters rule.rhs

theorem PreActivationSources.mono {source target declaration}
    (certificates : PreActivationSources source declaration)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (extension : WorldExtends source target) (closed : source.Closed) :
    PreActivationSources target declaration := by
  obtain ⟨parameters, universes, ⟨⟨signature⟩, signatureCheck⟩, rules⟩ := certificates
  refine ⟨parameters, ?_, ⟨⟨signature.mono growth⟩, signatureCheck.replay extension closed⟩, ?_⟩
  · exact universes.imp (fun _ _ reading => by
      obtain ⟨structuralName, read, equal⟩ := reading
      exact ⟨structuralName, read.mono growth.names, equal⟩)
  · intro np ni nm minors rs k parent kind rule member
    obtain ⟨⟨body⟩, checked⟩ := rules _ _ _ _ _ _ _ kind rule member
    exact ⟨⟨body.mono growth⟩, checked.replay extension closed⟩

/-- Rule activation transports the actual pre-install full checks, while
retaining their original source bodies and formal-parameter readings. -/
theorem PreActivationSources.activate {source target declaration}
    (certificates : PreActivationSources source declaration)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (activation : WorldActivates source target) (closed : source.Closed) :
    PreActivationSources target declaration := by
  obtain ⟨parameters, universes, ⟨⟨signature⟩, signatureCheck⟩, rules⟩ := certificates
  refine ⟨parameters, ?_, ⟨⟨signature.mono growth⟩, signatureCheck.activate activation closed⟩, ?_⟩
  · exact universes.imp (fun _ _ reading => by
      obtain ⟨structuralName, read, equal⟩ := reading
      exact ⟨structuralName, read.mono growth.names, equal⟩)
  · intro np ni nm minors rs k parent kind rule member
    obtain ⟨⟨body⟩, checked⟩ := rules _ _ _ _ _ _ _ kind rule member
    exact ⟨⟨body.mono growth⟩, checked.activate activation closed⟩

/-- The actual pre-activation templates, transported across activation, issue
identity rule certificates for the installed declarations. No rule-typing
certificate from a later check is used. -/
theorem PreActivationSources.installed_rules {world raw names engine}
    (certificates : PreActivationSources world raw)
    (matching : StructuralWorldMatches world names engine) (nodes : world.SyntaxStored)
    (installed : lookupDecl world.environment raw.name = ok (some raw)) :
    ∀ declaration np ni nm minors rules k parent rule,
      world.decl raw.name = some declaration →
      declaration.kind = .Recursor np ni nm minors rules k parent → rule ∈ rules.val →
      Nonempty (CheckedRule world raw.name declaration rule) := by
  obtain ⟨parameters, universes, signature, checks⟩ := certificates
  intro declaration np ni nm minors rules k parent rule declared kind member
  obtain ⟨actual, lookup, reading⟩ := matching.declLookup declared
  have lookup' : lookupDecl world.environment raw.name = ok (some actual) := by
    simpa only [matching.environment] using lookup
  have same : actual = raw := Option.some.inj (Result.ok_injective (lookup'.symm.trans installed))
  subst actual
  have info : DeclInfoReads world.environment raw declaration := by
    simpa only [matching.environment] using reading
  have parametersEq : declaration.params = parameters :=
    forall₂_functional (r := CNameReads world.environment) CNameReads.functional info.params universes
  apply checked_rule_of_installed_template matching nodes declared kind member
  rw [parametersEq]
  exact (checks _ _ _ _ _ _ _ (info.kind.symm.trans kind) rule member).2

/-- Ordered recursor checks retain the exact parser state at every phase boundary. -/
inductive RecursorCheckingSequence : parse.Input → List env.Decl → parse.Input → Prop
  | nil {input} : RecursorCheckingSequence input [] input
  | cons {before middle after declaration rest} :
      inductive.check_recursor_rules before declaration = ok (.Ok (), middle) →
      RecursorCheckingSequence middle rest after →
      RecursorCheckingSequence before (declaration :: rest) after

private theorem check_computation_rules_loop_sequence :
    ∀ iter before after,
      inductive.check_computation_rules_loop iter before = ok (.Ok (), after) →
      RecursorCheckingSequence before (iter.slice.val.drop iter.i) after := by
  partial_induct inductive.check_computation_rules_loop
  intro rec ih iter before after run
  dsimp only at run
  obtain ⟨⟨item, next⟩, step, run⟩ := bind_eq_ok run
  have remaining := slice_next_remaining env.Decl _ _ _ step
  dsimp only [NextRemaining] at remaining
  cases item with
  | none =>
    cases Result.ok_injective run
    rw [remaining]
    exact .nil
  | some declaration =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
    obtain ⟨⟨verdict, middle⟩, checked, run⟩ := bind_eq_ok run
    cases verdict with
    | Err error => simp at run
    | Ok result =>
      cases result
      rw [remaining]
      exact .cons checked (ih _ _ _ run)

/-- Accepted computation-rule checking has an ordered source-check sequence. -/
theorem check_computation_rules_sequence {before after declarations}
    (run : inductive.check_computation_rules before declarations = ok (.Ok (), after)) :
    RecursorCheckingSequence before declarations.val after := by
  unfold inductive.check_computation_rules at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at run
  simpa only [List.drop_zero] using check_computation_rules_loop_sequence _ _ _ run

/-- Every recursor check supplies the initialization bounds for the next one.
The ordered phase preserves all earlier signature and RHS source certificates
in its final world, with no intermediate invariant or bounds premise. -/
theorem RecursorCheckingSequence.source_certificates
    {before after declarations names entry}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame)
    (sequence : RecursorCheckingSequence before declarations after)
    (state : ConstructorState names entry)
    (snapshot : entry.en.t = before.t ∧ entry.en.env = before.env ∧ entry.en.s = before.checks)
    (bounds : CheckerPhaseBounds state.ghost entry.en.s)
    (known : nbe.Known.new entry.en.env = ok state.world.known)
    (injectiveNames : Levels.NamesInjective before.env.name_keys)
    (readings : ∀ declaration ∈ declarations, ProposedRecursorReads before.t before.env declaration) :
    ∃ (checked : check.Checker) (target : ConstructorState names checked),
      (checked.en.t = after.t ∧ checked.en.env = after.env ∧ checked.en.s = after.checks) ∧
      CheckingJobExtension state target ∧ CheckerPhaseBounds target.ghost checked.en.s ∧
      ∀ declaration ∈ declarations, PreActivationSources target.world declaration := by
  induction sequence generalizing entry with
  | nil =>
    exact ⟨entry, state, snapshot, ⟨rfl, List.prefix_refl _, List.prefix_refl _, .refl _ _ _⟩,
      bounds, by simp⟩
  | @cons before middle after declaration rest call tail ih =>
    obtain ⟨recursorName, parameters, expression, nameRead, universeRead, typeRead, ruleReads⟩ :=
      readings declaration (by simp)
    obtain ⟨checked, current, termsEq, envEq, storeEq, readingGrowth, first, currentBounds, signature, rules⟩ :=
      check_recursor_rules_source_certificates core readback gate state snapshot bounds known
        injectiveNames nameRead universeRead typeRead ruleReads call
    have currentKnown : nbe.Known.new checked.en.env = ok current.world.known := by
      rw [first.environment, first.world.known]
      exact known
    have environmentEq : middle.env = before.env :=
      envEq.symm.trans (first.environment.trans snapshot.2.1)
    have issued : PreActivationSources current.world declaration := by
      refine ⟨parameters, ?_, signature, rules⟩
      exact universeRead.imp (fun _ _ reading => by
        obtain ⟨structuralName, read, equal⟩ := reading
        exact ⟨structuralName, by
          simpa only [← current.invariant.world.environment, envEq] using read.mono readingGrowth.names,
          equal⟩)
    obtain ⟨finished, target, finalSnapshot, last, finalBounds, checkedRest⟩ :=
      ih current ⟨termsEq, envEq, storeEq⟩ currentBounds currentKnown
        (by simpa only [environmentEq] using injectiveNames)
        (fun later member => (readings later (by simp [member])).mono readingGrowth)
    refine ⟨finished, target, finalSnapshot, first.trans last, finalBounds, ?_⟩
    intro selected member
    rcases List.mem_cons.mp member with rfl | member
    · exact issued.mono last.worldReading last.world.toWorldExtends (inv_closed current.invariant)
    · exact checkedRest selected member

/-- The executable computation phase issues every proposed signature and RHS
source, retaining the complete final state and all reused-store bounds. -/
theorem check_computation_rules_source_certificates
    {before after declarations names entry}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame)
    (state : ConstructorState names entry)
    (snapshot : entry.en.t = before.t ∧ entry.en.env = before.env ∧ entry.en.s = before.checks)
    (bounds : CheckerPhaseBounds state.ghost entry.en.s)
    (known : nbe.Known.new entry.en.env = ok state.world.known)
    (injectiveNames : Levels.NamesInjective before.env.name_keys)
    (readings : ∀ declaration ∈ declarations.val, ProposedRecursorReads before.t before.env declaration)
    (run : inductive.check_computation_rules before declarations = ok (.Ok (), after)) :
    ∃ (checked : check.Checker) (target : ConstructorState names checked),
      (checked.en.t = after.t ∧ checked.en.env = after.env ∧ checked.en.s = after.checks) ∧
      CheckingJobExtension state target ∧ CheckerPhaseBounds target.ghost checked.en.s ∧
      ∀ declaration ∈ declarations.val, PreActivationSources target.world declaration :=
  (check_computation_rules_sequence run).source_certificates core readback gate
    state snapshot bounds known injectiveNames readings

/-- An actual checking-and-activation run exports its precise pre-activation
state and issues installed rule sources in every matching activated world.
Syntax growth through installation follows from the executed overwrite trace. -/
theorem CheckedRuleActivation.source_certificates
    {before after declarations names entry}
    (activation : CheckedRuleActivation before after declarations)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names entry)
    (snapshot : entry.en.t = before.t ∧ entry.en.env = before.env ∧ entry.en.s = before.checks)
    (bounds : CheckerPhaseBounds state.ghost entry.en.s)
    (known : nbe.Known.new entry.en.env = ok state.world.known)
    (injectiveNames : Levels.NamesInjective before.env.name_keys)
    (readings : ∀ raw ∈ declarations.val, ProposedRecursorReads before.t before.env raw) :
    ∃ (checked : check.Checker) (current : ConstructorState names checked),
      (checked.en.t = activation.checked.t ∧ checked.en.env = activation.checked.env ∧
        checked.en.s = activation.checked.checks) ∧
      CheckingJobExtension state current ∧ CheckerPhaseBounds current.ghost checked.en.s ∧
      (∀ raw ∈ declarations.val, PreActivationSources current.world raw) ∧
      ∀ (world : World) targetNames engine,
        StructuralWorldMatches world targetNames engine →
        (engine.t = after.t ∧ engine.env = after.env) → world.SyntaxStored →
        WorldActivates current.world world →
        ∀ raw ∈ declarations.val, lookupDecl after.env raw.name = ok (some raw) →
        ∀ declaration np ni nm minors rules k parent rule,
          world.decl raw.name = some declaration →
          declaration.kind = .Recursor np ni nm minors rules k parent → rule ∈ rules.val →
          Nonempty (CheckedRule world raw.name declaration rule) := by
  obtain ⟨checked, current, finalSnapshot, growth, retained, sources⟩ :=
    check_computation_rules_source_certificates core readback gate state snapshot bounds known
      injectiveNames readings activation.checking
  refine ⟨checked, current, finalSnapshot, growth, retained, sources, ?_⟩
  intro world targetNames engine matching targetSnapshot nodes worldActivation raw member installed
  obtain ⟨environment, store, frame, overrides, reset⟩ := install_rules_spec activation.installation
  have sameTerms : world.terms = current.world.terms := by
    rw [← matching.storage, targetSnapshot.1, frame, ← finalSnapshot.1,
      current.invariant.world.storage]
  have sameNames : world.environment.name_keys = current.world.environment.name_keys := by
    rw [← matching.environment, targetSnapshot.2, frame, overrides.names.1,
      ← finalSnapshot.2.1, current.invariant.world.environment]
  have syntaxGrowth : ReadingExtends current.world.terms world.terms
      current.world.environment world.environment := by
    exact ⟨by rw [sameTerms]; exact .refl _, by rw [sameTerms]; exact .refl _,
      by rw [sameNames]; exact .refl _⟩
  have activeSources := (sources raw member).activate syntaxGrowth worldActivation (inv_closed current.invariant)
  apply activeSources.installed_rules matching nodes
  simpa only [← matching.environment, targetSnapshot.2] using installed

end Kernel.Proof.Inductive
