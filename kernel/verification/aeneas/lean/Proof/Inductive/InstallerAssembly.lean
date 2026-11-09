import Proof.Inductive.AddInstallation
import Proof.Inductive.ExecutableCertificates
import Proof.Inductive.ReplacementCertificates
import Proof.Inductive.GeneratedRecursorKinds
import Proof.Inductive.InstallerReadiness
import Proof.Inductive.ConstructorSourcePhases
import Proof.Inductive.ComputationIssuance
import Proof.Inductive.ProvisionalUniverseSupport
import Proof.Nbe.CoreSpec
import Proof.Inductive.InstallerEntryInitialization
import Proof.Inductive.GenerateConstructorState

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

private theorem supplied_recursors {generated actuals replacements sourceNames}
    (verified : ∀ actual ∈ actuals, ∃ expected ∈ generated,
      generated.find? (fun d => decide (d.name = actual.d.name)) = some expected ∧
      SuppliedMetadataAgrees actual expected sourceNames)
    (selected : suppliedDeclarations generated actuals = some replacements) :
    RecursorDeclarations replacements := by
  induction actuals generalizing replacements with
  | nil => simp only [suppliedDeclarations, Option.some.injEq] at selected; subst replacements; simp [RecursorDeclarations]
  | cons actual rest ih =>
    obtain ⟨expected, member, found, metadata⟩ := verified actual (by simp)
    cases tail : suppliedDeclarations generated rest with
    | none => simp [suppliedDeclarations, found, tail] at selected
    | some remaining =>
      simp only [suppliedDeclarations, found, tail] at selected
      cases Option.some.inj selected
      intro raw included
      rcases List.mem_cons.mp included with rfl | included
      · obtain ⟨_, _, _, _, np, ni, nm, minors, ar, er, k, parent, expectedParent,
          actualKind, expectedKind, _⟩ := metadata
        exact ⟨np, ni, nm, minors, ar, k, expectedParent, by simp [suppliedDeclaration, actualKind, expectedKind]⟩
      · exact ih (fun item present => verified item (by simp [present])) tail raw included

/-- The public installer's actual declaration effects, including nested rollback,
checked rule activation, supplied replacement and omitted-recursor removal. -/
structure InstallerTrace (before after : parse.Input) where
  generatedState : parse.Input
  additions : List env.Decl
  replacements : List env.Decl
  generated : alloc.vec.Vec env.Decl
  installed : DeclarationAdditions before.env generatedState.env additions
  replaced : PrunedOverrides generatedState.env after.env replacements generated.val
  constructors : Slice inductive.Ctor
  prepared : parse.Input
  formers : Slice inductive.Ind
  recnames : Slice U32
  preparation : InstallerPreparation before prepared formers recnames
  generation : ∃ recursive reflexive,
    inductive.generate_nested prepared formers constructors recnames =
      ok (.Ok (generated, recursive, reflexive), generatedState)
  constructorPhase : ConstructorSignaturePhase constructors
  constructorEntries : ∀ raw ∈ additions, ∀ parent parameters fields,
    raw.kind = .Constructor parent parameters fields →
    ∃ ctor ∈ constructors.val, raw.name = ctor.d.name ∧ raw.ty = ctor.d.ty ∧ raw.params = ctor.d.params
  ruleCheckpoint : parse.Input
  ruleActivation : CheckedRuleActivation ruleCheckpoint generatedState generated.deref
  replacementRecursors : RecursorDeclarations replacements
  nonDefinition : ∀ raw ∈ additions ++ replacements, ∀ value hints, raw.kind ≠ .Definition value hints

/-- Successful ordinary or nested public installation has the same final trace.
Only recursors are supplied replacements; the installer creates no definitions. -/
theorem installer_trace {before after value}
    (accepted : inductive.add before value = ok (.Ok (), after)) :
    Nonempty (InstallerTrace before after) := by
  obtain ⟨prepared, generatedState, verified, inds, ctors, recnames, supplied, sourceNames,
    generated, recursive, reflexive, used, replacements, generation, verification,
    validation, selected, overrides, flags, present, baseline, preparation⟩ := add_installation accepted
  obtain ⟨preparation⟩ := preparation
  obtain ⟨first, names, head, namesRead, additions, checkpoint, ⟨activation⟩⟩ :=
    generate_nested_declarations generation
  obtain ⟨constructorPhase⟩ := generate_nested_constructor_signature_phase generation
  obtain ⟨checked, selectedDeclarations, environment, verifications, selected', _⟩ := verify_recs_spec verification
  have selected'' : suppliedDeclarations generated.deref.val supplied.val = some replacements := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using selected
  have same : selectedDeclarations = replacements := Option.some.inj (selected'.symm.trans selected'')
  have suppliedKinds := supplied_recursors verifications.metadata selected'
  rw [same] at suppliedKinds
  have generatedKinds := generate_nested_recursor_kinds generation
  refine ⟨⟨generatedState, _, replacements, generated,
    additions.maps baseline.symm rfl, overrides, ctors, prepared, inds, recnames,
    preparation, ⟨recursive, reflexive, generation⟩, constructorPhase,
    ?_, checkpoint, activation, suppliedKinds, ?_⟩⟩
  · intro raw member parent parameters fields kind
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · obtain ⟨former, present, rfl⟩ := List.mem_map.mp member
        cases kind
      · obtain ⟨ctor, present, rfl⟩ := List.mem_map.mp member
        exact ⟨ctor, present, rfl, rfl, rfl⟩
    · obtain ⟨np, ni, nm, minors, rules, k, parent', recursor⟩ := generatedKinds raw member
      rw [recursor] at kind
      cases kind
  · intro raw member value hints impossible
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · rcases List.mem_append.mp member with member | member
        · obtain ⟨former, _, rfl⟩ := List.mem_map.mp member
          cases impossible
        · obtain ⟨ctor, _, rfl⟩ := List.mem_map.mp member
          cases impossible
      · obtain ⟨np, ni, nm, minors, rules, k, parent, kind⟩ := generatedKinds raw member
        rw [kind] at impossible
        cases impossible
    · obtain ⟨np, ni, nm, minors, rules, k, parent, kind⟩ := suppliedKinds raw member
      rw [kind] at impossible
      cases impossible

theorem InstallerTrace.coverage {before after} (trace : InstallerTrace before after) {handle raw}
    (found : lookupDecl after.env handle = ok (some raw)) :
    lookupDecl before.env handle = ok (some raw) ∨
      raw ∈ trace.additions ++ trace.replacements ∧ raw.name = handle := by
  rcases trace.replaced.coverage found with old | ⟨member, key⟩
  · rcases trace.installed.coverage handle raw old with old | ⟨member, key⟩
    · exact .inl old
    · exact .inr ⟨List.mem_append_left _ member, key⟩
  · exact .inr ⟨List.mem_append_right _ member, key⟩

/-- A final constructor is retained from the input or has exactly one of the
original signatures covered by the executed constructor phase. Supplied
recursors and omission pruning introduce no constructor source obligations. -/
theorem InstallerTrace.constructor_coverage {before after}
    (trace : InstallerTrace before after) {handle raw parent parameters fields}
    (found : lookupDecl after.env handle = ok (some raw))
    (kind : raw.kind = .Constructor parent parameters fields) :
    lookupDecl before.env handle = ok (some raw) ∨
      ∃ ctor ∈ trace.constructors.val, ctor.d.name = handle ∧
        raw.ty = ctor.d.ty ∧ raw.params = ctor.d.params := by
  rcases trace.coverage found with old | ⟨member, key⟩
  · exact .inl old
  · rcases List.mem_append.mp member with addition | replacement
    · obtain ⟨ctor, present, nameEq, typeEq, paramsEq⟩ :=
        trace.constructorEntries raw addition parent parameters fields kind
      exact .inr ⟨ctor, present, nameEq.symm.trans key, typeEq, paramsEq⟩
    · obtain ⟨np, ni, nm, minors, rules, k, owner, recursor⟩ :=
        trace.replacementRecursors raw replacement
      rw [recursor] at kind
      cases kind

namespace Needs

/-- Source type checks for declarations actually emitted by the installer trace. -/
def InstallerTypeSources {before after} (trace : InstallerTrace before after) (W : World) : Prop :=
  ∀ raw ∈ trace.additions ++ trace.replacements, ∀ declaration,
    W.decl raw.name = some declaration → Nonempty (CheckedBody W declaration.params declaration.ty)

/-- Persistent constructor checks retain extension from their original checking source. -/
def InstallerConstructorSources {before after} (trace : InstallerTrace before after) (W : World) : Prop :=
  ∀ raw ∈ trace.additions ++ trace.replacements, ∀ declaration parent params fields,
    W.decl raw.name = some declaration → declaration.kind = .Constructor parent params fields →
    Nonempty (CheckedConstructorType W declaration.params declaration.ty)

/-- Field sorts and conditional universe bounds issued by the constructor checks. -/
def InstallerFieldLevels {before after} (trace : InstallerTrace before after) (W : World) : Prop :=
  ∀ raw ∈ trace.additions ++ trace.replacements, ∀ declaration parent params fields,
    W.decl raw.name = some declaration → declaration.kind = .Constructor parent params fields →
    Nonempty (ConstructorFieldLevelCheck W raw.name declaration parent params fields)

/-- Rule sources come from checks before activation and retain supplied replacement links. -/
def InstallerRuleSources {before after} (trace : InstallerTrace before after) (W : World) : Prop :=
  ∀ raw ∈ trace.additions ++ trace.replacements, ∀ declaration np ni nm minors rules k parent rule,
    W.decl raw.name = some declaration → declaration.kind = .Recursor np ni nm minors rules k parent →
    rule ∈ rules.val → Nonempty (CheckedRule W raw.name declaration rule)

end Needs

/-- Final logical lookup agrees with raw declarations, without requiring the
rest of the structural evaluator invariant. -/
def DeclarationLookupReads (W : World) : Prop :=
  ∀ handle declaration, W.decl handle = some declaration →
    ∃ raw, lookupDecl W.environment handle = ok (some raw) ∧
      DeclInfoReads W.environment raw declaration

/-- A final trace classifies every logical declaration as a retained source binding
or an actual emitted declaration, including after omission pruning. -/
theorem InstallerTrace.world_coverage {before after source target sourceNames sourceEngine}
    (trace : InstallerTrace before after)
    (sourceMatching : StructuralWorldMatches source sourceNames sourceEngine)
    (targetRead : DeclarationLookupReads target)
    (sourceEnvironment : source.environment = before.env)
    (targetEnvironment : target.environment = after.env)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment) :
    ∀ handle declaration, target.decl handle = some declaration →
      source.decl handle = some declaration ∨
        ∃ raw ∈ trace.additions ++ trace.replacements, raw.name = handle := by
  intro handle declaration found
  obtain ⟨raw, lookup, targetRead⟩ := targetRead handle declaration found
  rw [targetEnvironment] at lookup
  rcases trace.coverage lookup with old | ⟨member, key⟩
  · obtain ⟨original, declared, sourceRead⟩ := sourceMatching.declaration_of_lookup
      (by simpa only [sourceEnvironment] using old)
    have same := (sourceRead.mono growth).functional targetRead
    exact .inl (same ▸ declared)
  · exact .inr ⟨raw, member, key⟩

/-- The final source certificates use declaration lookup and syntax growth;
they do not require a target structural invariant or its universe-support clause. -/
theorem InstallerTrace.checkedDeclarations
    {before after source target sourceNames sourceEngine}
    (trace : InstallerTrace before after)
    (initialMatching : WorldMatches source sourceNames sourceEngine)
    (targetRead : DeclarationLookupReads target)
    (sourceEnvironment : source.environment = before.env)
    (targetEnvironment : target.environment = after.env)
    (syntaxGrowth : ReadingExtends source.terms target.terms source.environment target.environment)
    (worldGrowth : WorldExtends source target)
    (typeSources : Needs.InstallerTypeSources trace target)
    (constructorSources : Needs.InstallerConstructorSources trace target)
    (ruleSources : Needs.InstallerRuleSources trace target) : CheckedDeclarations target := by
  have coverage := trace.world_coverage initialMatching.toStructuralWorldMatches targetRead
    sourceEnvironment targetEnvironment syntaxGrowth
  constructor
  · intro handle declaration found
    rcases coverage handle declaration found with old | ⟨raw, member, key⟩
    · obtain ⟨body⟩ := initialMatching.checkedDeclarations.types _ _ old
      exact ⟨body.mono syntaxGrowth⟩
    · exact typeSources raw member declaration (key.symm ▸ found)
  · intro handle declaration value hints found kind
    obtain ⟨actual, lookup, reading⟩ := targetRead handle declaration found
    rcases trace.coverage (by simpa only [targetEnvironment] using lookup) with old | emitted
    · obtain ⟨previous, present, previousRead⟩ :=
        initialMatching.toStructuralWorldMatches.declaration_of_lookup
          (by simpa only [sourceEnvironment] using old)
      have same := (previousRead.mono syntaxGrowth).functional reading
      subst previous
      obtain ⟨checked⟩ := initialMatching.checkedDeclarations.definitions _ _ _ _ present kind
      exact ⟨checked.mono syntaxGrowth worldGrowth⟩
    · exact False.elim (trace.nonDefinition actual emitted.1 value hints (reading.kind.symm.trans kind))
  · intro handle declaration np ni nm minors rules k parent rule found kind member
    rcases coverage handle declaration found with old | ⟨raw, included, key⟩
    · obtain ⟨body⟩ := initialMatching.checkedDeclarations.rules _ _ _ _ _ _ _ _ _ _ old kind member
      exact ⟨body.mono syntaxGrowth⟩
    · subst handle
      exact ruleSources raw included declaration np ni nm minors rules k parent rule found kind member
  · intro handle declaration parent params fields found kind
    rcases coverage handle declaration found with old | ⟨raw, member, key⟩
    · obtain ⟨body⟩ := initialMatching.checkedDeclarations.constructorTypes _ _ _ _ _ old kind
      exact ⟨body.mono syntaxGrowth worldGrowth⟩
    · exact constructorSources raw member declaration parent params fields (key.symm ▸ found) kind

/-- Installer source issuance establishes declaration support before constructing
the target structural invariant. Only syntax growth and the type/rule source
certificates are needed; current-world derivation transport is independent. -/
theorem InstallerTrace.declarationUniverseSupport
    {before after source target sourceNames sourceEngine}
    (trace : InstallerTrace before after)
    (initialMatching : WorldMatches source sourceNames sourceEngine)
    (targetRead : DeclarationLookupReads target)
    (sourceEnvironment : source.environment = before.env)
    (targetEnvironment : target.environment = after.env)
    (syntaxGrowth : ReadingExtends source.terms target.terms source.environment target.environment)
    (typeSources : Needs.InstallerTypeSources trace target)
    (ruleSources : Needs.InstallerRuleSources trace target)
    (nodes : target.SyntaxStored)
    (levelRead : ∀ handle level,
      LevelReads target.environment.name_keys target.terms.u.levels handle level →
      target.level handle = some (fun assignment => level.eval assignment)) :
    DeclarationUniverseSupport target := by
  have coverage := trace.world_coverage initialMatching.toStructuralWorldMatches targetRead
    sourceEnvironment targetEnvironment syntaxGrowth
  constructor
  · intro handle declaration found
    rcases coverage handle declaration found with retained | ⟨raw, member, key⟩
    · obtain ⟨body⟩ := initialMatching.checkedDeclarations.types _ _ retained
      exact (body.mono syntaxGrowth).universeSupport_of_levels levelRead nodes
    · obtain ⟨body⟩ := typeSources raw member declaration (key.symm ▸ found)
      exact body.universeSupport_of_levels levelRead nodes
  · intro handle declaration value hints found kind _
    obtain ⟨actual, lookup, reading⟩ := targetRead handle declaration found
    rcases trace.coverage (by simpa only [targetEnvironment] using lookup) with old | emitted
    · obtain ⟨previous, present, previousRead⟩ :=
        initialMatching.toStructuralWorldMatches.declaration_of_lookup
          (by simpa only [sourceEnvironment] using old)
      have same := (previousRead.mono syntaxGrowth).functional reading
      subst previous
      obtain ⟨checked⟩ := initialMatching.checkedDeclarations.definitions _ _ _ _ present kind
      exact (checked.toCheckedBody.mono syntaxGrowth).universeSupport_of_levels levelRead nodes
    · exact False.elim (trace.nonDefinition actual emitted.1 value hints (reading.kind.symm.trans kind))
  · intro handle declaration np ni nm minors rules k parent rule found kind member
    rcases coverage handle declaration found with retained | ⟨raw, included, key⟩
    · obtain ⟨body⟩ := initialMatching.checkedDeclarations.rules _ _ _ _ _ _ _ _ _ _ retained kind member
      exact (body.body.mono syntaxGrowth).universeSupport_of_levels levelRead nodes
    · subst handle
      obtain ⟨body⟩ := ruleSources raw included declaration np ni nm minors rules k parent rule found kind member
      exact body.body.universeSupport_of_levels levelRead nodes

/-- The final ordinary or nested trace establishes world matching from retained
source checks and four explicit per-declaration issuance obligations. -/
theorem InstallerTrace.worldMatches
    {before after source target sourceNames targetNames sourceEngine targetEngine G frame}
    (trace : InstallerTrace before after)
    (initialMatching : WorldMatches source sourceNames sourceEngine)
    (finalInvariant : Inv target G frame targetNames targetEngine)
    (sourceEnvironment : source.environment = before.env)
    (targetEnvironment : target.environment = after.env)
    (syntaxGrowth : ReadingExtends source.terms target.terms source.environment target.environment)
    (worldGrowth : WorldExtends source target)
    (typeSources : Needs.InstallerTypeSources trace target)
    (constructorSources : Needs.InstallerConstructorSources trace target)
    (fieldLevels : Needs.InstallerFieldLevels trace target)
    (ruleSources : Needs.InstallerRuleSources trace target) :
    WorldMatches target targetNames targetEngine := by
  have targetRead : DeclarationLookupReads target := by
    intro handle declaration found
    obtain ⟨raw, lookup, reading⟩ := finalInvariant.world.declLookup found
    exact ⟨raw, by simpa only [finalInvariant.world.environment] using lookup,
      by simpa only [finalInvariant.world.environment] using reading⟩
  have coverage := trace.world_coverage initialMatching.toStructuralWorldMatches targetRead
    sourceEnvironment targetEnvironment syntaxGrowth
  apply WorldMatches.of_inv finalInvariant
    (trace.checkedDeclarations initialMatching targetRead sourceEnvironment targetEnvironment
      syntaxGrowth worldGrowth typeSources constructorSources ruleSources)
  intro handle declaration parent params fields found kind
  rcases coverage handle declaration found with old | ⟨raw, member, key⟩
  · obtain ⟨body⟩ := initialMatching.constructorFieldLevels _ _ _ _ _ old kind
    exact ⟨body.mono syntaxGrowth⟩
  · subst handle
    exact fieldLevels raw member declaration parent params fields found kind

namespace Needs

/-- The evaluator's string-exposure universe obligation, independently of installation. -/
def CoreStringExposure (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ W, (∃ G frame engine, Inv W G frame names engine) → StringExposureUniverse W

/-- Query-oriented replay for the evaluator's unordered conversion cache. -/
def CoreCacheOrientation (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ W, NeedsBC.OrientedCacheReplaySpec W names

/-- Constant-head materialization at the evaluator's projection prefix. -/
def CoreProjectionHead (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ W, ProjectionConstantHeadValueBT W names

end Needs

/-- Final installer exports for evaluator clients and subsequent reader jobs. -/
structure InstallerConclusion (W : World) (names : verified_arena.Arena env.NameKey)
    (engine : nbe.Engine) : Prop where
  matching : WorldMatches W names engine
  constructorFields : NeedsBR.ConstructorFieldsBound W
  universeSupport : DeclarationUniverseSupport W
  complete : WorldComplete W
  checkerReady : Reader.NamesCoherent engine.env → Reader.NamesRendered engine.env →
    ∀ store parameters, Reader.CheckerWorldReady names engine.t engine.env store parameters
  core : CoreObligations names

/-- Public installation, covering both ordinary and nested blocks, establishes all
final world exports and the evaluator obligation bundle. The checking-source
issuance premises are separate from final invariant propagation and the three
remaining evaluator-side obligations. -/
theorem add_worldMatches_and_core
    {before after value source target sourceNames names sourceStore sourceParams sourceChecker targetEngine G frame}
    (accepted : inductive.add before value = ok (.Ok (), after))
    (initialMatching : WorldMatches source sourceNames sourceChecker.en)
    (entryConstructorClosure : Needs.InstallerEntryConstructorClosure before.env)
    (sourceCreated : check.Checker.new before.t before.env sourceStore sourceParams = ok sourceChecker)
    (finalInvariant : Inv target G frame names targetEngine)
    (finalSnapshot : targetEngine.t = after.t ∧ targetEngine.env = after.env)
    (syntaxGrowth : ReadingExtends source.terms target.terms source.environment target.environment)
    (worldGrowth : WorldExtends source target)
    (typeSources : ∀ trace : InstallerTrace before after, Needs.InstallerTypeSources trace target)
    (constructorSources : ∀ trace : InstallerTrace before after, Needs.InstallerConstructorSources trace target)
    (fieldLevels : ∀ trace : InstallerTrace before after, Needs.InstallerFieldLevels trace target)
    (ruleSources : ∀ trace : InstallerTrace before after, Needs.InstallerRuleSources trace target)
    (stringExposure : Needs.CoreStringExposure names)
    (cacheOrientation : Needs.CoreCacheOrientation names)
    (projectionHead : Needs.CoreProjectionHead names) :
    InstallerConclusion target names targetEngine := by
  obtain ⟨trace⟩ := installer_trace accepted
  have sourceShape := checker_new_shape sourceCreated
  have matching := trace.worldMatches initialMatching finalInvariant
    (initialMatching.environment.symm.trans sourceShape.2.1)
    (finalInvariant.world.environment.symm.trans finalSnapshot.2)
    syntaxGrowth worldGrowth (typeSources trace) (constructorSources trace)
    (fieldLevels trace) (ruleSources trace)
  exact ⟨matching, NeedsBR.constructorFieldsBound_of_matching matching.toStructuralWorldMatches,
    matching.declarationUniverseSupport, matching.worldComplete,
    fun coherent rendered store parameters => matching.checkerWorldReady coherent rendered store parameters,
    ⟨stringExposure, cacheOrientation, projectionHead⟩⟩

end Kernel.Proof.Inductive
