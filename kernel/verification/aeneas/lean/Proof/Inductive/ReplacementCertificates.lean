import Proof.Inductive.PackageAssembly
import Proof.Inductive.ConstructorTypeProvenance

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- An overwrite sequence retains every lookup outside the replaced names. -/
theorem Overrides.retains_away {before after declarations handle declaration}
    (trace : Overrides before after declarations)
    (absent : ∀ replacement ∈ declarations, replacement.name ≠ handle)
    (found : lookupDecl before handle = ok (some declaration)) :
    lookupDecl after handle = ok (some declaration) := by
  have missing : declarations.reverse.find? (fun d => decide (d.name = handle)) = none := by
    apply List.find?_eq_none.mpr
    intro replacement member
    simp [absent replacement (by simpa using member)]
  rw [lookupDecl_eq, trace.lookup handle, missing]
  simpa only [lookupDecl_eq] using found

/-- Every verified supplied declaration replaces a generated recursor, with its exact source lookup retained. -/
theorem supplied_declarations_recursor_sources {environment : env.Environment} {generated declarations : List env.Decl}
    {actuals : List inductive.Rec} {sourceNames : List U32}
    (present : ∀ declaration ∈ generated, lookupDecl environment declaration.name = ok (some declaration))
    (verified : ∀ actual ∈ actuals, ∃ expected ∈ generated,
      generated.find? (fun d => decide (d.name = actual.d.name)) = some expected ∧
      SuppliedMetadataAgrees actual expected sourceNames)
    (selected : suppliedDeclarations generated actuals = some declarations) :
    ∀ replacement ∈ declarations, ∃ previous, lookupDecl environment replacement.name = ok (some previous) ∧
      ∃ np ni nm minors rules k parent, previous.kind = .Recursor np ni nm minors rules k parent := by
  induction actuals generalizing declarations with
  | nil =>
    simp only [suppliedDeclarations, Option.some.injEq] at selected
    subst declarations
    simp
  | cons actual rest ih =>
    obtain ⟨expected, member, found, agreement⟩ := verified actual (by simp)
    cases tail : suppliedDeclarations generated rest with
    | none => simp [suppliedDeclarations, found, tail] at selected
    | some remaining =>
      simp only [suppliedDeclarations, found, tail] at selected
      cases Option.some.inj selected
      intro replacement included
      rcases List.mem_cons.mp included with rfl | included
      · obtain ⟨_, _, key, _, np, ni, nm, minors, ar, er, k, parent, expectedParent,
          actualKind, expectedKind, rules⟩ := agreement
        exact ⟨expected, by simpa only [suppliedDeclaration, ← key] using present expected member,
          np, ni, nm, minors, er, k, expectedParent, expectedKind⟩
      · exact ih (fun item member => verified item (by simp [member])) tail replacement included

/-- Successful supplied-recursors verification preserves every definition's exact value and declared type: its actual replacements target only recursors. -/
theorem verify_recs_retains_definition {before after recs generated sourceNames handle declaration value hints}
    (recursors : RecursorDeclarations generated.val)
    (present : ∀ raw ∈ generated.val, lookupDecl before.env raw.name = ok (some raw))
    (accepted : inductive.verify_recs before recs generated sourceNames = ok (.Ok (), after))
    (found : lookupDecl before.env handle = ok (some declaration))
    (kind : declaration.kind = .Definition value hints) : lookupDecl after.env handle = ok (some declaration) := by
  obtain ⟨checked, declarations, environment, verified, selected, frame, _⟩ := verify_recs_spec accepted
  obtain ⟨declarations', selected', replacements⟩ := verify_recs_installation accepted
  have same := Option.some.inj (selected.symm.trans selected')
  subst declarations'
  have sources := supplied_declarations_recursor_sources present verified.metadata selected
  apply replacements.retains_away _ _ found
  · intro replacement member equal
    obtain ⟨previous, prior, np, ni, nm, minors, rules, k, parent, previousKind⟩ := sources replacement member
    rw [equal] at prior
    have same := Option.some.inj (Result.ok_injective (prior.symm.trans found))
    subst previous
    rw [kind] at previousKind
    cases previousKind
  · intro generatedDecl member equal
    have prior := present generatedDecl member
    rw [equal] at prior
    have same := Option.some.inj (Result.ok_injective (prior.symm.trans found))
    obtain ⟨np, ni, nm, minors, rules, k, parent, previousKind⟩ := recursors generatedDecl member
    rw [same, kind] at previousKind
    cases previousKind

/-- Recursor replacement retains every declaration in an original checking source that predates the replaced names. The generated checking world may contain the declarations being replaced. -/
theorem Overrides.checking_source_declarations
    {source checking target sourceNames targetNames sourceEngine targetEngine declarations}
    (trace : Overrides checking.environment target.environment declarations)
    (checkingMatching : StructuralWorldMatches checking sourceNames sourceEngine)
    (targetMatching : StructuralWorldMatches target targetNames targetEngine)
    (growth : ReadingExtends checking.terms target.terms checking.environment target.environment)
    (origin : WorldExtends source checking)
    (fresh : ∀ replacement ∈ declarations, source.decl replacement.name = none) :
    ∀ handle declaration, source.decl handle = some declaration → target.decl handle = some declaration := by
  intro handle declaration found
  have current := origin.decl handle declaration found
  obtain ⟨raw, lookup, reading⟩ := checkingMatching.declLookup current
  rw [checkingMatching.environment] at lookup reading
  have away : ∀ replacement ∈ declarations, replacement.name ≠ handle := by
    intro replacement member equal
    have absent := fresh replacement member
    rw [equal, found] at absent
    cases absent
  have retained := trace.retains_away away lookup
  obtain ⟨actual, declared, targetRead⟩ := targetMatching.declaration_of_lookup retained
  have same := (reading.mono growth).functional targetRead
  simpa only [same] using declared

/-- Fresh generation names are absent from every earlier checking source. This identifies the original constructor-checking phase rather than the provisional recursor world. -/
theorem DeclarationAdditions.absent_checking_source
    {source before after : World} {names engine generated}
    (effect : DeclarationAdditions before.environment after.environment generated)
    (matching : StructuralWorldMatches before names engine)
    (origin : WorldExtends source before) :
    ∀ declaration ∈ generated, source.decl declaration.name = none := by
  intro declaration member
  cases present : source.decl declaration.name with
  | none => rfl
  | some info =>
    obtain ⟨raw, found, reading⟩ := matching.declLookup (origin.decl _ _ present)
    rw [matching.environment, effect.fresh declaration member] at found
    cases Result.ok_injective found

/-- A retained source predating fresh recursor generation keeps all its declarations after those recursors are replaced. The source's original derivation can therefore be transported once the unchanged syntax and native fields are supplied. -/
theorem Overrides.checking_source_declarations_of_fresh
    {source before checking target beforeNames checkingNames targetNames beforeEngine checkingEngine targetEngine generated declarations}
    (effect : DeclarationAdditions before.environment checking.environment generated)
    (trace : Overrides checking.environment target.environment declarations)
    (beforeMatching : StructuralWorldMatches before beforeNames beforeEngine)
    (checkingMatching : StructuralWorldMatches checking checkingNames checkingEngine)
    (targetMatching : StructuralWorldMatches target targetNames targetEngine)
    (growth : ReadingExtends checking.terms target.terms checking.environment target.environment)
    (original : WorldExtends source before) (current : WorldExtends source checking)
    (replaced : ∀ replacement ∈ declarations, ∃ generatedDecl ∈ generated,
      generatedDecl.name = replacement.name) :
    ∀ handle declaration, source.decl handle = some declaration → target.decl handle = some declaration := by
  apply trace.checking_source_declarations checkingMatching targetMatching growth current
  intro replacement member
  obtain ⟨generatedDecl, present, key⟩ := replaced replacement member
  rw [← key]
  exact effect.absent_checking_source beforeMatching original generatedDecl present

/-- A final overwritten binding comes from the actual replacement list; every other final binding is the exact earlier evaluator declaration. -/
theorem Overrides.world_coverage
    {source target sourceNames targetNames sourceEngine targetEngine declarations}
    (trace : Overrides source.environment target.environment declarations)
    (sourceMatching : StructuralWorldMatches source sourceNames sourceEngine)
    (targetMatching : StructuralWorldMatches target targetNames targetEngine)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment) :
    ∀ handle declaration, target.decl handle = some declaration →
      source.decl handle = some declaration ∨ ∃ raw ∈ declarations, raw.name = handle := by
  intro handle declaration found
  obtain ⟨raw, lookup, targetRead⟩ := targetMatching.declLookup found
  rw [targetMatching.environment, lookupDecl_eq, trace.lookup handle] at lookup
  cases selected : declarations.reverse.find? (fun d => decide (d.name = handle)) with
  | some replacement =>
    exact .inr ⟨replacement, by simpa using List.mem_of_find?_eq_some selected,
      by simpa using List.find?_some selected⟩
  | none =>
    rw [selected] at lookup
    obtain ⟨original, declared, sourceRead⟩ := sourceMatching.declaration_of_lookup
      (by simpa only [lookupDecl_eq] using lookup)
    have same := (sourceRead.mono growth).functional
      (by simpa only [targetMatching.environment] using targetRead)
    simpa only [same] using Or.inl declared

/-- Retained constructor certificates preserve their original checking snapshots and extend directly from those snapshots to the replacement target. No extension from the generated recursor world is required. -/
def RetainedConstructorSources (source target : World) : Prop :=
  ∀ handle declaration parent params fields,
    source.decl handle = some declaration → declaration.kind = .Constructor parent params fields →
    ∃ certificate : CheckedConstructorType source declaration.params declaration.ty,
      WorldExtends certificate.source target

/-- Definition values retain the original full checking source and its direct extension to the replacement target. -/
def RetainedDefinitionSources (source target : World) : Prop :=
  ∀ handle declaration value hints,
    source.decl handle = some declaration → declaration.kind = .Definition value hints →
    ∃ certificate : CheckedDefinitionValue source declaration.params value declaration.ty,
      WorldExtends certificate.source target

/-- Exact declaration overwrites combine new source certificates with the retained checking snapshots. Rules retain their original generated checks and comparison links, while constructors retain direct extensions from their original checking sources. -/
theorem Overrides.checkedDeclarations
    {source target sourceNames targetNames sourceEngine targetEngine declarations}
    (trace : Overrides source.environment target.environment declarations)
    (sourceMatching : StructuralWorldMatches source sourceNames sourceEngine)
    (targetMatching : StructuralWorldMatches target targetNames targetEngine)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (earlier : CheckedDeclarations source)
    (constructorSources : RetainedConstructorSources source target)
    (definitionSources : RetainedDefinitionSources source target)
    (installed : ∀ raw ∈ declarations, InstalledDeclarationCertificates target raw) : CheckedDeclarations target := by
  have coverage := trace.world_coverage sourceMatching targetMatching growth
  constructor
  · intro handle declaration found
    rcases coverage handle declaration found with old | ⟨raw, member, key⟩
    · obtain ⟨certificate⟩ := earlier.types handle declaration old
      exact ⟨certificate.mono growth⟩
    · exact (installed raw member).type declaration (key.symm ▸ found)
  · intro handle declaration value hints found kind
    rcases coverage handle declaration found with old | ⟨raw, member, key⟩
    · obtain ⟨certificate, origin⟩ := definitionSources handle declaration value hints old kind
      exact ⟨certificate.retarget growth origin⟩
    · exact (installed raw member).definition declaration value hints (key.symm ▸ found) kind
  · intro handle declaration np ni nm minors rules k parent rule found kind member
    rcases coverage handle declaration found with old | ⟨raw, rawMember, key⟩
    · obtain ⟨certificate⟩ := earlier.rules handle declaration np ni nm minors rules k parent rule old kind member
      exact ⟨certificate.mono growth⟩
    · subst handle
      exact (installed raw rawMember).rules declaration np ni nm minors rules k parent rule found kind member
  · intro handle declaration parent params fields found kind
    rcases coverage handle declaration found with old | ⟨raw, member, key⟩
    · obtain ⟨certificate, origin⟩ := constructorSources handle declaration parent params fields old kind
      exact ⟨certificate.retarget growth origin⟩
    · exact (installed raw member).constructorType declaration parent params fields (key.symm ▸ found) kind

/-- Declaration replacement preserves the source field-universe checks of retained constructors; replacement constructors carry their own original checks. -/
theorem Overrides.constructorFieldLevels
    {source target sourceNames targetNames sourceEngine targetEngine declarations}
    (trace : Overrides source.environment target.environment declarations)
    (sourceMatching : StructuralWorldMatches source sourceNames sourceEngine)
    (targetMatching : StructuralWorldMatches target targetNames targetEngine)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (earlier : ConstructorFieldLevels source)
    (installed : ∀ raw ∈ declarations, InstalledDeclarationCertificates target raw) : ConstructorFieldLevels target := by
  have coverage := trace.world_coverage sourceMatching targetMatching growth
  intro handle declaration parent params fields found kind
  rcases coverage handle declaration found with old | ⟨raw, member, key⟩
  · obtain ⟨certificate⟩ := earlier handle declaration parent params fields old kind
    exact ⟨certificate.mono growth⟩
  · subst handle
    exact (installed raw member).constructorFieldLevels declaration parent params fields found kind

/-- A completed supplied-recursors overwrite establishes final world matching from actual replacement certificates and retained original checking sources. -/
theorem Overrides.worldMatches
    {source target sourceNames targetNames sourceEngine targetEngine declarations G Δ}
    (trace : Overrides source.environment target.environment declarations)
    (sourceMatching : WorldMatches source sourceNames sourceEngine)
    (targetInvariant : Inv target G Δ targetNames targetEngine)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (constructorSources : RetainedConstructorSources source target)
    (definitionSources : RetainedDefinitionSources source target)
    (installed : ∀ raw ∈ declarations, InstalledDeclarationCertificates target raw) :
    WorldMatches target targetNames targetEngine :=
  WorldMatches.of_inv targetInvariant
    (trace.checkedDeclarations sourceMatching.toStructuralWorldMatches targetInvariant.world growth
      sourceMatching.checkedDeclarations constructorSources definitionSources installed)
    (trace.constructorFieldLevels sourceMatching.toStructuralWorldMatches targetInvariant.world growth
      sourceMatching.constructorFieldLevels installed)

/-- The actual supplied-recursors installation uses the overwrite bridge while retaining all original type, value and rule checking sources. -/
theorem declare_supplied_worldMatches
    {before after recs generated source target sourceNames targetNames sourceEngine targetEngine G Δ}
    (call : inductive.declare_supplied before recs generated = ok after)
    (sourceMatching : WorldMatches source sourceNames sourceEngine)
    (targetInvariant : Inv target G Δ targetNames targetEngine)
    (sourceEnvironment : source.environment = before.env)
    (targetEnvironment : target.environment = after.env)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (constructorSources : RetainedConstructorSources source target)
    (definitionSources : RetainedDefinitionSources source target)
    (installed : ∀ declarations, suppliedDeclarations generated.val recs.val = some declarations →
      ∀ raw ∈ declarations, InstalledDeclarationCertificates target raw) :
    WorldMatches target targetNames targetEngine := by
  obtain ⟨declarations, environment, selected, final, trace⟩ := declare_supplied_spec call
  have targetEnv : target.environment = environment := by rw [targetEnvironment, final]
  have actual : Overrides source.environment target.environment declarations := by
    simpa only [sourceEnvironment, targetEnv] using trace
  exact actual.worldMatches sourceMatching targetInvariant growth constructorSources definitionSources
    (installed declarations selected)

end Kernel.Proof.Inductive
