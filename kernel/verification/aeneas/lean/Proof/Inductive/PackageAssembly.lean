import Proof.Inductive.DeclarationEffects
import Proof.Inductive.StoredSyntax
import Proof.Nbe.StructuralNames

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- A declaration record has one logical evaluator reading at fixed structural names. -/
theorem _root_.Kernel.Proof.Nbe.DeclInfoReads.functional {environment raw first second}
    (left : DeclInfoReads environment raw first) (right : DeclInfoReads environment raw second) : first = second := by
  have parameters := forall₂_functional (r := CNameReads environment) CNameReads.functional left.params right.params
  cases first
  cases second
  cases left
  cases right
  simp_all

/-- Appended syntax and structural names retain a declaration record's evaluator reading. -/
theorem _root_.Kernel.Proof.Nbe.DeclInfoReads.mono {terms terms' environment environment' raw declaration}
    (reading : DeclInfoReads environment raw declaration)
    (growth : ReadingExtends terms terms' environment environment') : DeclInfoReads environment' raw declaration :=
  { reading with params := reading.params.imp (fun _ _ read => read.mono growth) }

/-- An installed raw declaration has its exact evaluator-world record. -/
theorem _root_.Kernel.Proof.Nbe.StructuralWorldMatches.declaration_of_lookup {W names engine handle raw}
    (matching : StructuralWorldMatches W names engine)
    (found : lookupDecl W.environment handle = ok (some raw)) :
    ∃ declaration, W.decl handle = some declaration ∧ DeclInfoReads W.environment raw declaration := by
  rw [← matching.environment] at found
  rcases matching.decls handle with ⟨actual, declaration, lookup, declared, reading⟩ | ⟨missing, _⟩
  · cases Option.some.inj (Result.ok_injective (lookup.symm.trans found))
    exact ⟨declaration, declared, by simpa only [matching.environment] using reading⟩
  · rw [missing] at found
    cases Result.ok_injective found

/-- Checking certificates for one freshly installed declaration. Types, definition bodies and generated rules retain their own source checks. -/
structure InstalledDeclarationCertificates (W : World) (raw : env.Decl) : Prop where
  type : ∀ declaration, W.decl raw.name = some declaration →
    Nonempty (CheckedBody W declaration.params declaration.ty)
  definition : ∀ declaration value hints, W.decl raw.name = some declaration →
    declaration.kind = .Definition value hints → Nonempty (CheckedDefinitionValue W declaration.params value declaration.ty)
  rules : ∀ declaration np ni nm minors rules k parent rule, W.decl raw.name = some declaration →
    declaration.kind = .Recursor np ni nm minors rules k parent → rule ∈ rules.val →
    Nonempty (CheckedRule W raw.name declaration rule)
  constructorType : ∀ declaration parent params fields, W.decl raw.name = some declaration →
    declaration.kind = .Constructor parent params fields →
    Nonempty (CheckedConstructorType W declaration.params declaration.ty)
  constructorFieldLevels : ∀ declaration parent params fields, W.decl raw.name = some declaration →
    declaration.kind = .Constructor parent params fields →
    Nonempty (ConstructorFieldLevelCheck W raw.name declaration parent params fields)

/-- Fresh installation classifies every final declaration as an unchanged earlier declaration or a member of the actual installed package. Structural-name growth preserves the earlier record's formal universe parameters. -/
theorem DeclarationAdditions.world_coverage {source target names sourceEngine targetEngine declarations}
    (effect : DeclarationAdditions source.environment target.environment declarations)
    (sourceMatching : StructuralWorldMatches source names sourceEngine)
    (targetMatching : StructuralWorldMatches target targetEngine.env.name_keys targetEngine)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment) :
    ∀ handle declaration, target.decl handle = some declaration →
      source.decl handle = some declaration ∨ ∃ raw ∈ declarations, raw.name = handle := by
  intro handle declaration found
  obtain ⟨raw, lookup, targetRead⟩ := targetMatching.declLookup found
  rw [targetMatching.environment] at lookup targetRead
  rcases effect.coverage handle raw lookup with earlier | ⟨member, key⟩
  · obtain ⟨original, declared, sourceRead⟩ := sourceMatching.declaration_of_lookup earlier
    have same := (sourceRead.mono growth).functional targetRead
    subst original
    exact .inl declared
  · exact .inr ⟨raw, member, key⟩

/-- Fresh package installation combines retained source snapshots with per-declaration certificates into the final checked-declaration invariant. Constructor source extensions compose through the package's world extension. -/
theorem DeclarationAdditions.checkedDeclarations {source target sourceNames targetNames sourceEngine targetEngine declarations}
    (effect : DeclarationAdditions source.environment target.environment declarations)
    (sourceMatching : StructuralWorldMatches source sourceNames sourceEngine)
    (targetMatching : StructuralWorldMatches target targetNames targetEngine)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (extension : WorldExtends source target)
    (earlier : CheckedDeclarations source)
    (installed : ∀ raw ∈ declarations, InstalledDeclarationCertificates target raw) : CheckedDeclarations target := by
  have coverage := effect.world_coverage sourceMatching
    (by simpa only [targetMatching.nameKeys] using targetMatching) growth
  constructor
  · intro handle declaration found
    rcases coverage handle declaration found with old | ⟨raw, member, key⟩
    · obtain ⟨certificate⟩ := earlier.types handle declaration old
      exact ⟨certificate.mono growth⟩
    · exact (installed raw member).type declaration (key.symm ▸ found)
  · intro handle declaration value hints found kind
    rcases coverage handle declaration found with old | ⟨raw, member, key⟩
    · obtain ⟨certificate⟩ := earlier.definitions handle declaration value hints old kind
      exact ⟨certificate.mono growth extension⟩
    · exact (installed raw member).definition declaration value hints (key.symm ▸ found) kind
  · intro handle declaration np ni nm minors rules k parent rule found kind member
    rcases coverage handle declaration found with old | ⟨raw, rawMember, key⟩
    · obtain ⟨certificate⟩ := earlier.rules handle declaration np ni nm minors rules k parent rule old kind member
      exact ⟨certificate.mono growth⟩
    · subst handle
      exact (installed raw rawMember).rules declaration np ni nm minors rules k parent rule found kind member
  · intro handle declaration parent params fields found kind
    rcases coverage handle declaration found with old | ⟨raw, member, key⟩
    · obtain ⟨certificate⟩ := earlier.constructorTypes handle declaration parent params fields old kind
      exact ⟨certificate.mono growth extension⟩
    · exact (installed raw member).constructorType declaration parent params fields (key.symm ▸ found) kind

/-- Fresh declarations retain earlier constructor field-universe checks and provide the checks of new constructors. -/
theorem DeclarationAdditions.constructorFieldLevels {source target sourceNames targetNames sourceEngine targetEngine declarations}
    (effect : DeclarationAdditions source.environment target.environment declarations)
    (sourceMatching : StructuralWorldMatches source sourceNames sourceEngine)
    (targetMatching : StructuralWorldMatches target targetNames targetEngine)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (earlier : ConstructorFieldLevels source)
    (installed : ∀ raw ∈ declarations, InstalledDeclarationCertificates target raw) : ConstructorFieldLevels target := by
  have coverage := effect.world_coverage sourceMatching
    (by simpa only [targetMatching.nameKeys] using targetMatching) growth
  intro handle declaration parent params fields found kind
  rcases coverage handle declaration found with old | ⟨raw, member, key⟩
  · obtain ⟨certificate⟩ := earlier handle declaration parent params fields old kind
    exact ⟨certificate.mono growth⟩
  · subst handle
    exact (installed raw member).constructorFieldLevels declaration parent params fields found kind

/-- A fresh package's structural matching and source checking certificates establish final `WorldMatches` in the invariant evaluator engine. -/
theorem DeclarationAdditions.worldMatches {source target sourceNames targetNames sourceEngine targetEngine declarations G Δ}
    (effect : DeclarationAdditions source.environment target.environment declarations)
    (sourceMatching : WorldMatches source sourceNames sourceEngine)
    (targetInvariant : Inv target G Δ targetNames targetEngine)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (extension : WorldExtends source target)
    (installed : ∀ raw ∈ declarations, InstalledDeclarationCertificates target raw) : WorldMatches target targetNames targetEngine :=
  WorldMatches.of_inv targetInvariant
    (effect.checkedDeclarations sourceMatching.toStructuralWorldMatches targetInvariant.world growth extension
      sourceMatching.checkedDeclarations installed)
    (effect.constructorFieldLevels sourceMatching.toStructuralWorldMatches targetInvariant.world growth
      sourceMatching.constructorFieldLevels installed)

end Kernel.Proof.Inductive
