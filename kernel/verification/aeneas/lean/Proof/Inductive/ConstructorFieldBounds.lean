import Proof.Inductive.CheckedExtractionCount
import Proof.Inductive.GenerationRecursorMetadata
import Proof.Inductive.KLikeMetadata
import Proof.Nbe.NeedsBR

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Constructor metadata whose field count fits the projection representation. -/
def ConstructorFieldsGood (declaration : env.Decl) : Prop :=
  ∀ parent params fields, declaration.kind = .Constructor parent params fields → fields.val ≤ U32.max

/-- Every installed constructor has a representable field count. -/
def ConstructorFieldsInvariant (environment : env.Environment) : Prop :=
  ∀ handle declaration, lookupDecl environment handle = ok (some declaration) →
    ConstructorFieldsGood declaration

/-- The accepted checking telescope bounds the declared count directly from its stored source type, independently of generation's separate field opening. -/
theorem CheckedConstructorTelescope.fields_bound {before after ctor inds params levels result names source reflexive}
    (witness : CheckedConstructorTelescope before ctor inds params levels result names source)
    (checked : inductive.check_ctor before ctor inds params levels result names = ok (.Ok reflexive, after)) :
    ctor.fields.val ≤ U32.max :=
  constructor_fields_bound witness.sourceInvariant.terms witness.sourceRead (witness.count checked).symm

/-- Exact fresh installation retains earlier constructor bounds and adds the package's bounds. -/
theorem DeclarationAdditions.constructorFields {before after declarations}
    (effect : DeclarationAdditions before after declarations)
    (old : ConstructorFieldsInvariant before)
    (package : ∀ declaration ∈ declarations, ConstructorFieldsGood declaration) :
    ConstructorFieldsInvariant after := by
  intro handle declaration present
  rcases effect.coverage handle declaration present with previous | ⟨member, _⟩
  · exact old handle declaration previous
  · exact package declaration member

/-- Ordinary generation installs the checked constructor bounds; generated type formers and recursors introduce no additional constructor metadata. -/
theorem generate_constructorFields {before after inds ctors recnames decls recursive reflexive}
    (old : ConstructorFieldsInvariant before.env)
    (bounds : ∀ ctor ∈ ctors.val, ctor.fields.val ≤ U32.max)
    (run : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    ConstructorFieldsInvariant after.env := by
  obtain ⟨first, names, _, _, additions⟩ := generate_declarations run
  obtain ⟨_, _, _, _, _, _, metadata⟩ := generate_recursor_arguments run
  apply additions.constructorFields old
  intro declaration member parent params fields kind
  rcases List.mem_append.mp member with base | recursor
  · rcases List.mem_append.mp base with former | constructor
    · obtain ⟨source, _, rfl⟩ := List.mem_map.mp former
      cases kind
    · obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp constructor
      cases kind
      exact bounds source sourceMember
  · obtain ⟨_, _, _, _, _, generatedKind, _⟩ := metadata declaration recursor
    rw [generatedKind] at kind
    cases kind

/-- Exact replacement uses the replacement metadata for occupied names and retains bounds for all unchanged constructors. -/
theorem Overrides.constructorFields {before after declarations}
    (trace : Overrides before after declarations)
    (old : ConstructorFieldsInvariant before)
    (package : ∀ declaration ∈ declarations, ConstructorFieldsGood declaration) :
    ConstructorFieldsInvariant after := by
  intro handle declaration present
  rcases trace.coverage present with previous | ⟨member, _⟩
  · exact old handle declaration previous
  · exact package declaration member

/-- Accepted supplied metadata always installs a recursor, and hence introduces no constructor field count. -/
theorem SuppliedMetadataAgrees.constructorFields {actual expected names}
    (agreement : SuppliedMetadataAgrees actual expected names) :
    ConstructorFieldsGood (suppliedDeclaration actual.d expected) := by
  obtain ⟨_, _, _, _, np, ni, nm, minors, ar, er, k, parent, expectedParent,
    actualKind, expectedKind, _⟩ := agreement
  intro parent' params fields kind
  simp only [suppliedDeclaration, actualKind, expectedKind] at kind
  cases kind

/-- Every declaration selected by supplied verification retains the recursor kind. -/
theorem supplied_declarations_constructorFields {generated actuals declarations names}
    (checked : ∀ actual ∈ actuals, ∃ expected ∈ generated,
      generated.find? (fun d => decide (d.name = actual.d.name)) = some expected ∧
      SuppliedMetadataAgrees actual expected names)
    (selected : suppliedDeclarations generated actuals = some declarations) :
    ∀ declaration ∈ declarations, ConstructorFieldsGood declaration := by
  induction actuals generalizing declarations with
  | nil =>
    simp only [suppliedDeclarations, Option.some.injEq] at selected
    subst declarations
    simp
  | cons actual rest ih =>
    obtain ⟨expected, _, found, agreement⟩ := checked actual (by simp)
    cases tail : suppliedDeclarations generated rest with
    | none => simp [suppliedDeclarations, found, tail] at selected
    | some remaining =>
      simp only [suppliedDeclarations, found, tail] at selected
      have equal : suppliedDeclaration actual.d expected :: remaining = declarations := Option.some.inj selected
      subst declarations
      intro declaration member
      rcases List.mem_cons.mp member with rfl | member
      · exact agreement.constructorFields
      · exact ih (fun source hs => checked source (by simp [hs])) tail declaration member

/-- Actual public supplied verification preserves all installed constructor field bounds. -/
theorem verify_recs_constructorFields {before after recs generated names}
    (old : ConstructorFieldsInvariant before.env)
    (accepted : inductive.verify_recs before recs generated names = ok (.Ok (), after)) :
    ConstructorFieldsInvariant after.env := by
  obtain ⟨_, declarations, _, verification, selected, _, _⟩ := verify_recs_spec accepted
  obtain ⟨declarations', selected', replacements⟩ := verify_recs_installation accepted
  have same : declarations = declarations' := Option.some.inj (selected.symm.trans selected')
  subst declarations'
  exact replacements.constructorFields old (supplied_declarations_constructorFields verification.metadata
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using selected))

end Kernel.Proof.Inductive

namespace Kernel.Proof.Nbe

/-- The installer's exact constructor metadata discharges the evaluator's field-bound requirement in its structurally matching world. -/
theorem StructuralWorldMatches.constructorFieldsBound {W names engine}
    (world : StructuralWorldMatches W names engine)
    (installed : Inductive.ConstructorFieldsInvariant engine.env) : NeedsBR.ConstructorFieldsBound W := by
  intro handle declaration parent params fields found kind
  obtain ⟨raw, present, reading⟩ := world.declLookup found
  exact installed handle raw present parent params fields (reading.kind.symm.trans kind)

end Kernel.Proof.Nbe
