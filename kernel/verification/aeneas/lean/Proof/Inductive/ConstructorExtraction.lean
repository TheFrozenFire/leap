import Proof.Inductive.Needs
import Proof.Inductive.MinorArgumentMetadata
import Proof.Inductive.ConstructorArityBound

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Source syntax and the complete store invariant at a constructor's field-extraction call. A total assignment covers retained arena locals as well as the active parameter telescope. -/
structure ConstructorExtractionSource (before : check.Checker) (ctor : inductive.Ctor)
    (params : Slice U32) where
  assignment : U32 → Option ConLeche.Expr
  type : ConLeche.Expr
  parameters : List ConLeche.Expr
  names : Levels.NamesInjective before.en.env.name_keys
  total : ∀ index, ∃ annotation, assignment index = some annotation
  invariant : Terms.StoreInvariant before.en.t before.en.env assignment
  reading : ExprReads before.en.t before.en.env assignment ctor.d.ty type
  parameterReadings : List.Forall₂ (ExprReads before.en.t before.en.env assignment) params.val parameters
  parameterShape : ∀ value ∈ parameters, piArity value = 0

/-- Checker calls that retain declarations and preserve the full store invariant also retain the constructor source and parameter readings used by later extractions. -/
def ConstructorExtractionSource.transport {before after ctor params}
    (source : ConstructorExtractionSource before ctor params)
    (environment : after.en.env = before.en.env)
    (nodes : arenaData before.en.t.scope.nodes <+: arenaData after.en.t.scope.nodes)
    (levels : arenaData before.en.t.u.levels <+: arenaData after.en.t.u.levels)
    (preserved : Needs.StoreInvariantPreserved before.en after.en) :
    ConstructorExtractionSource after ctor params := by
  have growth : ReadingExtends before.en.t after.en.t before.en.env after.en.env :=
    ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, by rw [environment]; exact .refl _⟩
  refine ⟨source.assignment, source.type, source.parameters, ?_, source.total,
    preserved source.assignment ?_ source.invariant,
    source.reading.mono growth, source.parameterReadings.imp (fun _ _ reading => reading.mono growth),
    source.parameterShape⟩
  · simpa only [environment] using source.names
  · intro index _
    obtain ⟨annotation, assigned⟩ := source.total index
    rw [assigned]
    rfl

/-- An actual extraction retains its input source reading and store invariant, exact output field and residual readings, and the invariant and arity established by the two generated telescope calls. -/
structure ConstructorFieldsWitness (params : Slice U32) (ctor : inductive.Ctor)
    (arguments : ConstructorArguments) where
  before : check.Checker
  after : check.Checker
  rest : U32
  source : ConstructorExtractionSource before ctor params
  values : List ConLeche.Expr
  result : ConLeche.Expr
  call : inductive.ctor_fields before ctor params = ok (.Ok (arguments.1, rest), after)
  environment : after.en.env = before.en.env
  invariant : Terms.StoreInvariant after.en.t before.en.env source.assignment
  growth : ReadingExtends before.en.t after.en.t before.en.env before.en.env
  fieldsRead : List.Forall₂ (ExprReads after.en.t before.en.env source.assignment) arguments.1.val values
  restRead : ExprReads after.en.t before.en.env source.assignment rest result
  arity : arguments.1.val.length + params.val.length = piArity source.type

/-- The source-aware witness retains the original extraction certificate. -/
theorem ConstructorFieldsWitness.extracted {params ctor arguments}
    (witness : ConstructorFieldsWitness params ctor arguments) :
    ConstructorFieldsExtracted params ctor arguments :=
  ⟨witness.before, witness.rest, witness.after, witness.call⟩

/-- The actual field-extraction call establishes the source-aware witness, including every returned field's mathematical reading. -/
theorem ctor_fields_witness {before after ctor params arguments rest}
    (source : ConstructorExtractionSource before ctor params)
    (call : inductive.ctor_fields before ctor params = ok (.Ok (arguments.1, rest), after)) :
    ∃ witness : ConstructorFieldsWitness params ctor arguments,
      witness.before = before ∧ witness.after = after ∧ witness.rest = rest ∧ HEq witness.source source := by
  obtain ⟨arity, environment, invariant, growth, values, result, fieldsRead, restRead⟩ :=
    ctor_fields_refine source.names source.total rfl source.invariant source.reading
      source.parameterReadings source.parameterShape call
  exact ⟨⟨before, after, rest, source, values, result, call, environment, invariant, growth,
    fieldsRead, restRead, arity⟩, rfl, rfl, rfl, HEq.rfl⟩

/-- A successful minor premise's field witness refers to its exact initial checker and declaration source. Field extraction is the premise builder's first call. -/
theorem minor_premise_fields_witness {before after ctor shapes inds params levels motives minor fields recursive}
    (source : ConstructorExtractionSource before ctor params)
    (call : inductive.minor_premise before ctor shapes inds params levels motives =
      ok (.Ok (minor, fields, recursive), after)) :
    ∃ witness : ConstructorFieldsWitness params ctor (fields, recursive),
      witness.before = before ∧ HEq witness.source source := by
  obtain ⟨rest, extracted, fieldsCall⟩ := minor_premise_fields call
  obtain ⟨witness, initial, _, _, reading⟩ := ctor_fields_witness (arguments := (fields, recursive)) source fieldsCall
  exact ⟨witness, initial, reading⟩

end Kernel.Proof.Inductive
