import Proof.Inductive.CheckingInterpretation
import Proof.Levels.EntryPoints

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe
open Inductive

/-- A constructor's original field-universe check. The installed signature has the same source expression and formal universes; the result level reads the exact argument supplied to the accepted `check_ctor`. The mathematical field checks retain their original declaration environment. -/
structure ConstructorFieldLevelCheck (W : World) (handle : U32) (declaration : DeclInfo)
    (parent : U32) (nparams nfields : Usize) where
  before : check.Checker
  after : check.Checker
  raw : inductive.Ctor
  formers : Slice inductive.Ind
  arguments : Slice U32
  levels : Slice U32
  names : Slice U32
  resultHandle : U32
  reflexive : Bool
  shapes : alloc.vec.Vec (Option U32)
  constructor : Constructor
  block : Block
  parameters : List Local
  result : ConLeche.Level
  view : ConstructorView
  nameEq : raw.d.name = handle
  type : raw.d.ty = declaration.ty
  parentEq : raw.induct = parent
  fields : raw.fields = nfields
  parameterCount : parameters.length = nparams.val
  constructorParameters : constructor.nparams = nparams.val
  constructorFields : constructor.nfields = nfields.val
  formalParameters : constructor.signature.levelParams = declaration.params
  universes : List.Forall₂ (CNameReads before.en.env) raw.d.params.val declaration.params
  parentReading : CNameReads before.en.env parent constructor.parent
  sourceReading : ExprReads before.en.t before.en.env noLocals raw.d.ty constructor.signature.type
  targetReading : ExprReads W.terms W.environment noLocals declaration.ty constructor.signature.type
  resultReading : LevelReads before.en.env.name_keys before.en.t.u.levels resultHandle result
  call : inductive.check_ctor before raw formers arguments levels resultHandle names = ok (.Ok (reflexive, shapes), after)
  checked : ConstructorChecked (Checking.interpretation before.en.env declaration.params)
    block parameters result constructor view

/-- Each opened field retains exactly the universe inequality recorded by `ConstructorChecked`. Proposition-valued results impose no field-level inequality. -/
theorem ConstructorFieldLevelCheck.fieldLevels {W handle declaration parent nparams nfields}
    (certificate : ConstructorFieldLevelCheck W handle declaration parent nparams nfields)
    {index field} (present : certificate.view.fields[index]? = some field) :
    ∃ level, (Checking.interpretation certificate.before.en.env declaration.params).hasType
      (certificate.parameters ++ certificate.view.fields.take index) false field.type (.sort level) ∧
      (¬ LevelEq certificate.result .zero → LevelLE level certificate.result) :=
  (certificate.checked.2.2.2.2.2 index field present).2

/-- Syntax growth preserves the original checking call, source telescope and field-level inequalities. The source world is retained across recursor replacement. -/
def ConstructorFieldLevelCheck.mono {source target handle declaration parent nparams nfields}
    (certificate : ConstructorFieldLevelCheck source handle declaration parent nparams nfields)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment) :
    ConstructorFieldLevelCheck target handle declaration parent nparams nfields :=
  { certificate with targetReading := certificate.targetReading.mono growth }

/-- Every installed constructor retains its original accepted check, exact signature reading, opened field telescope and result-universe reading, including `result ≠ 0 → fieldLevel ≤ result`. -/
def ConstructorFieldLevels (W : World) : Prop :=
  ∀ handle declaration parent nparams nfields,
    W.decl handle = some declaration → declaration.kind = .Constructor parent nparams nfields →
    Nonempty (ConstructorFieldLevelCheck W handle declaration parent nparams nfields)

/-- Appended syntax with declarations fixed preserves all installed constructor field-universe certificates. -/
theorem ConstructorFieldLevels.replay {source target}
    (certificates : ConstructorFieldLevels source)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (declarations : target.decl = source.decl) : ConstructorFieldLevels target := by
  intro handle declaration parent nparams nfields installed kind
  rw [declarations] at installed
  obtain ⟨certificate⟩ := certificates handle declaration parent nparams nfields installed kind
  exact ⟨certificate.mono growth⟩

/-- An empty declaration world has no constructor field-universe obligations. -/
theorem ConstructorFieldLevels.empty {W} (empty : ∀ handle, W.decl handle = none) :
    ConstructorFieldLevels W := by
  intro handle declaration parent params fields found kind
  rw [empty] at found
  cases found

/-- The accepted zero-or-inequality guard has the same mathematical consequence as the constructor certificate. Both levels are read in the store where the guard executes. -/
theorem constructor_field_level_guard {terms : term.Terms} {names field result fieldLevel resultLevel}
    (storage : Levels.UniversesWF names terms.u)
    (fieldRead : LevelReads names terms.u.levels field fieldLevel)
    (resultRead : LevelReads names terms.u.levels result resultLevel)
    (zeroRead : LevelReads names terms.u.levels 0#u32 .zero)
    (accepted : universe.Terms.level_eq terms result 0#u32 = ok true ∨
      universe.Terms.level_le terms field result = ok true) :
    ¬ LevelEq resultLevel .zero → LevelLE fieldLevel resultLevel := by
  intro nonzero
  rcases accepted with zero | bounded
  · exact (nonzero (Levels.terms_level_eq_sound storage resultRead zeroRead zero)).elim
  · exact Levels.terms_level_le_sound storage fieldRead resultRead bounded

end Kernel.Proof.Nbe
