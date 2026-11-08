import Proof.Native.Parameters
import Proof.ConLeche
import ConLeche.Model.Reading.Levels

open ConLeche

namespace Kernel.Proof.Native

universe v
variable {V : Type v} [SetTheory V]

/-- Bound reading equality transports the source model's type reading at the
assignments induced positionally by each declaration's own parameter list.
`denotePInstLevels` uses the source `EnvModel.acval_params` law; no equality of
raw parameter names or of the two induced assignments is assumed. -/
theorem boundReadingEq_denote_type {image : Env} (m : Model.EnvModel V image)
    {a b : ConstantInfo} (h : BoundReadingEq a b) (us : List Level)
    (hu : us.length = a.toConstantVal.levelParams.length) (φ : Name → Nat) (d : Nat) :
    Verify.denote m.acval image (Level.substFn φ a.toConstantVal.levelParams us) d a.toConstantVal.type =
      Verify.denote m.acval image (Level.substFn φ b.toConstantVal.levelParams us) d b.toConstantVal.type := by
  rw [← Model.denotePInstLevels m φ a.toConstantVal.levelParams us,
    ← Model.denotePInstLevels m φ b.toConstantVal.levelParams us, h.type us hu]

/-- Bound reading equality transports a definition's source reading at the
positional assignments. The environment model, its parameter dependence law
and interpretation agreement with the destination reading must be supplied
by the source-model bridge, rather than inferred from syntactic matching. -/
theorem boundReadingEq_denote_definition {image : Env} (m : Model.EnvModel V image)
    {a b : ConstantVal} {body body' : Expr} {ha hb : ReducibilityHint}
    (h : BoundReadingEq (.defnInfo a body ha) (.defnInfo b body' hb))
    (us : List Level) (hu : us.length = a.levelParams.length) (φ : Name → Nat) (d : Nat) :
    Verify.denote m.acval image (Level.substFn φ a.levelParams us) d body =
      Verify.denote m.acval image (Level.substFn φ b.levelParams us) d body' := by
  rw [← Model.denotePInstLevels m φ a.levelParams us,
    ← Model.denotePInstLevels m φ b.levelParams us, h.definition_bodies us hu]

/-- Successful source readings of bound-equivalent definition bodies have the
same interpretation at every bound valuation. Both readings use their own
positional `Level.substFn` assignment. -/
theorem boundReadingEq_definition_interp {image : Env} (m : Model.EnvModel V image)
    {a b : ConstantVal} {body body' : Expr} {ha hb : ReducibilityHint}
    (h : BoundReadingEq (.defnInfo a body ha) (.defnInfo b body' hb))
    (us : List Level) (hu : us.length = a.levelParams.length) (φ : Name → Nat) (d : Nat)
    {A B : Term.Term}
    (hA : Verify.denote m.acval image (Level.substFn φ a.levelParams us) d body = some A)
    (hB : Verify.denote m.acval image (Level.substFn φ b.levelParams us) d body' = some B)
    (ρ : Nat → V) : Semantics.interp V ρ A = Semantics.interp V ρ B := by
  have hab := boundReadingEq_denote_definition m h us hu φ d
  rw [hA, hB] at hab
  exact congrArg (Semantics.interp V ρ) (Option.some.inj hab)

end Kernel.Proof.Native
