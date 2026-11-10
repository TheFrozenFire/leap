import Proof.Nbe.StoredSyntax
import Proof.Nbe.InferAgreement
import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- The mathematical reading of a full check under an empty root has no loose bound indices. -/
theorem _root_.Kernel.Proof.Spec.ExprReads.closed_of_full_check
    {W Δ environment assignment term expression type}
    (nodes : W.SyntaxStored) (reading : ExprReads W.terms environment assignment term expression)
    (checked : InferD W Δ .full (.mk id []) term type) : expression.bvarBound = 0 := by
  have template : FullCheckTemplate W Δ.params term := ⟨Δ, type, rfl, checked⟩
  exact (reading.closed_iff nodes).mp template.closed

/-- A bound-variable-closed source term ignores captured cells at a fixed universe substitution. -/
theorem closed_argument_agree {W environment assignment argument expression σ σ'}
    (nodes : W.SyntaxStored) (reading : ExprReads W.terms environment assignment argument expression)
    (closed : expression.bvarBound = 0) (levels : σ.subst = σ'.subst) :
    Agree W argument σ σ' :=
  ⟨levels, fun i mentioned => ((reading.closed_iff nodes).mpr closed i mentioned).elim⟩

/-- A closed argument's evaluation is valid under every capture with the same universe substitution. -/
theorem EvalD.closed_argument {W Δ environment assignment argument expression σ σ' value}
    (evaluated : EvalD W Δ σ argument value)
    (nodes : W.SyntaxStored) (reading : ExprReads W.terms environment assignment argument expression)
    (closed : expression.bvarBound = 0) (levels : σ.subst = σ'.subst) :
    EvalD W Δ σ' argument value :=
  evaluated.agree (closed_argument_agree nodes reading closed levels)

/-- In an evaluator frame, a closed argument's inference is valid under every capture with the same universe substitution. -/
theorem InferD.closed_argument {W G Δ names engine environment assignment argument expression σ σ' grade type}
    (checked : InferD W Δ grade σ argument type)
    (invariant : Inv W G Δ names engine)
    (nodes : W.SyntaxStored) (reading : ExprReads W.terms environment assignment argument expression)
    (closed : expression.bvarBound = 0) (levels : σ.subst = σ'.subst) :
    InferD W Δ grade σ' argument type :=
  checked.agree_of_rigidFree invariant.frame.rigidFree
    (closed_argument_agree nodes reading closed levels)

end Kernel.Proof.Nbe
