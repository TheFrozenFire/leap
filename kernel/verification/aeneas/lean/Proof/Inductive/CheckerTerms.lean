import Proof.Inductive.CheckerConversion

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- Term-level evaluation preserves readable term arenas and `TermsWF`, and supplies its ordinary evaluation derivation and the evaluator invariant in a terms-only extended world. -/
theorem checker_eval_term_terms {W names} (core : Needs.EvaluatorCore W names)
    (extension : Needs.EnginePostTermsExtend names)
    {before : nbe.Engine} {e out G Δ σ locals}
    (h : nbe.Engine.eval_term before e = ok out)
    (inv : Inv W G Δ names before)
    (hw : Terms.TermsWF before.t before.env locals)
    (root : EnvRep (Rd.ofEngine names before) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : TermScoped W Δ.termLocals.length e) :
    Needs.TermsEnginePost W names G Δ before out locals
      (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ nbe.ROOT e)
        (fun d a => EvalD W d σ e a) Δ' G') := by
  exact extension.strengthen W G Δ before out locals _ inv hw (.eval h)
    (checker_eval_term core h inv root below scopeInput)

/-- Term-level inference retains its requested checking grade and inferred code while preserving term arenas and `TermsWF`; its final evaluator invariant is in a terms-only extended world. -/
theorem checker_infer_term_terms {W names} (core : Needs.EvaluatorCore W names)
    (extension : Needs.EnginePostTermsExtend names)
    {before : nbe.Engine} {e check out G Δ σ locals}
    (h : nbe.Engine.infer_term before check e = ok out)
    (inv : Inv W G Δ names before)
    (hw : Terms.TermsWF before.t before.env locals)
    (root : EnvRep (Rd.ofEngine names before) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : TermScoped W Δ.termLocals.length e) :
    Needs.TermsEnginePost W names G Δ before out locals
      (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ nbe.ROOT e)
        (fun d a => InferD W d (if check then .full else .io) σ e a) Δ' G') := by
  exact extension.strengthen W G Δ before out locals _ inv hw (.infer h)
    (checker_infer_term core h inv root below scopeInput)

end Kernel.Proof.Inductive
