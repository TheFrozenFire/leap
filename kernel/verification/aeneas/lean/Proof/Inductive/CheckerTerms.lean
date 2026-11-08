import Proof.Inductive.CheckerConversion
import Proof.Inductive.TermsExtension

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- Term-level evaluation is the evaluation contract at the root environment; a successful call keeps the term storage and supplies its evaluation derivation and the evaluator invariant. -/
theorem checker_eval_term_terms {W names} (core : Needs.EvaluatorCore W names)
    {before : nbe.Engine} {e out G Δ σ locals}
    (h : nbe.Engine.eval_term before e = ok out)
    (inv : Inv W G Δ names before)
    (hw : Terms.TermsWF before.t before.env locals)
    (root : EnvRep (Rd.ofEngine names before) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : TermScoped W Δ.termLocals.length e) :
    Needs.TermsEnginePost W names G Δ before out locals
      (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ nbe.ROOT e)
        (fun d a => EvalD W d σ e a) Δ' G') := by
  unfold nbe.Engine.eval_term at h
  obtain ⟨⟨r, en⟩, call, h⟩ := bind_eq_ok h
  exact Needs.TermsEnginePost.of_verdict inv hw
    ((Needs.eval core).1 before nbe.ROOT e _ call G Δ σ inv root below
      (inv.handles.root_usable G rfl Δ) scopeInput) h

/-- Term-level inference retains its requested checking grade and inferred code; a successful call keeps the term storage. -/
theorem checker_infer_term_terms {W names} (core : Needs.EvaluatorCore W names)
    {before : nbe.Engine} {e check out G Δ σ locals}
    (h : nbe.Engine.infer_term before check e = ok out)
    (inv : Inv W G Δ names before)
    (hw : Terms.TermsWF before.t before.env locals)
    (root : EnvRep (Rd.ofEngine names before) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : TermScoped W Δ.termLocals.length e) :
    Needs.TermsEnginePost W names G Δ before out locals
      (fun Δ' G' => ValOut σ.Below (G.termOrigin W Δ nbe.ROOT e)
        (fun d a => InferD W d (if check then .full else .io) σ e a) Δ' G') := by
  unfold nbe.Engine.infer_term at h
  obtain ⟨⟨r, en⟩, call, h⟩ := bind_eq_ok h
  exact Needs.TermsEnginePost.of_verdict inv hw
    (Needs.infer core before check nbe.ROOT e _ call G Δ σ inv root below
      (inv.handles.root_usable G rfl Δ) scopeInput) h

end Kernel.Proof.Inductive
