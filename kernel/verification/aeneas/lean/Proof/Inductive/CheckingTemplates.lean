import Proof.Inductive.CheckerInfer
import Proof.Nbe.FullCheckTemplate

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- A successful full inference at the identity root supplies the declaration's generic source-check template in the actual extended world. The initial invariant, active-input scope and root reading are supplied at the checking call, independently of the later installation. -/
theorem infer_term_fullCheckTemplate {W names}
    (core : Needs.EvaluatorCore W names)
    {before after : nbe.Engine} {term value G Δ locals parameters}
    (call : nbe.Engine.infer_term before true term = ok (.Ok value, after))
    (invariant : Inv W G Δ names before) (closed : W.Closed)
    (valid : Terms.TermsWF before.t before.env locals)
    (root : EnvRep (Rd.ofEngine names before) nbe.ROOT (.mk id []))
    (scope : TermScoped W Δ.termLocals.length term)
    (params : Δ.params = parameters) :
    ∃ W', TermsWorldExtends W W' before.t after.t before.env ∧
      FullCheckTemplate W' parameters term := by
  obtain ⟨world, growth, _, _, _, _, _, _, ghost, frame, _, frameGrowth, inv, _, output⟩ :=
    checker_infer_term_terms core call invariant valid root trivial scope value rfl
  obtain ⟨type, _, _, _, typing⟩ := output
  have source : InferD W frame .full (.mk id []) term type :=
    typing.here inv.current (frameGrowth.usable (checker_term_origin invariant term))
  exact ⟨world, growth, frame, type, frameGrowth.extends_.params.trans params,
    growth.toWorldExtends.derives closed source⟩

/-- The term-level checker's full inference and read-back retain the source-check template in their final world. This applies to supplied RHS checks and restored RHS checks under their declaration's root parameters. -/
theorem checker_infer_fullCheckTemplate {W names}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    {before after : check.Checker} {term result G Δ context parameters}
    (call : check.Checker.infer before term true = ok (.Ok result, after))
    (invariant : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (valid : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT (.mk id []))
    (scope : Needs.TermScoping W Δ term) (params : Δ.params = parameters) :
    ∃ W', TermsWorldExtends W W' before.en.t after.en.t before.en.env ∧
      FullCheckTemplate W' parameters term := by
  obtain ⟨world, growth, _, _, _, _, _, _, ghost, frame, _, frameGrowth, _, _, output⟩ :=
    checker_infer_spec core readback call invariant closed ambient valid telescope root trivial scope result rfl
  obtain ⟨type, _, typing, _, _⟩ := output
  exact ⟨world, growth, frame, type, frameGrowth.extends_.params.trans params, typing⟩

end Kernel.Proof.Inductive
