import Proof.Nbe.CheckedDeclarations
import Proof.Inductive.RestoredTypeChecking

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Both kinds of restored checking evidence retain the actual full source inference at the declaration's root. -/
theorem CheckEvidence.fullCheckTemplate {W frame terms environment locals entry}
    (checked : CheckEvidence W frame (.mk id []) terms environment locals entry) :
    FullCheckTemplate W frame.params entry.2 := by
  rcases entry with ⟨kind, term⟩
  cases kind with
  | term =>
    obtain ⟨type, _, _, inference, _⟩ := checked
    exact ⟨frame, type, rfl, inference⟩
  | sort =>
    obtain ⟨type, _, _, inference, _⟩ := checked
    exact ⟨frame, type, rfl, inference⟩

/-- Restored-type validation retains full checks of the exact restored signature and RHSs. Their rule links are identities: this phase checks already installed restored generated bodies, without substituting different supplied RHSs. Independent generation/restoration certificates are still required before this checking phase starts. -/
theorem restored_types_recorded_templates {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (gate : Needs.NativeTermsFrame) (readback : Needs.Readback names)
    {before after declaration G Δ context}
    (accepted : inductive.restored_types before declaration = ok (.Ok (), after))
    (invariant : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (valid : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT (.mk id []))
    (scope : ∀ entry ∈ restoredTypeChecks declaration, Needs.TermScoping W Δ entry.2) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world frame _ _ _ => List.Forall (fun entry =>
        FullCheckTemplate world frame.params entry.2 ∧ RuleLink world frame entry.2 entry.2 0)
        (restoredTypeChecks declaration)) := by
  intro result positive
  obtain ⟨world, growth, environment, locals, nodes, levels, carry, wf, ghost, frame,
    hg, hf, inv, store, evidence⟩ :=
    restored_types_refines core gate readback accepted invariant closed ambient valid telescope root trivial scope result positive
  refine ⟨world, growth, environment, locals, nodes, levels, carry, wf, ghost, frame,
    hg, hf, inv, store, ?_⟩
  exact evidence.imp fun _ entry => ⟨entry.fullCheckTemplate, .same rfl⟩

end Kernel.Proof.Inductive
