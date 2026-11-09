import Proof.Inductive.DefinitionChecking
import Proof.Inductive.CheckSequence
import Proof.Inductive.StoredSyntax
import Proof.Nbe.ClosedDeclarations

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Full term and sort checks under the identity root give source certificates for their exact stored input, including its arena reading. -/
theorem CheckEvidence.checkedBody {W G Δ names engine parameters entry expression locals}
    (evidence : CheckEvidence W Δ (.mk id []) engine.t engine.env locals entry)
    (invariant : Inv W G Δ names engine)
    (reading : ExprReads engine.t engine.env noLocals entry.2 expression)
    (parametersEq : Δ.params = parameters) : Nonempty (CheckedBody W parameters entry.2) := by
  rcases entry with ⟨kind, input⟩
  cases kind with
  | term =>
    obtain ⟨type, _, _, typing, _, _⟩ := evidence
    exact ⟨checkedBody_of_inv invariant reading ⟨Δ, type, parametersEq, typing⟩⟩
  | sort =>
    obtain ⟨type, _, _, typing, _, _⟩ := evidence
    exact ⟨checkedBody_of_inv invariant reading ⟨Δ, type, parametersEq, typing⟩⟩

/-- A full signature check retains an exact constructor-type certificate with its closed checking world and reflexive source extension. -/
theorem CheckEvidence.checkedConstructorType {W G Δ names engine parameters entry expression locals}
    (evidence : CheckEvidence W Δ (.mk id []) engine.t engine.env locals entry)
    (invariant : Inv W G Δ names engine)
    (reading : ExprReads engine.t engine.env noLocals entry.2 expression)
    (parametersEq : Δ.params = parameters) : Nonempty (CheckedConstructorType W parameters entry.2) := by
  rcases entry with ⟨kind, input⟩
  cases kind with
  | term =>
    obtain ⟨type, _, _, typing, _, _⟩ := evidence
    exact ⟨checkedConstructorType_of_inv invariant reading ⟨Δ, type, parametersEq, typing⟩⟩
  | sort =>
    obtain ⟨type, _, _, typing, _, _⟩ := evidence
    exact ⟨checkedConstructorType_of_inv invariant reading ⟨Δ, type, parametersEq, typing⟩⟩

/-- A successful engine inference retains its exact input reading and full source check as a declaration certificate in the returned world. -/
theorem infer_term_checkedBody {W names}
    (core : Needs.EvaluatorCore W names)
    {before after : nbe.Engine} {term value G Δ locals parameters expression}
    (call : nbe.Engine.infer_term before true term = ok (.Ok value, after))
    (invariant : Inv W G Δ names before) (closed : W.Closed)
    (valid : Terms.TermsWF before.t before.env locals)
    (reading : ExprReads before.t before.env noLocals term expression)
    (root : EnvRep (Rd.ofEngine names before) nbe.ROOT (.mk id []))
    (scope : TermScoped W Δ.termLocals.length term)
    (params : Δ.params = parameters) :
    ∃ W', TermsWorldExtends W W' before.t after.t before.env ∧
      Nonempty (CheckedBody W' parameters term) := by
  obtain ⟨world, growth, environment, _, nodes, levels, _, _, ghost, frame, _, frameGrowth, inv, _, output⟩ :=
    checker_infer_term_terms core call invariant valid root trivial scope value rfl
  obtain ⟨type, _, _, _, typing⟩ := output
  have source : InferD W frame .full (.mk id []) term type :=
    typing.here inv.current (frameGrowth.usable (checker_term_origin invariant term))
  have storedGrowth : ReadingExtends before.t after.t before.env after.env := by
    refine ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, ?_⟩
    rw [environment]
    exact .refl _
  exact ⟨world, growth, ⟨checkedBody_of_inv inv (reading.mono storedGrowth)
    ⟨frame, type, frameGrowth.extends_.params.trans params,
      growth.toWorldExtends.derives closed source⟩⟩⟩

/-- An actual full inference of a definition value retains its exact checking source and current-world extension certificate. -/
theorem infer_term_checkedDefinitionValue {W names}
    (core : Needs.EvaluatorCore W names)
    {before after : nbe.Engine} {term value G Δ locals parameters expression}
    (call : nbe.Engine.infer_term before true term = ok (.Ok value, after))
    (invariant : Inv W G Δ names before) (closed : W.Closed)
    (valid : Terms.TermsWF before.t before.env locals)
    (reading : ExprReads before.t before.env noLocals term expression)
    (root : EnvRep (Rd.ofEngine names before) nbe.ROOT (.mk id []))
    (scope : TermScoped W Δ.termLocals.length term)
    (params : Δ.params = parameters) :
    ∃ W', TermsWorldExtends W W' before.t after.t before.env ∧
      Nonempty (CheckedDefinitionValue W' parameters term) := by
  obtain ⟨world, growth, environment, _, nodes, levels, _, _, ghost, frame, _, frameGrowth, inv, _, output⟩ :=
    checker_infer_term_terms core call invariant valid root trivial scope value rfl
  obtain ⟨type, _, _, _, typing⟩ := output
  have source : InferD W frame .full (.mk id []) term type :=
    typing.here inv.current (frameGrowth.usable (checker_term_origin invariant term))
  have storedGrowth : ReadingExtends before.t after.t before.env after.env := by
    refine ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, ?_⟩
    rw [environment]
    exact .refl _
  exact ⟨world, growth, ⟨checkedDefinitionValue_of_inv inv (reading.mono storedGrowth)
    ⟨frame, type, frameGrowth.extends_.params.trans params,
      growth.toWorldExtends.derives closed source⟩⟩⟩

/-- The actual checking sequence retains full source certificates for every declaration type or value checked, at the sequence's final world and formal universe parameters. -/
theorem CheckSequence.checkedBodies {names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (gate : Needs.NativeTermsFrame) (readback : Needs.Readback names)
    {before after entries} (checks : CheckSequence before entries after)
    {W G Δ context parameters}
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT (.mk id []))
    (params : Δ.params = parameters)
    (scope : ∀ entry ∈ entries, Needs.TermScoping W Δ entry.2)
    (readings : ∀ entry ∈ entries, ∃ expression,
      ExprReads before.en.t before.en.env noLocals entry.2 expression) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world _ _ _ _ => List.Forall
        (fun entry => Nonempty (CheckedBody world parameters entry.2)) entries) := by
  intro result positive
  obtain ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, invariant, store, evidence⟩ :=
    checks.refines core gate readback inv closed ambient hw telescope root trivial scope result positive
  have growth : ReadingExtends before.en.t after.en.t before.en.env after.en.env := by
    refine ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, ?_⟩
    rw [environment]
    exact .refl _
  refine ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, invariant, store, ?_⟩
  rw [List.forall_iff_forall_mem] at evidence ⊢
  intro entry member
  obtain ⟨expression, reading⟩ := readings entry member
  exact (evidence entry member).checkedBody invariant (reading.mono growth)
    (hf.extends_.params.trans params)

end Kernel.Proof.Inductive
