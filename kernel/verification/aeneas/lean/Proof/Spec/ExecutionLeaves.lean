import Proof.Spec.ExecutionSupport

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {R : Reading V} {allowed : Name → Prop}

/-- A stored local's value code carries exactly the support of its type and
optional defining term. -/
theorem Supported.local_code {entry : LocalCode} {index : Nat}
    (support : Supported R allowed (.local entry)) :
    Supported R allowed (.value (entry.code index)) := by
  apply supported_value
  intro child member
  simp only [LocalCode.code, subjectChildren, List.map_nil, List.mem_singleton] at member
  subst child
  apply supported_head
  intro child member
  exact support.child member

/-- Every local read from a supported frame has a supported value code. -/
theorem Supported.frame_local {Δ : Ctx} {index : Nat} {entry : LocalCode}
    (support : Supported R allowed (.frame Δ)) (found : Δ.locals index = some entry) :
    Supported R allowed (.value (entry.code index)) :=
  Supported.local_code fun n use => support n (.local found use)

/-- An expression's constant head is supported at its actual structural name. -/
theorem supported_constant_head {W : World} (matching : ReadingMatches W R)
    {e handle us E} (node : W.node e = some (.Const handle us))
    (reading : Spec.ExprReads R.t R.env R.locals e E)
    (sourceSupport : Supported R allowed (.term e)) :
    Supported R allowed (.name handle) := by
  rw [matching.nodes] at node
  cases reading with
  | const indexed named levels =>
    cases node.symm.trans indexed
    intro n use
    cases use with
    | «name» other =>
      have canonical : Spec.CNameReads R.env handle _ := ⟨_, named, rfl⟩
      cases other.functional canonical
      exact sourceSupport _ (.term (.const indexed named levels) .const)
    | child member _ => cases member
  | _ => simp_all

/-- A natural-literal leaf retains the entire recursive expansion support. -/
theorem supported_nat_result {W : World} (matching : ReadingMatches W R)
    {e bytes k E} (node : W.node e = some (.Nat bytes))
    (literal : Spec.NatReads (alloc.sync.Arc.deref bytes) k)
    (reading : Spec.ExprReads R.t R.env R.locals e E)
    (sourceSupport : Supported R allowed (.term e)) :
    Supported R allowed (.value (.nat k)) := by
  rw [matching.nodes] at node
  cases reading with
  | nat indexed read =>
    cases node.symm.trans indexed
    cases literal.functional read
    apply supported_value
    intro child member
    simp only [subjectChildren, List.mem_singleton] at member
    subst child
    intro n use
    cases use with
    | expr occurrence => exact sourceSupport n (.term (.nat indexed read) occurrence)
    | child member _ => cases member
  | _ => simp_all

/-- Leaf evaluation can be scoped without recursive hypotheses. Literal
support includes expansion, and local support includes stored local types. -/
theorem scoped_eval_leaf {W : World} (matching : ReadingMatches W R)
    {Δ σ e value E} (derivation : EvalD W Δ σ e value)
    (leaf : ∃ node, W.node e = some node ∧ match node with
      | .Bound _ | .Free _ | .Sort _ | .Const .. | .Nat _ | .Str _ => True
      | _ => False)
    (reading : Spec.ExprReads R.t R.env R.locals e E)
    (frame : Supported R allowed (.frame Δ))
    (capture : Supported R allowed (.capture σ))
    (sourceSupport : Supported R allowed (.term e)) :
    ScopedDerives W R allowed Δ (.eval σ e value) := by
  obtain ⟨node, indexed, isLeaf⟩ := leaf
  cases derivation with
  | bound found cell =>
    exact .bound found cell frame
      (supported_eval capture sourceSupport (Supported.capture_iff.mp capture _ _ cell))
  | free found entry =>
    exact .free found entry frame
      (supported_eval capture sourceSupport (frame.frame_local entry))
  | sort found level equal =>
    subst value
    apply ScopedDerives.sort found level rfl frame
    apply supported_eval capture sourceSupport
    apply supported_value
    intro child member
    cases member
  | const found args fits equal =>
    subst value
    apply ScopedDerives.const found args fits rfl frame
    apply supported_eval capture sourceSupport
    apply supported_value
    intro child member
    simp only [subjectChildren, List.map_nil, List.mem_singleton] at member
    subst child
    apply supported_head
    intro child member
    simp only [subjectChildren, List.mem_singleton] at member
    subst child
    exact supported_constant_head matching found reading sourceSupport
  | nat found literal =>
    exact .nat found literal frame
      (supported_eval capture sourceSupport (supported_nat_result matching found literal reading sourceSupport))
  | str found =>
    apply ScopedDerives.str found frame
    apply supported_eval capture sourceSupport
    apply supported_value
    intro child member
    simp only [subjectChildren, List.mem_singleton] at member
    subst child
    exact sourceSupport
  | lam found _ | pi found _ | app found _ _ _ | letE found _ _ | proj found _ _ =>
    cases indexed.symm.trans found
    exact isLeaf.elim

/-- Successful leaf evaluation preserves the original evaluator post and
adds dependency-scoped replay at each supported frame. Both conclusions use
the evaluator's single output ghost. -/
theorem eval_leaf_execution_support {W names f G Δ self env σ e out E}
    (semantics : EvalSemantics W names f) (matching : ReadingMatches W R)
    (invariant : Inv W G Δ names self)
    (source : EnvRep (Rd.ofEngine names self) env σ)
    (below : σ.Below Δ.depth) (usable : G.UsableEnv Δ env)
    (termScope : TermScoped W Δ.termLocals.length e)
    (reading : Spec.ExprReads R.t R.env R.locals e E)
    (capture : Supported R allowed (.capture σ))
    (sourceSupport : Supported R allowed (.term e))
    (leaf : ∃ node, W.node e = some node ∧ match node with
      | .Bound _ | .Free _ | .Sort _ | .Const .. | .Nat _ | .Str _ => True
      | _ => False)
    (call : f self env e = ok out) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e)
        (fun frame value => EvalD W frame σ e value ∧
          (Supported R allowed (.frame frame) →
            ScopedDerives W R allowed frame (.eval σ e value))) Δ' G') := by
  obtain ⟨G', Δ', ghosts, frames, valid, growth, post⟩ :=
    semantics self env e out call G Δ σ invariant source below usable termScope
  refine ⟨G', Δ', ghosts, frames, valid, growth, fun handle success => ?_⟩
  obtain ⟨value, represented, bounded, origin, replay⟩ := post handle success
  refine ⟨value, represented, bounded, origin, ?_⟩
  intro frame current active parameters scope
  have evaluated := replay frame current active parameters scope
  exact ⟨evaluated, fun supported => scoped_eval_leaf matching evaluated
    leaf reading supported capture sourceSupport⟩

end Kernel.Proof.ModelConstruction
