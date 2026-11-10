import Proof.Nbe.AtomicSubstitution

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- Removing one selected capture keeps the preceding captures, shifts the following captures down by one, and preserves universe substitution. -/
structure CaptureInsertion (value : CVal) (depth : Nat) (source target : CEnv) : Prop where
  levels : source.subst = target.subst
  before : ∀ index, index < depth → source.cell index = target.cell index
  selected : source.cell depth = some value
  after : ∀ index, depth ≤ index → source.cell (index + 1) = target.cell index

/-- Pushing the substituted value selects the innermost capture. -/
theorem CaptureInsertion.zero (captured : CEnv) (value : CVal) :
    CaptureInsertion value 0 (captured.push value) captured :=
  ⟨rfl, fun _ h => by omega, CEnv.cell_push_zero _ _, fun _ _ => CEnv.cell_push_succ _ _ _⟩

/-- Entering a let body pushes the same new value above the selected capture. -/
theorem CaptureInsertion.push {value depth source target}
    (insertion : CaptureInsertion value depth source target) (newValue : CVal) :
    CaptureInsertion value (depth + 1) (source.push newValue) (target.push newValue) := by
  refine ⟨insertion.levels, ?_, ?_, ?_⟩
  · intro index bound
    cases index with
    | zero => rfl
    | succ index => simpa only [CEnv.cell_push_succ] using insertion.before index (by omega)
  · simpa only [CEnv.cell_push_succ] using insertion.selected
  · intro index bound
    cases index with
    | zero => omega
    | succ index => simpa only [CEnv.cell_push_succ] using insertion.after index (by omega)

/-- Every unselected cell is retained at its index after removing the selected capture. -/
theorem CaptureInsertion.other {value depth source target}
    (insertion : CaptureInsertion value depth source target) (index : Nat)
    (different : index ≠ depth) :
    source.cell index = target.cell (if index > depth then index - 1 else index) := by
  by_cases above : index > depth
  · rw [ite_eq_left above]
    have previous := insertion.after (index - 1) (by omega)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ index)] using previous
  · rw [ite_eq_right above]
    exact insertion.before index (by omega)

/-- Evaluation of a stored bound variable supplies the selected source cell. -/
theorem EvalD.bound_cell {W frame captured term raw value}
    (node : W.node term = some (.Bound raw))
    (evaluated : EvalD W frame captured term value) : captured.cell raw.val = some value := by
  cases evaluated <;> simp_all

/-- Full inference of a stored bound variable supplies its captured value's exact full type. -/
theorem InferD.bound_type {W frame captured term raw type}
    (node : W.node term = some (.Bound raw))
    (checked : InferD W frame .full captured term type) :
    ∃ value, captured.cell raw.val = some value ∧ VTypeD W frame .full value type := by
  cases checked <;> simp_all

/-- A projection reading retains its raw name, field index and subject occurrence. -/
theorem _root_.Kernel.Proof.Spec.ExprReads.projection_node
    {W : World} {assignment term handle index expression}
    (nodes : W.SyntaxStored)
    (reading : ExprReads W.terms W.environment assignment term (.proj handle index expression)) :
    ∃ rawName rawIndex subject,
      W.node term = some (.Proj rawName rawIndex subject) ∧
      CNameReads W.environment rawName handle ∧ rawIndex.val = index ∧
      ExprReads W.terms W.environment assignment subject expression := by
  dsimp only [World.SyntaxStored] at nodes
  generalize equality : ConLeche.Expr.proj handle index expression = target at reading
  cases reading <;> simp_all [CNameReads]
  exact ⟨_, by assumption, rfl⟩

/-- Equal structural names occupy the same interned name slot in the evaluator world. -/
theorem StructuralWorldMatches.name_unique {W names engine left right handle}
    (world : StructuralWorldMatches W names engine)
    (leftRead : CNameReads W.environment left handle)
    (rightRead : CNameReads W.environment right handle) : left = right := by
  obtain ⟨image, installer⟩ := world.installer
  exact installer.lookup.names _ _ _
    (by simpa only [world.environment] using leftRead)
    (by simpa only [world.environment] using rightRead)

/-- Scalar evaluation commutes with replacing one capture by a scalar source expression at any let depth. -/
theorem EvalD.substitute_scalar
    {W G frame names engine assignment sourceEnv targetEnv depth body argument substituted
      bodyExpr argumentExpr value result}
    (invariant : Inv W G frame names engine) (nodes : W.SyntaxStored)
    (source : ExprReads W.terms W.environment assignment body bodyExpr)
    (argumentRead : ExprReads W.terms W.environment assignment argument argumentExpr)
    (target : ExprReads W.terms W.environment assignment substituted
      (bodyExpr.instantiate1 argumentExpr depth))
    (bodyScalar : ScalarExpr bodyExpr) (argumentScalar : ScalarExpr argumentExpr)
    (insertion : CaptureInsertion value depth sourceEnv targetEnv)
    (evaluatedArgument : EvalD W frame targetEnv argument value)
    (evaluated : EvalD W frame sourceEnv body result) :
    EvalD W frame targetEnv substituted result := by
  cases bodyExpr with
  | bvar index =>
    obtain ⟨raw, stored, rawIndex⟩ := source.bvar_node nodes
    have cell : sourceEnv.cell index = some result := by
      simpa only [rawIndex] using evaluated.bound_cell stored
    by_cases selected : index = depth
    · rw [selected] at cell
      have same := insertion.selected.symm.trans cell
      cases Option.some.inj same
      exact evaluatedArgument.scalar_reading invariant nodes argumentRead
        (by simpa [ConLeche.Expr.instantiate1, selected] using target) argumentScalar
    · have remaining : ExprReads W.terms W.environment assignment substituted
          (.bvar (if index > depth then index - 1 else index)) := by
        by_cases above : index > depth <;>
          simpa [ConLeche.Expr.instantiate1, selected, above] using target
      obtain ⟨targetRaw, targetStored, targetIndex⟩ := remaining.bvar_node nodes
      rw [insertion.other index selected] at cell
      exact .bound targetStored (by simpa only [targetIndex] using cell)
  | fvar | sort | const | lit =>
    have retained := evaluated.closed_argument (σ' := targetEnv) nodes source (by rfl) insertion.levels
    exact retained.scalar_reading invariant nodes source
      (by simpa only [ConLeche.Expr.instantiate1] using target) bodyScalar
  | app | lam | forallE | letE | proj => cases bodyScalar

/-- Scalar full inference commutes with replacing one capture by a scalar source expression at any let depth. -/
theorem InferD.substitute_scalar
    {W G frame names engine assignment sourceEnv targetEnv depth body argument substituted
      bodyExpr argumentExpr value type}
    (invariant : Inv W G frame names engine) (nodes : W.SyntaxStored)
    (source : ExprReads W.terms W.environment assignment body bodyExpr)
    (argumentRead : ExprReads W.terms W.environment assignment argument argumentExpr)
    (target : ExprReads W.terms W.environment assignment substituted
      (bodyExpr.instantiate1 argumentExpr depth))
    (bodyScalar : ScalarExpr bodyExpr) (argumentScalar : ScalarExpr argumentExpr)
    (insertion : CaptureInsertion value depth sourceEnv targetEnv)
    (evaluatedArgument : EvalD W frame targetEnv argument value)
    (checked : InferD W frame .full sourceEnv body type) :
    InferD W frame .full targetEnv substituted type := by
  cases bodyExpr with
  | bvar index =>
    obtain ⟨raw, stored, rawIndex⟩ := source.bvar_node nodes
    obtain ⟨captured, cell, typed⟩ := checked.bound_type stored
    rw [rawIndex] at cell
    by_cases selected : index = depth
    · rw [selected] at cell
      have same := insertion.selected.symm.trans cell
      cases Option.some.inj same
      obtain ⟨node, argumentStored, atomic⟩ := argumentRead.atomic_node nodes argumentScalar.atomic
      have checkedArgument := evaluatedArgument.atomic_infer_of_value_type argumentStored atomic typed
      exact checkedArgument.atomic_reading invariant nodes argumentRead
        (by simpa [ConLeche.Expr.instantiate1, selected] using target) argumentScalar.atomic
    · have remaining : ExprReads W.terms W.environment assignment substituted
          (.bvar (if index > depth then index - 1 else index)) := by
        by_cases above : index > depth <;>
          simpa [ConLeche.Expr.instantiate1, selected, above] using target
      obtain ⟨targetRaw, targetStored, targetIndex⟩ := remaining.bvar_node nodes
      rw [insertion.other index selected] at cell
      exact .inferBound targetStored (by simpa only [targetIndex] using cell) typed
  | fvar | sort | const | lit =>
    have retained := checked.closed_argument (σ' := targetEnv) invariant nodes source (by rfl) insertion.levels
    exact retained.atomic_reading invariant nodes source
      (by simpa only [ConLeche.Expr.instantiate1] using target) bodyScalar.atomic
  | app | lam | forallE | letE | proj => cases bodyScalar

end Kernel.Proof.Nbe
