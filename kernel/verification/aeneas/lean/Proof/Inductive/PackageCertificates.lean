import Proof.Inductive.CheckingEvidence
import Proof.Inductive.Readings
import Proof.Inductive.StoredSyntax

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- A source reading with no explicit local syntax is independent of its ambient assignment. -/
theorem _root_.Kernel.Proof.Spec.ExprReads.noLocals_of_hasFvar {terms environment assignment handle expression}
    (reading : ExprReads terms environment assignment handle expression) (closed : expression.hasFvar = false) :
    ExprReads terms environment noLocals handle expression := by
  induction reading <;> simp_all [ConLeche.Expr.hasFvar]
  all_goals first
    | exact .bound (by assumption)
    | exact .sort (by assumption) (by assumption)
    | exact .const (by assumption) (by assumption) (by assumption)
    | exact .app (by assumption) (by assumption) (by assumption)
    | exact .lam (by assumption) (by assumption) (by assumption)
    | exact .pi (by assumption) (by assumption) (by assumption)
    | exact .letE (by assumption) (by assumption) (by assumption) (by assumption)
    | exact .proj (by assumption) (by assumption) (by assumption)
    | exact .nat (by assumption) (by assumption)
    | exact .str (by assumption)

/-- A full mathematical phase check certifies any stored occurrence of the same local-free expression, retaining its actual checking world and formal universe parameters. -/
theorem Checking.codeDerived_checkedBody {target environment parameters handle expression type}
    (reading : ExprReads target.terms target.environment noLocals handle expression)
    (checked : (Checking.codeDerived environment parameters).hasType [] true expression type) :
    Nonempty (CheckedBody target parameters handle) := by
  obtain ⟨_, _, realization, input, inferred, normal, sourceRead, checked, _, _⟩ := checked
  have closed := Terms.ExprReads.noLocals_hasFvar reading
  have sourceRead := sourceRead.noLocals_of_hasFvar closed
  have stored : ExprReads realization.world.terms realization.world.environment noLocals input expression := by
    simpa only [← realization.worldMatches.storage, ← realization.worldMatches.environment, realization.environment_eq] using sourceRead
  refine ⟨⟨realization.world, ⟨environment.name_keys, realization.engine, realization.worldMatches⟩,
    realization.syntaxStored, parameters, input, ?_, realization.frame, inferred, realization.params, ?_⟩⟩
  · refine ⟨rfl, expression, reading, ?_, .inl rfl⟩
    rw [ConLeche.Expr.instantiateLevelParams_self]
    exact .of_reads stored
  · simpa only [↓reduceIte] using checked

/-- Local renaming in the phase interpretation fixes a closed declaration body, so its full source check yields the same declaration certificate. -/
theorem Checking.interpretation_checkedBody {target environment parameters handle expression type}
    (reading : ExprReads target.terms target.environment noLocals handle expression)
    (checked : (Checking.interpretation environment parameters).hasType [] true expression type) :
    Nonempty (CheckedBody target parameters handle) := by
  obtain ⟨rename, checked⟩ := checked
  have closed := Terms.ExprReads.noLocals_hasFvar reading
  simp only [List.map_nil, rename_closed rename expression closed] at checked
  exact Checking.codeDerived_checkedBody reading checked

/-- Every generated recursor uses the generation package's elimination-universe scope. -/
theorem GeneratedBlock.universe_parameters {before withFormers withConstructors withRecursors block names recursors}
    (generated : GeneratedBlock before withFormers withConstructors withRecursors block names recursors) :
    ∀ recursor ∈ recursors, recursor.signature.levelParams = generated.universes := by
  intro recursor member
  rw [generated.declarations] at member
  obtain ⟨pair, _, rfl⟩ := List.mem_map.mp member
  rfl

/-- The generated package's actual recursor type checks give source certificates for its exact stored declaration types. This bridge does not use computation-rule validation to justify generated right-hand sides. -/
theorem GeneratedBlock.recursor_type_certificate {target environment parameters before withFormers withConstructors block names recursors raw recursor}
    (generated : GeneratedBlock before withFormers withConstructors
      (Checking.interpretation environment parameters) block names recursors)
    (scope : parameters = generated.universes)
    (member : recursor ∈ recursors)
    (reading : ConstantValReads target.terms target.environment raw recursor.signature) :
    Nonempty (CheckedBody target recursor.signature.levelParams raw.ty) := by
  obtain ⟨level, checked⟩ := generated.declarationTypesChecked recursor member
  have parametersEq := (generated.universe_parameters recursor member).trans scope.symm
  rw [parametersEq]
  exact Checking.interpretation_checkedBody reading.type checked

end Kernel.Proof.Inductive
