import Proof.Inductive.DeclarationInitialization
import Proof.Nbe.Cache

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- A world's native-operation map with one specified handle. Syntax, installed
bindings, known names and all storage are retained. -/
def worldWithNatOpAt (world : World) (handle : U32) (operation : Option nbe.NatOp) : World :=
  {world with natOp := fun current => if current = handle then operation else world.natOp current}

/-- Matching imposes no native-operation reading at an unoccupied name handle. -/
theorem structural_worldWithNatOpAt {world names engine handle operation}
    (matching : StructuralWorldMatches world names engine)
    (unoccupied : (arenaData engine.env.names)[handle.val]? = none) :
    StructuralWorldMatches (worldWithNatOpAt world handle operation) names engine := by
  refine ⟨matching.nameKeys, matching.terms, matching.levels, matching.decls, matching.installer,
    matching.known, ?_, matching.authorized, matching.levelsComplete, matching.natConstructors,
    matching.storage, matching.environment, matching.constructorFields,
    matching.declarationUniverses.congr rfl rfl rfl⟩
  intro current text stored
  have distinct : current ≠ handle := by
    rintro rfl
    rw [unoccupied] at stored
    cases stored
  simpa only [worldWithNatOpAt, if_neg distinct] using matching.natOp current text stored

/-- At an empty installed environment, the unconstrained operation at an
unoccupied handle remains compatible with full world matching and with the
same actual checker creation. -/
theorem source_created_with_unoccupied_natOp
    {terms environment store params checker world names handle operation}
    (sourceCreated : check.Checker.new terms environment store params = ok checker)
    (empty : env.Environment.new = ok environment)
    (matching : WorldMatches world names checker.en)
    (unoccupied : (arenaData environment.names)[handle.val]? = none) :
    WorldMatches (worldWithNatOpAt world handle operation) names checker.en := by
  have environmentEq := (checker_new_shape sourceCreated).2.1
  exact worldMatches_environment_new (environmentEq.symm ▸ empty)
    (structural_worldWithNatOpAt matching.toStructuralWorldMatches
      (by simpa only [environmentEq] using unoccupied)) matching.syntaxStored

/-- The global operation-map equality in `WorldExtends` cannot be obtained
from source creation and matching when a previously unoccupied name is
allocated. All source syntax, declaration-input storage and checker execution
are retained; the obstructing value lies outside the source name arena. -/
theorem source_creation_does_not_fix_future_natOp
    {terms environment store params checker source sourceNames target targetNames engine text} {handle : U32}
    (sourceCreated : check.Checker.new terms environment store params = ok checker)
    (empty : env.Environment.new = ok environment)
    (initialMatching : WorldMatches source sourceNames checker.en)
    (finalMatching : StructuralWorldMatches target targetNames engine)
    (unoccupied : (arenaData environment.names)[handle.val]? = none)
    (allocated : (arenaData engine.env.names)[handle.val]? = some text) :
    ∃ source', WorldMatches source' sourceNames checker.en ∧
      source'.node = source.node ∧ source'.level = source.level ∧ source'.decl = source.decl ∧
      source'.known = source.known ∧ source'.terms = source.terms ∧
      source'.environment = source.environment ∧
      ∀ final finalNames, StructuralWorldMatches final finalNames engine → ¬ WorldExtends source' final := by
  let operation : Option nbe.NatOp := if (target.natOp handle).isSome then none else some .Add
  have incompatible : target.natOp handle ≠ operation := by
    dsimp only [operation]
    cases target.natOp handle <;> simp
  refine ⟨worldWithNatOpAt source handle operation,
    source_created_with_unoccupied_natOp sourceCreated empty initialMatching unoccupied,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro final finalNames matching extension
  have same := Result.ok_injective
    ((matching.natOp handle text allocated).symm.trans (finalMatching.natOp handle text allocated))
  have fixed := congrFun extension.natOp handle
  simp only [worldWithNatOpAt, if_pos rfl] at fixed
  exact incompatible (same.symm.trans fixed)

end Kernel.Proof.Inductive
