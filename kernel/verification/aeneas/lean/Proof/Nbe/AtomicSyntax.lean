import Proof.Nbe.AtomicTyping
import Proof.Nbe.StoredSyntax
import Proof.Nbe.StructuralNames
import Proof.Nbe.ImportLevelPrimitiveBE

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- An expression read by an atomic source node. -/
def AtomicExpr : ConLeche.Expr → Prop
  | .bvar .. | .fvar .. | .sort .. | .const .. | .lit .. => True
  | _ => False

/-- Atomic expressions whose evaluated code does not retain the occurrence's syntax handle. -/
def ScalarExpr : ConLeche.Expr → Prop
  | .bvar .. | .fvar .. | .sort .. | .const .. | .lit (.natVal _) => True
  | _ => False

theorem ScalarExpr.atomic {expression} (scalar : ScalarExpr expression) : AtomicExpr expression := by
  cases expression <;> simp_all [ScalarExpr, AtomicExpr]

private theorem world_level_read {W names engine index level}
    (world : StructuralWorldMatches W names engine)
    (reading : LevelReads W.environment.name_keys W.terms.u.levels index level) :
    W.level index = some (fun assignment => level.eval assignment) := by
  apply world.level_of_read
  simpa only [world.nameKeys, world.storage, world.environment] using reading

private theorem world_levels_read {W names engine ids levels}
    (world : StructuralWorldMatches W names engine)
    (reading : List.Forall₂ (LevelReads W.environment.name_keys W.terms.u.levels) ids levels) :
    ids.mapM W.level = some (levels.map (fun level assignment => level.eval assignment)) := by
  induction reading with
  | nil => rfl
  | cons level _ ih => simp [List.mapM_cons, world_level_read world level, ih]

/-- The full string-literal check depends on its Unicode content, independently of the source handle carrying it. -/
theorem Derives.stringType_reindex {W frame grade source target string replacementString type}
    (stored : W.node source = some (.Str string))
    (replacement : W.node target = some (.Str replacementString))
    (content : string.deref = replacementString.deref)
    (checked : Derives W frame (.stringType grade (.str source) type)) :
    Derives W frame (.stringType grade (.str target) type) := by
  cases checked with
  | stringIO known named => exact .stringIO known named
  | stringFull known named node list ofList head applied typed comparison comparison' named' =>
    rw [stored] at node
    cases node
    rw [content] at list
    exact .stringFull known named replacement list ofList head applied typed comparison comparison' named'

/-- Two stored atomic occurrences with the same expression reading admit the same full inferred type in the same captured environment. -/
theorem InferD.atomic_reading {W frame G names engine assignment captured source target expression type}
    (invariant : Inv W G frame names engine) (nodes : W.SyntaxStored)
    (sourceRead : ExprReads W.terms W.environment assignment source expression)
    (targetRead : ExprReads W.terms W.environment assignment target expression)
    (atomic : AtomicExpr expression)
    (checked : InferD W frame .full captured source type) :
    InferD W frame .full captured target type := by
  dsimp only [World.SyntaxStored] at nodes
  generalize equality : expression = targetExpression at targetRead
  cases sourceRead <;> simp only [AtomicExpr] at atomic
  all_goals cases targetRead <;> try simp_all
  all_goals cases checked <;> try simp_all
  all_goals try first
    | exact .inferBound
        (by simpa only [nodes] using
          ‹(arenaData W.terms.scope.nodes)[target.val]? = some (.Bound _)›)
        (by assumption) (by assumption)
    | exact .inferFree
        (by simpa only [nodes] using
          ‹(arenaData W.terms.scope.nodes)[target.val]? = some (.Free _)›)
        (by assumption) (by assumption)
    | exact .inferNat
        (by simpa only [nodes] using
          ‹(arenaData W.terms.scope.nodes)[target.val]? = some (.Nat _)›)
        (by assumption) (by assumption)
  case sort.sort.inferSort =>
    rename_i sourceLevel sourceExpr targetLevel targetExpr actualLevel u sourceReading
      sourceNode targetReading targetNode sourceUniverse allows sourceId resultEquality
    have sourceValue := world_level_read invariant.world sourceReading
    have targetValue := world_level_read invariant.world targetReading
    rw [sourceValue] at sourceUniverse
    cases sourceUniverse
    exact .inferSort (by simpa only [nodes] using targetNode) targetValue
      (by intro _; exact allows) rfl
  case const.const.inferConst =>
    rename_i sourceNameId sourceArgsId sourceLeanName sourceLevels targetName targetArgs
      targetLeanName targetLevels actualName actualArgs actualLevels tag sourceNameRead
      sourceLevelsRead sourceNode targetNameRead targetLevelsRead targetNode sourceArgs sourceId head
    obtain ⟨image, installer⟩ := invariant.world.installer
    have sameName : actualName = targetName := installer.lookup.names _ _ _
      ⟨_, by simpa only [invariant.world.environment] using sourceNameRead, rfl⟩
      ⟨_, by simpa only [invariant.world.environment] using targetNameRead, equality.1⟩
    have sourceValues := world_levels_read invariant.world sourceLevelsRead
    have targetValues := world_levels_read invariant.world targetLevelsRead
    change W.args actualArgs = some _ at sourceValues
    change W.args targetArgs = some _ at targetValues
    rw [sourceValues] at sourceArgs
    cases sourceArgs
    cases sameName
    exact .inferConst (by simpa only [nodes] using targetNode) targetValues head
  case str.str.inferStr =>
    rename_i originalString targetString sourceString sourceNode targetNode sourceId stringTyped
    exact .inferStr (by simpa only [nodes] using targetNode)
      (stringTyped.stringType_reindex (by simpa only [nodes] using sourceNode)
        (by simpa only [nodes] using targetNode) equality)

/-- Equal scalar readings admit exactly the same evaluation result, independently of their source handles. -/
theorem EvalD.scalar_reading {W frame G names engine assignment captured source target expression value}
    (invariant : Inv W G frame names engine) (nodes : W.SyntaxStored)
    (sourceRead : ExprReads W.terms W.environment assignment source expression)
    (targetRead : ExprReads W.terms W.environment assignment target expression)
    (scalar : ScalarExpr expression)
    (evaluated : EvalD W frame captured source value) :
    EvalD W frame captured target value := by
  dsimp only [World.SyntaxStored] at nodes
  generalize equality : expression = targetExpression at targetRead
  cases sourceRead <;> simp only [ScalarExpr] at scalar
  all_goals cases targetRead <;> try simp_all
  all_goals cases evaluated <;> try simp_all
  all_goals try first
    | exact .bound
        (by simpa only [nodes] using
          ‹(arenaData W.terms.scope.nodes)[target.val]? = some (.Bound _)›)
        (by assumption)
    | exact .free
        (by simpa only [nodes] using
          ‹(arenaData W.terms.scope.nodes)[target.val]? = some (.Free _)›)
        (by assumption)
  case sort.sort.sort =>
    rename_i sourceLevel sourceExpr targetLevel targetExpr actualLevel u sourceReading
      sourceNode targetReading targetNode sourceUniverse sourceId resultEquality
    have sourceValue := world_level_read invariant.world sourceReading
    have targetValue := world_level_read invariant.world targetReading
    rw [sourceValue] at sourceUniverse
    cases sourceUniverse
    exact .sort (by simpa only [nodes] using targetNode) targetValue rfl
  case const.const.const =>
    rename_i sourceNameId sourceArgsId sourceLeanName sourceLevels targetName targetArgs
      targetLeanName targetLevels actualName actualArgs actualLevels tag sourceNameRead
      sourceLevelsRead sourceNode targetNameRead targetLevelsRead targetNode sourceArgs sourceId fits resultEquality
    obtain ⟨image, installer⟩ := invariant.world.installer
    have sameName : actualName = targetName := installer.lookup.names _ _ _
      ⟨_, by simpa only [invariant.world.environment] using sourceNameRead, rfl⟩
      ⟨_, by simpa only [invariant.world.environment] using targetNameRead, equality.1⟩
    have sourceValues := world_levels_read invariant.world sourceLevelsRead
    have targetValues := world_levels_read invariant.world targetLevelsRead
    change W.args actualArgs = some _ at sourceValues
    change W.args targetArgs = some _ at targetValues
    rw [sourceValues] at sourceArgs
    cases sourceArgs
    cases sameName
    exact .const (by simpa only [nodes] using targetNode) targetValues (by assumption) rfl
  case nat.nat.nat =>
    rename_i sourceBits sourceNat targetBits targetNat actualBits actualNat sourceNatRead
      sourceNode targetNatRead targetNode actualNatRead bitsEq
    have sameNat := NatReads.functional sourceNatRead actualNatRead
    rw [← sameNat]
    exact .nat (by simpa only [nodes] using targetNode) targetNatRead

end Kernel.Proof.Nbe
