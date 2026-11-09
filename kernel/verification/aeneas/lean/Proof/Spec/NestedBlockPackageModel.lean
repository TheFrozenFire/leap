import Proof.Spec.NestedBlockFixedPoint
import Proof.Spec.NestedRestorationDenotation
import Proof.Spec.BlockRecursorPackage

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Model Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (InstalledNestedBlock Restoration Restores RestoresBinders FieldsIndependentOfRecursive)

universe v
variable {V : Type v} [SetTheory V]

/-- The actual expanded nested generation has the common package reading and positivity certificates. -/
theorem expandedNestedReading {W : Nbe.World} (b : InstalledNestedBlock W)
    {values : Name → (Name → Nat) → Term} {image : Env}
    (closed : ∀ n ψ, Term.Closed (values n ψ))
    (independent : FieldsIndependentOfRecursive b.package)
    (readable : PhaseSyntaxReads image (Pkg.withFormers b.package))
    (indexSort : Nat → (Name → Nat) → Nat) :
    ∃ r : BlockReading, r.indexSort = indexSort ∧ BlockReadsPackage b.package values image r ∧
      r.Shape ∧ r.PositiveShape :=
  exists_blockReading b.package closed independent readable indexSort

private theorem forall2_partner {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (paired : List.Forall₂ R xs ys) {x : α} (member : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction paired with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, List.mem_cons_self .., head⟩
    · obtain ⟨y, ym, relation⟩ := ih member
      exact ⟨y, List.mem_cons_of_mem _ ym, relation⟩

/-- Every recorded nested family identifies the existing original former specialized by its auxiliary. -/
theorem nestedAuxiliaryOriginal {W : Nbe.World} (b : InstalledNestedBlock W)
    {family : Kernel.Proof.Inductive.NestedFamily} (member : family ∈ b.restoration.families) :
    ∃ original auxiliary, b.existing family.original = some original ∧
      auxiliary ∈ b.expansion.formers ∧
      Kernel.Proof.Inductive.AuxiliaryFormer b.restoration.parameters family original auxiliary := by
  obtain ⟨auxiliary, am, original, found, specialized, _⟩ :=
    forall2_partner b.expansion.auxiliaryFormers member
  exact ⟨original, auxiliary, found, am, specialized⟩

/-- The restored auxiliary model's carrier and constructor equations follow from its package reading and container occurrence. -/
def RestoredAuxiliaryModel.of_container {W : Nbe.World} {b : InstalledNestedBlock W} {r : BlockReading}
    {restored : Name → (Name → Nat) → Term} {image : Env}
    {family : Kernel.Proof.Inductive.NestedFamily} {ψ : Name → Nat} {ρp : Nat → V}
    {cval : Name → (Name → Nat) → V}
    (expandedModel : BlockModelAtValuation cval r.names (r.data (V := V)))
    (parametersFit : Sat V ((r.data (V := V)).params ψ).reverse ρp)
    (original : Kernel.Proof.Inductive.Former) (originalFound : b.existing family.original = some original)
    (occurrence : AuxiliaryContainerInstance (r.data (V := V)) ψ ρp)
    (containerReading : BlockReading) (containerData : occurrence.container = containerReading.data (V := V))
    (member : Nat) (memberBound : member < occurrence.container.N)
    (memberName : occurrence.container.memberName member = family.original)
    (auxiliaryName : r.names[occurrence.slot member]? = some family.auxiliary)
    (universeInstance : occurrence.levels = Level.substFn ψ original.signature.levelParams family.levels)
    (parametersReadable : ∀ p ∈ family.parameters, ∃ t,
      denote restored image ψ b.restoration.parameters.length
        (Kernel.Proof.Inductive.renameLocals (levelOf (place b.restoration.parameters 0)) p) = some t)
    (existingConstructorValues : ∀ (j : Nat) (ctor : ConstantVal × Nat), (occurrence.container.ctorsM member)[j]? = some ctor →
      interp V (shiftE b.restoration.parameters.length 0 ρp) (restored ctor.1.name occurrence.levels) =
        occurrence.values ctor.1.name occurrence.levels)
    (parameterInstance : occurrence.frame
      (lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N ((r.data (V := V)).idx ψ ρp)
        ((r.data (V := V)).Φ ψ ρp)) = restoredContainerFrame b.restoration family restored image ψ ρp) :
    RestoredAuxiliaryModel b r restored image family ψ ρp where
  original := original
  originalFound := originalFound
  occurrence := occurrence
  member := member
  memberBound := memberBound
  memberName := memberName
  auxiliaryName := auxiliaryName
  universeInstance := universeInstance
  parametersReadable := parametersReadable
  parameterInstance := parameterInstance
  carrier := by
    have realization := occurrence.diagonal expandedModel parametersFit member memberBound
    rwa [parameterInstance] at realization
  constructorIdentification := by
    intro j ctor found fs hp hf
    rw [existingConstructorValues j ctor found]
    exact occurrence.constructorIdentification_of_reading containerReading containerData memberBound found hp hf

/-- A phase-checked expression at the empty telescope has no free local leaves. -/
theorem checkedExpression_closed {environment : env.Environment} {parameters : List Name}
    {check : Bool} {expression type : Expr}
    (checked : (Kernel.Proof.Inductive.Checking.interpretation environment parameters).hasType
      [] check expression type) : expression.hasFvar = false := by
  obtain ⟨rename, supported, _⟩ := checked
  have support : Kernel.Proof.Inductive.LocalSupport [] expression :=
    localSupport_of_rename rename.injective (by simpa only [List.map_nil] using supported)
  have closes : ∀ e : Expr, Kernel.Proof.Inductive.LocalSupport [] e → e.hasFvar = false := by
    intro e
    induction e <;> simp_all [Kernel.Proof.Inductive.LocalSupport, Expr.hasFvar]
  exact closes expression support

/-- The actual restored-declaration checks close every actual restored rule body. -/
theorem restoredNestedRuleClosed {W : Nbe.World} (b : InstalledNestedBlock W)
    {actual : Kernel.Proof.Inductive.Recursor} (member : actual ∈ b.restored)
    {rule : Kernel.Proof.Inductive.Rule} (ruleMember : rule ∈ actual.rules) : rule.rhs.hasFvar = false := by
  obtain ⟨type, checked⟩ := (b.restoredDeclarationChecks actual member).2 rule ruleMember
  exact checkedExpression_closed checked

/-- The generated computation rules, expressed using their actual closed RHS readings at the expanded block. -/
def GeneratedRuleIotaStatement {W : Nbe.World} (b : InstalledNestedBlock W) (r : BlockReading)
    (pre : (Name → Nat) → List Term) (values : Name → (Name → Nat) → Term) (image : Env) : Prop :=
  ∀ generated ∈ b.generated, ∀ c, c < r.names.length → r.names[c]? = some generated.parent →
    ∀ j, j < (r.ctors c).length → ∀ (position : Nat) (rule : Kernel.Proof.Inductive.Rule) (ctor : ConstantVal × Nat),
    generated.rules[position]? = some rule → (r.ctors c)[j]? = some ctor → ctor.1.name = rule.ctor →
    ∀ (ψ : Name → Nat) (ρ : Nat → V), ∃ rhs,
    denote values image ψ 0 rule.rhs = some rhs ∧
    ∀ xs fs : List V, SpineFit ρ (pre ψ) xs →
    SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
    (xs ++ (r.results c j ψ).map (interp V (consList fs (consList (xs.take r.nP) ρ))) ++
      [(r.data (V := V)).inj ψ c j fs]).foldl app (interp V ρ (values generated.signature.name ψ)) =
      (xs ++ fs).foldl app (interp V ρ rhs)

/-- The actual restored rules inherit the expanded computation law from restoration denotation and recursor-leaf identification. -/
theorem restoredRuleIota_of_restoration {W : Nbe.World} {b : InstalledNestedBlock W} {r : BlockReading}
    {pre : (Name → Nat) → List Term} {expanded restored : Name → (Name → Nat) → Term}
    {expandedImage image : Env}
    (generatedIota : GeneratedRuleIotaStatement (V := V) b r pre expanded expandedImage)
    (generatedClosed : ∀ generated ∈ b.generated, ∀ rule ∈ generated.rules, rule.rhs.hasFvar = false)
    (recursorValues : ∀ generated actual, (generated, actual) ∈ b.generated.zip b.restored → ∀ ψ ρ,
      interp V ρ (restored actual.signature.name ψ) = interp V ρ (expanded generated.signature.name ψ))
    (ruleBodies : ∀ generated actual, (generated, actual) ∈ b.generated.zip b.restored →
      ∀ oldRule newRule, (oldRule, newRule) ∈ generated.rules.zip actual.rules → ∀ ψ ρ,
      RestorationDenotationAt (V := V) expanded restored expandedImage image [] 0 ψ ρ oldRule.rhs newRule.rhs) :
    RestoredRuleIotaStatement (V := V) b r pre restored image := by
  intro generated actual paired c hc parent j hj position oldRule newRule ctor oldFound newFound ctorFound ctorName ψ ρ
  obtain ⟨rhs, rhsRead, computation⟩ := generatedIota generated (List.of_mem_zip paired).1
    c hc parent j hj position oldRule ctor oldFound ctorFound ctorName ψ ρ
  have rulesPaired : (oldRule, newRule) ∈ generated.rules.zip actual.rules :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨oldFound, newFound⟩)
  obtain ⟨old, new, oldRead, newRead, _, _, same⟩ := ruleBodies generated actual paired oldRule newRule rulesPaired ψ ρ
  rw [Kernel.Proof.Inductive.rename_closed _ _
    (generatedClosed generated (List.of_mem_zip paired).1 oldRule (List.mem_of_getElem? oldFound))] at oldRead
  rw [Kernel.Proof.Inductive.rename_closed _ _
    (restoredNestedRuleClosed b (List.of_mem_zip paired).2 (List.mem_of_getElem? newFound))] at newRead
  have equal : old = rhs := Option.some.inj (oldRead.symm.trans rhsRead)
  subst old
  refine ⟨new, newRead, fun xs fs hxs hfs => ?_⟩
  rw [recursorValues generated actual paired ψ ρ, ← same]
  exact computation xs fs hxs hfs

end Kernel.Proof.ModelConstruction
