import Proof.Spec.BlockRecursorAssembly
import Proof.Inductive.InstalledBlockPackage

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction
open Model Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (InstalledNestedBlock Restoration Restores RestoresBinders RestoredRecursor)

universe v
variable {V : Type v} [SetTheory V]

namespace NestedPkg

/-- The expanded constructors and opened views belonging to one expanded member, in installer order. -/
def ctorsOf {W : Nbe.World} (b : InstalledNestedBlock W) (c : Nat) :
    List (Kernel.Proof.Inductive.Constructor × Kernel.Proof.Inductive.ConstructorView) :=
  if c < b.expanded.names.length then
    (b.expanded.constructors.zip b.generation.checked.views).filter
      (fun p => p.1.parent == b.expanded.names.getD c .anonymous)
  else []

end NestedPkg

/-- A reading of the generated expanded package, with field and positivity evidence on its expanded constructors. -/
structure BlockReadsExpandedNestedPackage {W : Nbe.World} (b : InstalledNestedBlock W)
    (values : Name → (Name → Nat) → Term) (image : Env) (r : BlockReading) : Prop where
  /-- The reading lists the original and auxiliary members in expanded mutual order. -/
  memberNames : r.names = b.expanded.names
  /-- The common parameter telescope has the generated package's length. -/
  paramCount : r.nP = b.generation.checked.params.length
  /-- The result sort is the sort checked on the expanded block. -/
  resultSort : r.resSort = b.generation.checked.result
  /-- Each member's constructor list is the expanded list with its declared field counts. -/
  constructors : ∀ c, r.ctors c = (NestedPkg.ctorsOf b c).map fun p => (p.1.signature, p.1.nfields)
  /-- The common parameter terms read the actual generated parameter locals. -/
  paramReadings : ∀ ψ, r.params ψ = readTele values image (place b.generation.checked.params 0) 0
    b.generation.checked.params ψ
  /-- Each expanded former's index terms read its checked opened telescope. -/
  indexReadings : ∀ c, c < b.expanded.names.length →
    ∃ (i : Kernel.Proof.Inductive.Former) (tail : ConLeche.Expr)
      (idx : List Kernel.Proof.Inductive.Local) (u : Level),
    b.expanded.formers[c]? = some i ∧
    Kernel.Proof.Inductive.Opens (Kernel.Proof.Inductive.Checking.interpretation b.phases.before b.expanded.universes)
      [] i.signature.type b.generation.checked.params tail ∧
    Kernel.Proof.Inductive.FullTelescope
      (Kernel.Proof.Inductive.Checking.interpretation b.phases.before b.expanded.universes)
      b.generation.checked.params tail idx (.sort u) ∧ idx.length = i.nindices ∧
    Kernel.Proof.Inductive.LevelEq u b.generation.checked.result ∧
    ∀ ψ, r.indices c ψ = readTele values image
      (place b.generation.checked.params 0 ++ place idx b.generation.checked.params.length)
      b.generation.checked.params.length idx ψ
  /-- The stored fields and result indices read the expanded constructor views. -/
  fieldReadings : ∀ c j ctor view, (NestedPkg.ctorsOf b c)[j]? = some (ctor, view) → ∀ ψ,
    r.fields c j ψ = readTele values image
      (place b.generation.checked.params 0 ++ place view.fields b.generation.checked.params.length)
      b.generation.checked.params.length view.fields ψ ∧
    r.results c j ψ = view.indices.map fun e => readAt values image
      (place b.generation.checked.params 0 ++ place view.fields b.generation.checked.params.length)
      (b.generation.checked.params.length + view.fields.length) e ψ
  /-- Expanded positivity derivations supply the hole fields at the expanded hole frame. -/
  holeReadings : ∀ c j ctor view, (NestedPkg.ctorsOf b c)[j]? = some (ctor, view) →
    ∃ kinds : List Bool, kinds.length = view.fields.length ∧ ∀ ψ,
    (r.holeFields c j ψ).length = view.fields.length ∧
    ∀ i field, view.fields[i]? = some field → ∃ term, (r.holeFields c j ψ)[i]? = some term ∧
      HoleRead (Kernel.Proof.Inductive.Checking.interpretation b.phases.withFormers b.expanded.universes)
        b.expanded.names b.expanded.indexCount b.expanded.levels
        (Kernel.Proof.Inductive.arguments b.generation.checked.params)
        (Kernel.Proof.Inductive.recursiveLocals (view.fields.take i) kinds) values image ψ
        (fun n => b.generation.checked.params.length + b.expanded.names.idxOf n)
        (place b.generation.checked.params 0 ++
          place view.fields (b.generation.checked.params.length + b.expanded.names.length))
        (b.generation.checked.params.length + b.expanded.names.length + i)
        (b.generation.checked.params ++ view.fields.take i) field.type (kinds.getD i false) term

/-- One existing container's mutual group embedded in the expanded block's auxiliary members. -/
structure AuxiliaryContainerInstance (d : BlockData V) (ψ : Name → Nat) (ρp : Nat → V) where
  /-- The existing container's recorded block datum. -/
  container : BlockData V
  /-- The valuation interpreting the existing container's declarations. -/
  values : Name → (Name → Nat) → V
  /-- **(MC with Q/history models)** The existing block laws, uniformly at all fitting parameter frames. -/
  model : BlockModelAtValuation values container.memberNames container
  /-- The universe instance of this occurrence of the existing container. -/
  levels : Name → Nat
  /-- The expanded position of each member of the container's mutual group. -/
  slot : Nat → Nat
  /-- Every container member occupies a position of the expanded tuple. -/
  slotBound : ∀ c, c < container.N → slot c < d.N
  /-- Distinct members of the container group occupy distinct positions. -/
  slotInjective : ∀ c c', c < container.N → c' < container.N → slot c = slot c' → c = c'
  /-- The container and expanded block use the same result universe, including zero. -/
  levelEq : container.w levels = d.w ψ
  /-- The container's parameter instance as the other expanded carriers vary. -/
  frame : (Nat → V) → Nat → V
  /-- Each variable parameter instance fits the existing container's parameter telescope. -/
  frameFits : ∀ X, InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X →
    Sat V (container.params levels).reverse (frame X)
  /-- The container instance's index sets agree with the corresponding expanded index sets. -/
  indexSets : ∀ X, InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X → ∀ c, c < container.N →
    container.idx levels (frame X) c = d.idx ψ ρp (slot c)
  /-- A container's parameter instance depends only on components outside its own mutual group. -/
  frameIndependent : ∀ X Y, InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X →
    InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) Y →
    (∀ c, c < d.N → (∀ m, m < container.N → c ≠ slot m) → X c = Y c) → frame X = frame Y
  /-- The expanded auxiliary operator is the existing container operator at its variable parameter instance. -/
  auxiliaryOperator : ∀ X, InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X → ∀ c, c < container.N →
    d.Φ ψ ρp X (slot c) = container.Φ levels (frame X) (fun m => X (slot m)) c

/-- **(MC with Q/history models)** The container operator is monotone between the relevant parameter instances. -/
def ContainerParameterMonotone {d : BlockData V} {ψ : Name → Nat} {ρp : Nat → V}
    (occurrence : AuxiliaryContainerInstance d ψ ρp) : Prop :=
  ∀ X Y, InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X →
    InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) Y → TupleLe d.N (d.idx ψ ρp) X Y →
    ∀ Z, InTupleSpace (occurrence.container.w occurrence.levels) occurrence.container.N
      (occurrence.container.idx occurrence.levels (occurrence.frame X)) Z →
    TupleLe occurrence.container.N (occurrence.container.idx occurrence.levels (occurrence.frame X))
      (occurrence.container.Φ occurrence.levels (occurrence.frame X) Z)
      (occurrence.container.Φ occurrence.levels (occurrence.frame Y) Z)

/-- The diagonal fixed-point lemma's statement: restriction of the expanded least tuple is the container's own least tuple at the diagonal parameter instance. -/
def AuxiliaryRealizationStatement {cval : Name → (Name → Nat) → V} {names : List Name}
    {d : BlockData V} (_model : BlockModelAtValuation cval names d) {ψ : Name → Nat} {ρp : Nat → V}
    (occurrence : AuxiliaryContainerInstance d ψ ρp) : Prop :=
  Sat V (d.params ψ).reverse ρp → ContainerParameterMonotone occurrence →
    let L := lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)
    ∀ c, c < occurrence.container.N →
      L (occurrence.slot c) = lfpTuple (occurrence.container.w occurrence.levels) occurrence.container.N
        (occurrence.container.idx occurrence.levels (occurrence.frame L))
        (occurrence.container.Φ occurrence.levels (occurrence.frame L)) c

/-- The existing container's parameter frame read from its nested application at the originals' restored leaves. -/
noncomputable def restoredContainerFrame (m : Restoration) (family : Kernel.Proof.Inductive.NestedFamily)
    (restored : Name → (Name → Nat) → Term) (image : Env) (ψ : Name → Nat) (ρp : Nat → V) : Nat → V :=
  consList (family.parameters.map fun p => interp V ρp
    (readAt restored image (place m.parameters 0) m.parameters.length p ψ))
    (shiftE m.parameters.length 0 ρp)

/-- An auxiliary's diagonal carrier is the existing container model at the nested parameters interpreted by the originals' restored leaves. -/
structure RestoredAuxiliaryModel {W : Nbe.World} (b : InstalledNestedBlock W) (r : BlockReading)
    (restored : Name → (Name → Nat) → Term) (image : Env)
    (family : Kernel.Proof.Inductive.NestedFamily) (ψ : Name → Nat) (ρp : Nat → V) where
  /-- The existing container declaration recorded by the expansion certificate. -/
  original : Kernel.Proof.Inductive.Former
  /-- This is the container named by the actual nested occurrence. -/
  originalFound : b.existing family.original = some original
  /-- The container's block model and its componentwise expanded-operator identification. -/
  occurrence : AuxiliaryContainerInstance (r.data (V := V)) ψ ρp
  /-- The member of the existing container's mutual group represented by this auxiliary. -/
  member : Nat
  /-- The represented member belongs to the existing mutual group. -/
  memberBound : member < occurrence.container.N
  /-- The represented existing member has the recorded container name. -/
  memberName : occurrence.container.memberName member = family.original
  /-- The embedded component has the recorded auxiliary name. -/
  auxiliaryName : r.names[occurrence.slot member]? = some family.auxiliary
  /-- The container model uses exactly the nested occurrence's universe instantiation. -/
  universeInstance : occurrence.levels = Level.substFn ψ original.signature.levelParams family.levels
  /-- Each recorded nested parameter has a successful reading at the global parameter locals. -/
  parametersReadable : ∀ p ∈ family.parameters, ∃ t,
    denote restored image ψ b.restoration.parameters.length
      (Kernel.Proof.Inductive.renameLocals (levelOf (place b.restoration.parameters 0)) p) = some t
  /-- At the expanded least tuple the variable instance equals the nested parameters read at the originals' leaves. -/
  parameterInstance : occurrence.frame
    (lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N ((r.data (V := V)).idx ψ ρp)
      ((r.data (V := V)).Φ ψ ρp)) = restoredContainerFrame b.restoration family restored image ψ ρp
  /-- The expanded auxiliary carrier equals the existing container's least tuple at that original-carrier instance. -/
  carrier :
    lfpTuple ((r.data (V := V)).w ψ) (r.data (V := V)).N ((r.data (V := V)).idx ψ ρp)
      ((r.data (V := V)).Φ ψ ρp) (occurrence.slot member) =
    lfpTuple (occurrence.container.w occurrence.levels) occurrence.container.N
      (occurrence.container.idx occurrence.levels (restoredContainerFrame b.restoration family restored image ψ ρp))
      (occurrence.container.Φ occurrence.levels (restoredContainerFrame b.restoration family restored image ψ ρp)) member

/-- Successful readings of two expressions have the same interpretation at a placed local context. -/
def RestorationDenotationAt (expanded restored : Name → (Name → Nat) → Term)
    (expandedEnv restoredEnv : Env) (pairs : List (Nat × Nat)) (depth : Nat)
    (ψ : Name → Nat) (ρ : Nat → V) (source target : ConLeche.Expr) : Prop :=
  ∃ a b, denote expanded expandedEnv ψ depth (Kernel.Proof.Inductive.renameLocals (levelOf pairs) source) = some a ∧
    denote restored restoredEnv ψ depth (Kernel.Proof.Inductive.renameLocals (levelOf pairs) target) = some b ∧
    WellDenoted V ρ a ∧ WellDenoted V ρ b ∧ interp V ρ a = interp V ρ b

/-- The restoration denotation lemma's statement on checked expressions and opened/reclosed parameter binders. -/
structure RestorationDenotationStatement (m : Restoration)
    (expanded restored : Name → (Name → Nat) → Term) (expandedEnv restoredEnv : Env)
    (contexts : List (Nat × Nat) → Nat → (Name → Nat) → (Nat → V) → ConLeche.Expr → Prop) : Prop where
  /-- Restoring a checked expression preserves successful denotation and its interpretation. -/
  expression : ∀ pairs depth ψ ρ source target, contexts pairs depth ψ ρ source →
    Restores m source target →
    RestorationDenotationAt (V := V) expanded restored expandedEnv restoredEnv pairs depth ψ ρ source target
  /-- Opening, restoring and reclosing the global parameter binders preserves their complete denotation. -/
  binders : ∀ ψ ρ source target, contexts [] 0 ψ ρ source → RestoresBinders m source target →
    RestorationDenotationAt (V := V) expanded restored expandedEnv restoredEnv [] 0 ψ ρ source target

/-- A declaration's actual signature reads as a well-denoted type containing its assigned leaf. -/
def NestedSignatureModel (values : Name → (Name → Nat) → Term) (image : Env) (signature : ConstantVal) : Prop :=
  ∀ (ψ : Name → Nat) (ρ : Nat → V), ∃ ty, denote values image ψ 0 signature.type = some ty ∧
    WellDenoted V ρ ty ∧ interp V ρ (values signature.name ψ) ∈ˢ interp V ρ ty

/-- Restored computation rules at the expanded block's fitting prefix and constructor fields. -/
def RestoredRuleIotaStatement {W : Nbe.World} (b : InstalledNestedBlock W) (r : BlockReading)
    (pre : (Name → Nat) → List Term) (values : Name → (Name → Nat) → Term) (image : Env) : Prop :=
  ∀ (generated restored : Kernel.Proof.Inductive.Recursor), (generated, restored) ∈ b.generated.zip b.restored →
    ∀ c, c < r.names.length → r.names[c]? = some generated.parent →
    ∀ j, j < (r.ctors c).length → ∀ (position : Nat) (oldRule newRule : Kernel.Proof.Inductive.Rule) (ctor : ConstantVal × Nat),
    generated.rules[position]? = some oldRule → restored.rules[position]? = some newRule →
    (r.ctors c)[j]? = some ctor → ctor.1.name = oldRule.ctor →
    ∀ (ψ : Name → Nat) (ρ : Nat → V), ∃ rhs,
    denote values image ψ 0 newRule.rhs = some rhs ∧
    ∀ xs fs : List V, SpineFit ρ (pre ψ) xs →
    SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
    (xs ++ (r.results c j ψ).map (interp V (consList fs (consList (xs.take r.nP) ρ))) ++
      [(r.data (V := V)).inj ψ c j fs]).foldl app (interp V ρ (values restored.signature.name ψ)) =
      (xs ++ fs).foldl app (interp V ρ rhs)

/-- The restored nested-block model, retaining its expanded least-fixed-point presentation and the actual restored signatures and rules. -/
structure RestoredNestedBlockModel {W : Nbe.World} (b : InstalledNestedBlock W) (r : BlockReading)
    (pre : (Name → Nat) → List Term) (expanded restored : Name → (Name → Nat) → Term)
    (expandedImage image : Env) : Prop where
  /-- The least-fixed-point data read the actual temporary expanded generation package. -/
  reading : BlockReadsExpandedNestedPackage b expanded expandedImage r
  /-- Expanded leaves are closed terms. -/
  expandedClosed : ∀ n ψ, Term.bvarsBelow 0 (expanded n ψ)
  /-- Restored leaves are closed terms. -/
  restoredClosed : ∀ n ψ, Term.bvarsBelow 0 (restored n ψ)
  /-- The expanded block satisfies the least-fixed-point laws at its assigned leaves. -/
  expandedModel : BlockModelAtValuation (fun n ψ => interp V (fun _ => pt) (expanded n ψ))
    b.expanded.names (r.data (V := V))
  /-- Every restored nested occurrence is realized by its existing container's fixed point, including Prop. -/
  auxiliaryCarriers : ∀ family ∈ b.restoration.families, ∀ ψ ρp,
    Sat V ((r.data (V := V)).params ψ).reverse ρp →
    Nonempty (RestoredAuxiliaryModel b r restored image family ψ ρp)
  /-- Each original type former retains its expanded leaf. -/
  formerValues : ∀ i ∈ b.source.formers, ∀ ψ ρ,
    interp V ρ (restored i.signature.name ψ) = interp V ρ (expanded i.signature.name ψ)
  /-- Each original constructor retains its expanded leaf. -/
  constructorValues : ∀ c ∈ b.source.constructors, ∀ ψ ρ,
    interp V ρ (restored c.signature.name ψ) = interp V ρ (expanded c.signature.name ψ)
  /-- Original constructor signatures have the same meaning as their expanded translations. -/
  constructorTypes : ∀ source translated, (source, translated) ∈ b.source.constructors.zip b.expansion.translated →
    ∀ ψ ρ, RestorationDenotationAt (V := V) expanded restored expandedImage image [] 0 ψ ρ
      translated.signature.type source.signature.type
  /-- Each restored recursor uses the corresponding expanded recursor leaf, including renamed auxiliaries. -/
  recursorValues : ∀ generated actual, (generated, actual) ∈ b.generated.zip b.restored → ∀ ψ ρ,
    interp V ρ (restored actual.signature.name ψ) = interp V ρ (expanded generated.signature.name ψ)
  /-- Restored recursor signatures have the same meaning as their generated signatures. -/
  recursorTypes : ∀ generated actual, (generated, actual) ∈ b.generated.zip b.restored → ∀ ψ ρ,
    RestorationDenotationAt (V := V) expanded restored expandedImage image [] 0 ψ ρ
      generated.signature.type actual.signature.type
  /-- Corresponding generated and restored rule bodies have the same meaning. -/
  ruleBodies : ∀ generated actual, (generated, actual) ∈ b.generated.zip b.restored →
    ∀ oldRule newRule, (oldRule, newRule) ∈ generated.rules.zip actual.rules → ∀ ψ ρ,
    RestorationDenotationAt (V := V) expanded restored expandedImage image [] 0 ψ ρ oldRule.rhs newRule.rhs
  /-- The original formers' restored signatures contain their assigned leaves. -/
  formersTyped : ∀ i ∈ b.source.formers, NestedSignatureModel (V := V) restored image i.signature
  /-- The original constructors' restored signatures contain their assigned leaves. -/
  constructorsTyped : ∀ c ∈ b.source.constructors, NestedSignatureModel (V := V) restored image c.signature
  /-- The actual restored recursor signatures contain their assigned leaves. -/
  recursorsTyped : ∀ recursor ∈ b.restored, NestedSignatureModel (V := V) restored image recursor.signature
  /-- The actual restored rule bodies compute at their expanded constructor presentations. -/
  iota : RestoredRuleIotaStatement (V := V) b r pre restored image

end Kernel.Proof.ModelConstruction
