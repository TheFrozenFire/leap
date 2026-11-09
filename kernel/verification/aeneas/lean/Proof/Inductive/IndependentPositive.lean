import Proof.Inductive.InstalledBlockPackage

namespace Kernel.Proof.Inductive

open ConLeche (Expr Level Name)

/-- Whether an expression mentions the local `i`, outside local annotations. -/
def mentionsLocal (i : Nat) : Expr → Bool
  | .fvar j _ => i == j
  | .app a b | .lam a b | .forallE a b => mentionsLocal i a || mentionsLocal i b
  | .letE a v b => mentionsLocal i a || mentionsLocal i v || mentionsLocal i b
  | .proj _ _ a => mentionsLocal i a
  | _ => false

/-- An expression mentions none of the given locals. -/
def Avoids (avoid : List Nat) (e : Expr) : Prop := ∀ i ∈ avoid, mentionsLocal i e = false

/-- Strict positivity in which every reduced field type and Π domain mentions none of the locals `avoid`. The flag records whether the field is recursive: its reduced telescope ends in a block member. -/
inductive IndependentPositive (J : Checking) (names : List Name) (nindices : Name → Nat)
    (levels : List Level) (params : List Expr) (avoid : List Nat) : List Local → Expr → Bool → Prop
  | absent {Γ e w} : J.whnf Γ e w → occurs names w = false → Avoids avoid w →
      IndependentPositive J names nindices levels params avoid Γ e false
  | function {Γ e a b x recursive} : J.whnf Γ e (.forallE a b) → occurs names a = false →
      Avoids avoid a → x.type = a → x.id ∉ Γ.map Local.id →
      IndependentPositive J names nindices levels params avoid (Γ ++ [x]) (b.instantiate1 x.expr) recursive →
      IndependentPositive J names nindices levels params avoid Γ e recursive
  | family {Γ e w n is} : J.whnf Γ e w → FamilyApp names nindices levels params w n is → Avoids avoid w →
      IndependentPositive J names nindices levels params avoid Γ e true

/-- The locals of the fields classified recursive. -/
def recursiveLocals (fields : List Local) (kinds : List Bool) : List Nat :=
  (fields.zip kinds).filterMap fun (field, recursive) => if recursive then some field.id else none

/-- **(IND3) No field depends on an earlier recursive field**: every constructor field of a generation package's block is strictly positive with every reduced field type and Π domain mentioning no earlier recursive field. This is read off the kernel's check rejecting such a mention on the weak-head-reduced expression the positivity check reads. -/
def FieldsIndependentOfRecursive (b : GeneratedPackage) : Prop :=
  ∀ c view, (c, view) ∈ b.block.constructors.zip b.generation.checked.views →
    ∃ kinds : List Bool, kinds.length = view.fields.length ∧
      ∀ j field, view.fields[j]? = some field →
        IndependentPositive (Checking.interpretation b.phases.withFormers b.block.universes)
          b.block.names b.block.indexCount b.block.levels (arguments b.generation.checked.params)
          (recursiveLocals (view.fields.take j) kinds)
          (b.generation.checked.params ++ view.fields.take j) field.type (kinds.getD j false)


/-- A field type's Π telescope, exposed by weak-head reduction, ends in an application of the family member `n`. -/
inductive ReachesFamily (J : Checking) (names : List Name) (nindices : Name → Nat) (levels : List Level)
    (params : List Expr) : List Local → Expr → Name → Prop
  | function {Γ e a b x n} : J.whnf Γ e (.forallE a b) → x.type = a → x.id ∉ Γ.map Local.id →
      ReachesFamily J names nindices levels params (Γ ++ [x]) (b.instantiate1 x.expr) n →
      ReachesFamily J names nindices levels params Γ e n
  | family {Γ e w n is} : J.whnf Γ e w → FamilyApp names nindices levels params w n is →
      ReachesFamily J names nindices levels params Γ e n

/-- **(IND3) Classification agreement**: the recursor generation's field classification marks exactly the recursive fields of every independent positivity derivation of a constructor's fields, and a field classified as recursive reaches only its classification's target family. -/
def ClassificationAgreement (b : GeneratedPackage) : Prop :=
  ∀ (k : Nat) (ctor : Constructor) (view : ConstructorView) (m : Minor), b.block.constructors[k]? = some ctor →
    b.generation.checked.views[k]? = some view →
    b.generation.minors[k]? = some m → ∀ kinds : List Bool,
    (∀ (j : Nat) (field : Local), view.fields[j]? = some field →
      IndependentPositive (Checking.interpretation b.phases.withFormers b.block.universes)
        b.block.names b.block.indexCount b.block.levels (arguments b.generation.checked.params)
        (recursiveLocals (view.fields.take j) kinds)
        (b.generation.checked.params ++ view.fields.take j) field.type (kinds.getD j false)) →
    ∀ (j : Nat) (field : Local), view.fields[j]? = some field →
      (kinds.getD j false = true ↔ ∃ r, m.classification[j]? = some (some r)) ∧
      ∀ r n, m.classification[j]? = some (some r) →
        ReachesFamily (Checking.interpretation b.phases.withFormers b.block.universes)
          b.block.names b.block.indexCount b.block.levels (arguments b.generation.checked.params)
          (b.generation.checked.params ++ view.fields.take j) field.type n → n = r.target

end Kernel.Proof.Inductive
