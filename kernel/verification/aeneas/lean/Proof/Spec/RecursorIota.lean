import Proof.Spec.BlockPackageModel
import ConLeche.Semantics.Tower.BlockRecTower

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.SetTheory.Tower

universe v

/-- A recursive field of a constructor: its position, its target member, and its hole field's argument domains and index readings, the positive shape `Π args. hole_target indices`. -/
structure RecursiveField where
  pos : Nat
  target : Nat
  args : List Term
  indices : List Term

/-- A recursive field's hole field: the Π over its argument domains of its target's hole, below the arguments and the earlier fields, applied to its indices. -/
def RecursiveField.holeField (k : Nat) (rf : RecursiveField) : Term :=
  mkPisAV rf.args (Term.mkAppN (.bvar (rf.args.length + rf.pos + (k - 1 - rf.target))) rf.indices)

/-- `rfs` are a constructor's recursive fields, in field order: exactly the fields whose hole field has the positive hole shape. -/
def BlockReading.RecursiveFieldsOf (r : BlockReading) (ψ : Name → Nat) (c j : Nat)
    (rfs : List RecursiveField) : Prop :=
  rfs.Pairwise (fun a b => a.pos < b.pos) ∧
  ∀ rf, rf ∈ rfs ↔ rf.target < r.names.length ∧
    (r.holeFields c j ψ)[rf.pos]? = some (rf.holeField r.names.length)

variable {V : Type v} [SetTheory V]

/-- The value of a recursive field's induction hypothesis: the λ-tower over its argument domains of its target recursor applied to the prefix `xs`, the field's indices and the field applied to the arguments. The argument domains read below the constructor's earlier fields at the hole frame of the carrier; they mention no hole. -/
noncomputable def BlockReading.ihValue (r : BlockReading) (ψ : Name → Nat) (ρ : Nat → V)
    (recLeaf : Nat → (Name → Nat) → Term) (xs fs : List V) (rf : RecursiveField) : V :=
  lamTowerA (consList (fs.take rf.pos) ((r.data (V := V)).toLfp.frame ψ (consList (xs.take r.nP) ρ)
      ((r.data (V := V)).toLfp.carrier ψ (consList (xs.take r.nP) ρ)))) [] rf.args
    fun args σ => (xs ++ rf.indices.map (interp V σ) ++ [args.foldl SetTheory.app (fs.getD rf.pos pt)]).foldl
      SetTheory.app (interp V ρ (recLeaf rf.target ψ))

/-- **(MCR) The recursor ι law**, the form MCB's `RecFires` step consumes. `pre ψ` is the recursors' shared prefix telescope (parameters, motives, minors) read from the generated package, and `minor c j` is the position among the minors of member `c`'s constructor `j`. At every prefix fitting `pre` and fields fitting the constructor's stored fields at its parameters, member `c`'s recursor leaf applied to the prefix, the constructor's result indices and its injection is the constructor's minor applied to the fields and the induction hypotheses' values. -/
def BlockReading.RecursorIota (r : BlockReading) (pre : (Name → Nat) → List Term) (minor : Nat → Nat → Nat)
    (recLeaf : Nat → (Name → Nat) → Term) : Prop :=
  ∀ (ψ : Name → Nat) (ρ : Nat → V) c, c < r.names.length → ∀ j, j < (r.ctors c).length →
    ∀ rfs, r.RecursiveFieldsOf ψ c j rfs → ∀ xs fs : List V, SpineFit ρ (pre ψ) xs →
    SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs →
    (xs ++ (r.results c j ψ).map (interp V (consList fs (consList (xs.take r.nP) ρ))) ++
        [(r.data (V := V)).inj ψ c j fs]).foldl SetTheory.app (interp V ρ (recLeaf c ψ))
      = (fs ++ rfs.map (r.ihValue ψ ρ recLeaf xs fs)).foldl SetTheory.app
          (xs.getD (r.nP + r.names.length + minor c j) pt)

end Kernel.Proof.ModelConstruction
