import Layered.Check.RecursorRow
import Layered.Check.RecursorMinor

/-!
# Recursor Rows Read From the Recursor Declarations

`RecrRowBind` for a generated recursor row follows from the recursor declarations' certificates: the row's type
reads over the recursor's universe parameters as a type convertible to the public recursor head at the generic
levels (`recrRow_build`), and every level instance follows by instantiating the levels.

Coverage restrictions (checked by the audit alongside the constructor restrictions of `CtorsOrdMatch`):
- every family former's type is a literal Π chain over the parameters and indices;
- a recursive constructor field has an empty argument telescope (its type is a family applied to the parameters
  and indices): `Acc`-like and infinitary families such as `Nat → T` fields are not covered.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- The recursor's levels at its own universe parameters: the elimination level first unless the block eliminates
only into `Prop`. -/
def recLsGen {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} (dec : IndBlockDecor E η) {n : Nat}
    (hpsLen : n = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)) : Fin ι.nlevels → Level n := fun j =>
  if hop : dec.onlyProp then .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
  else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩

/-- The recursor's elimination level at its own universe parameters. -/
def recLGen {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} (dec : IndBlockDecor E η) {n : Nat}
    (hpsLen : n = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)) : Level n :=
  if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hpsLen; omega⟩

/-- **Every level instance of a recursor head.** A recursor head well formed at the recursor's own levels, whose type
is convertible to `ty₀`, is well formed at every level list and its type convertible to `ty₀` there. -/
theorem recr_allLevels {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} (s : ι.SortIdx)
    (dec : IndBlockDecor E η) {n : Nat} (hpsLen : n = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    {ty₀ : Expr ζ n 0}
    (hwf : E[(recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).tele] ⊢ ok ∧
      E[(recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).tele] ⊢
        (recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).body :
        (recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).ret)
    (hTE : E[.nil] ⊢ (recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).type ≡ ty₀ typ) :
    ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = n),
      let lsFun : Param n → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
      let lsI : Fin ι.nlevels → Level ℓ := fun j =>
        if hop : dec.onlyProp then ls[j.val]'(by have := j.isLt; simp [hop] at hpsLen; omega)
        else ls[j.val + 1]'(by have := j.isLt; simp [hop] at hpsLen; omega)
      let l : Level ℓ :=
        if hop : dec.onlyProp then .zero else ls[0]'(by simp [hop] at hpsLen; omega)
      let H := recrHeadSpecWithPerm E η s lsI l dec
      (E[H.tele] ⊢ ok) ∧ (E[H.tele] ⊢ H.body : H.ret) ∧ (E[.nil] ⊢ H.type ≡ ty₀{lsFun} typ) := by
  intro ℓ ls hlen lsFun lsI l H
  have key : H = (recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).instL lsFun := by
    rw [recrHeadSpecWithPerm_instL]
    change recrHeadSpecWithPerm E η s lsI l dec = _
    congr 1
    · funext j
      by_cases hop : dec.onlyProp <;> simp [lsI, recLsGen, hop, lsFun]
    · by_cases hop : dec.onlyProp <;> simp [l, recLGen, hop, lsFun]
  rw [key]
  refine ⟨CtxWF.instLevel lsFun hwf.1, Defeq.instLevel lsFun hwf.2, ?_⟩
  rw [HeadSpec.type_instL]
  exact TypeEqR.instLevel lsFun hTE

#print axioms recr_allLevels

end Layered.Check
