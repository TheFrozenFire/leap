import SessionTheory.Rows
import Metalean.Typing.InstLevel

/-!
# Field exchanges at a universe instance

A former row carries, for each of its constructors, the completed exchange between the written (public) field telescope of its decoration and the positional field telescope, stated at the block's own universe parameters (`Leap.SessionTheory.RowFieldExchange`). At any universe instance `ls` it gives the two well-formed contexts and the two typed renamings between them: the permutation's renaming from the positional telescope into the written one, and its inverse back. These are what a constructor head over the written fields needs (`ctorHeadSpec_wf_of_subst`).
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory

namespace Layered.Nbe

theorem substWFR_instLevel {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ ℓ' n m : Nat}
    {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
    (h : SubstWFR E K Γ₁ Γ₂ σ) (ls : Param ℓ → Level ℓ') :
    SubstWFR E K Γ₁{ls} Γ₂{ls} σ{ls} := by
  intro v
  have := (h v).instLevel ls
  simpa [Ctx.get_instL] using this

theorem ctx_castEnd_instL {ζ : Sigs} {ℓ₁ ℓ₂ a b c : Nat} (ls : Param ℓ₁ → Level ℓ₂) (h : b = c)
    (Δ : Ctx ζ ℓ₁ a b) : (Δ.castEnd h){ls} = (Δ{ls}).castEnd h := by
  subst h; rfl

section Exchange

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} {dec : IndBlockDecor E η}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

theorem posFields_instL {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    (posFields E η (.inl s) c){ls} = ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..)) := by
  unfold posFields
  rw [ctx_castEnd_instL, Env.allFieldTele_instL, Env.allFieldTele_inl]
  congr 2

theorem exchange_pub_wf (hex : RowFieldExchange E η dec (.inl s) c) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls} ++ (dec.srcFields (.inl s) c){ls}] ⊢ ok := by
  obtain ⟨hpub, -⟩ := hex
  have := CtxWFR.instLevel ls hpub
  simpa using this

theorem exchange_pos_wf (hex : RowFieldExchange E η dec (.inl s) c) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls} ++ ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))] ⊢ ok := by
  obtain ⟨-, hpos, -⟩ := hex
  have := CtxWFR.instLevel ls hpos
  rw [Ctx.instL_append] at this
  convert this using 3
  exact (posFields_instL ls).symm

/-- The permutation's renaming is a typed substitution from the canonical field telescope into the written one. -/
theorem exchange_toSubst (hex : RowFieldExchange E η dec (.inl s) c) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls} ++ (dec.srcFields (.inl s) c){ls}] ⊢ (dec.ctorPerm (.inl s) c).toSubst ⊣
      (E.get η).block.params{ls} ++ ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..)) := by
  obtain ⟨-, -, hsub, -⟩ := hex
  have := substWFR_instLevel hsub ls
  simp only [Ctx.instL_append] at this
  convert this using 2
  all_goals first
    | exact (posFields_instL ls).symm
    | (funext v
       by_cases hv : v.val < ι.nparams <;>
         simp [Perm.toSubst, Perm.toRen, hv, InstLevel.inst_apply, Expr.inst_var])

/-- The inverse renaming is a typed substitution from the written field telescope into the canonical one. -/
theorem exchange_invSubst (hex : RowFieldExchange E η dec (.inl s) c) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls} ++ ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))] ⊢ (dec.ctorPerm (.inl s) c).invSubst ⊣
      (E.get η).block.params{ls} ++ (dec.srcFields (.inl s) c){ls} := by
  obtain ⟨-, -, -, hsub, -⟩ := hex
  have := substWFR_instLevel hsub ls
  simp only [Ctx.instL_append] at this
  convert this using 2
  all_goals first
    | exact (posFields_instL ls).symm
    | (funext v
       by_cases hv : v.val < ι.nparams <;>
         simp [Perm.invSubst, Perm.invRen, hv, InstLevel.inst_apply, Expr.inst_var])

/-- A constructor head over the written fields of a former row's decoration is well-typed. -/
theorem ctorHeadSpec_wf_of_exchange (hE : EnvWF E) (hex : RowFieldExchange E η dec (.inl s) c) {ℓ : Nat}
    (ls : Fin ι.nlevels → Level ℓ) :
    let H := ctorHeadSpec E η s c ls (dec.ctorPerm (.inl s) c) (dec.srcFields (.inl s) c){ls}
    E[H.tele] ⊢ ok ∧ E[H.tele] ⊢ H.body : H.ret :=
  ctorHeadSpec_wf_of_subst hE (exchange_pub_wf hex ls) (exchange_toSubst hex ls)

end Exchange

end Layered.Nbe
