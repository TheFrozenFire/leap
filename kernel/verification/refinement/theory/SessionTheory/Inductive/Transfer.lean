module

public import SessionTheory.Inductive.SlotCtx

@[expose] public section

/-!
# Back from the Slot Reading

The reading of an expression behind the slot context of a list of roles, mapped back into the extension
and with every slot variable replaced by its role's head term (`backSubst`), is the expression with every
node at the new head unfolded to its head term (`bridge`), provided every role occurring in it is listed.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value Leap.EndStatement

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}

noncomputable local instance : DecidableEq (Slot ι ℓ) := Classical.decEq _

theorem recrSubst_pointwise {ζ ζ' : Sigs} {ℓ' n n' : Nat} {s : ι.SortIdx}
    (F : Expr ζ ℓ n → Expr ζ' ℓ' n') (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n) (is : Fin (ι.allNindices s) → Expr ζ ℓ n)
    (maj : Expr ζ ℓ n) (v : Fin (ι.recrEnd s)) :
    F (Inductive.recrSubst ps ms mins is maj v) =
      Inductive.recrSubst (fun p => F (ps p)) (fun t => F (ms t)) (fun t c => F (mins t c)) (fun i => F (is i))
        (F maj) v := by
  obtain ⟨b, rfl⟩ := IndSig.RecrBinder.resolve_surjective v
  cases b with
  | param p => rw [Inductive.recrSubst_param, Inductive.recrSubst_param]
  | motive t => rw [Inductive.recrSubst_motive, Inductive.recrSubst_motive]
  | case t c => rw [Inductive.recrSubst_case, Inductive.recrSubst_case]
  | index i => rw [Inductive.recrSubst_index, Inductive.recrSubst_index]
  | major => rw [Inductive.recrSubst_major, Inductive.recrSubst_major]

/-- Each slot variable of the listed roles to its role's head term; the remaining variables to themselves. -/
noncomputable def backSubst (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (L : List (Slot ι ℓ)) (n : Nat) :
    Subst (ζ₀.snoc (.inductive ι)) ℓ (L.length + n) n := fun v =>
  if h : v.val < L.length then (slotSpec E₀ I L[v.val]).term.wkClosed
  else .var ⟨v.val - L.length, by omega⟩

theorem backSubst_lift (L : List (Slot ι ℓ)) (n : Nat) :
    (backSubst E₀ I L n).lift = backSubst E₀ I L (n + 1) := by
  funext v
  refine Fin.lastCases ?_ (fun w => ?_) v
  · simp only [Subst.lift, backSubst, Fin.val_last, show ¬ L.length + n < L.length by omega, dite_false]
    simp [Fin.last]
  · simp only [Subst.lift_castSucc, backSubst, Fin.val_castSucc]
    by_cases h : w.val < L.length
    · simp [h, Expr.wkClosed]
    · simp only [h, dite_false]
      simp [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
      omega

theorem backSubst_slotAt (L : List (Slot ι ℓ)) {x : Slot ι ℓ} (hx : x ∈ L) (n : Nat) :
    (((slotAt L L.length x).map (Sigs.Prefix.step (sig := .inductive ι) .refl)).wkN n).subst
        (backSubst E₀ I L n) = (slotSpec E₀ I x).term.wkClosed := by
  have hlt := List.idxOf_lt_length_of_mem hx
  simp only [slotAt, hlt, dite_true]
  simp [backSubst, hlt, List.getElem_idxOf hlt]

/-- The reading of an expression whose roles are listed, mapped back and with the slot variables replaced by
their head terms, unfolds every node at the new head to its head term. -/
theorem bridge (L : List (Slot ι ℓ)) {n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n} (he : e.SlotsIn (· ∈ L)) :
    ((slotInterp Level.param (slotAt L L.length) e).map (Sigs.Prefix.step (sig := .inductive ι) .refl)).subst
      (backSubst E₀ I L n) = unslot E₀ I e := by
  induction e with
  | var v =>
    simp [slotInterp, backSubst, unslot]
  | sort u => simp [slotInterp, unslot, Level.inst_id]
  | const η us =>
    cases η with
    | there η => simp [slotInterp, unslot, Head.map, fun_instL_param]
  | ind η s us ps is ihps ihis =>
    cases η with
    | here =>
      simp only [slotInterp, unslot, fun_instL_param, Expr.map_apps, Expr.subst_apps, Expr.map_wkN]
      rw [show ((slotAt L L.length (.fam s us)).map (Sigs.Prefix.step (sig := .inductive ι) .refl)).wkN _ =
        ((slotAt L L.length (.fam s us)).map (Sigs.Prefix.step (sig := .inductive ι) .refl)).wkN _ from rfl,
        backSubst_slotAt L he.1]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i
      · simp [ihps p (he.2.1 p)]
      · simp [ihis j (he.2.2 j)]
    | there η =>
      simp [slotInterp, unslot, Head.map, fun_instL_param, ihps _ (he.1 _), ihis _ (he.2 _)]
  | ctor η s c us ps fds recFds ihps ihf ihr =>
    cases η with
    | here =>
      simp only [slotInterp, unslot, fun_instL_param, Expr.map_apps, Expr.subst_apps, Expr.map_wkN]
      rw [backSubst_slotAt L he.1]
      congr 1
      funext i
      refine Fin.addCases (fun p => ?_) (fun j => ?_) i
      · simp [ihps p (he.2.1 p)]
      · refine Fin.addCases (fun f => ?_) (fun r => ?_) j
        · simp [ihf f (he.2.2.1 f)]
        · simp [ihr r (he.2.2.2 r)]
    | there η =>
      simp [slotInterp, unslot, Head.map, fun_instL_param, ihps _ (he.1 _), ihf _ (he.2.1 _), ihr _ (he.2.2 _)]
  | recr η s us l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    cases η with
    | here =>
      simp only [slotInterp, unslot, fun_instL_param, Level.inst_id, Expr.map_apps, Expr.subst_apps, Expr.map_wkN]
      rw [backSubst_slotAt L he.1]
      congr 1
      funext v
      rw [recrSubst_pointwise (fun e => (e.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).subst
        (backSubst E₀ I L _))]
      simp only [ihps _ (he.2.1 _), ihms _ (he.2.2.1 _), ihmins _ _ (he.2.2.2.1 _ _), ihis _ (he.2.2.2.2.1 _),
        ihmaj he.2.2.2.2.2]
    | there η =>
      simp [slotInterp, unslot, Head.map, fun_instL_param, Level.inst_id, ihps _ (he.1 _), ihms _ (he.2.1 _),
        ihmins _ _ (he.2.2.1 _ _), ihis _ (he.2.2.2.1 _), ihmaj he.2.2.2.2]
  | quot η l α r ihα ihr =>
    cases η with
    | there η => simp [slotInterp, unslot, Head.map, Level.inst_id, ihα he.1, ihr he.2]
  | quotMk η l α r a ihα ihr iha =>
    cases η with
    | there η => simp [slotInterp, unslot, Head.map, Level.inst_id, ihα he.1, ihr he.2.1, iha he.2.2]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha =>
    cases η with
    | there η =>
      simp [slotInterp, unslot, Head.map, Level.inst_id, ihα he.1, ihr he.2.1, ihβ he.2.2.1, ihf he.2.2.2.1,
        ihh he.2.2.2.2.1, iha he.2.2.2.2.2]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    cases η with
    | there η =>
      simp [slotInterp, unslot, Head.map, Level.inst_id, ihα he.1, ihr he.2.1, ihβ he.2.2.1, ihf he.2.2.2.1,
        iha he.2.2.2.2]
  | app f a ihf iha => simp [slotInterp, unslot, ihf he.1, iha he.2]
  | lam t b iht ihb => simp [slotInterp, unslot, iht he.1, ← ihb he.2, backSubst_lift]
  | forallE t b iht ihb => simp [slotInterp, unslot, iht he.1, ← ihb he.2, backSubst_lift]
  | letE t v b iht ihv ihb =>
    simp [slotInterp, unslot, iht he.1, ihv he.2.1, ← ihb he.2.2, backSubst_lift]

end Leap.SessionTheory
