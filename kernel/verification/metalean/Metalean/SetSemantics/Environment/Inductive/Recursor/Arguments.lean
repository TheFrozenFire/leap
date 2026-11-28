/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Realization
public import Metalean.SetSemantics.Soundness.Core
public import Metalean.Syntax.Inductive.LargeElimination
public import Metalean.Syntax.Inductive.Recursor.Substitution

@[expose] public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig}
  {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0} {s : ι.SortIdx}

structure RecSlots (ι : IndSig) (s : ι.SortIdx) : Type (u + 1) where
  params : Slots.{u} ι.nparams
  motives : ι.SortIdx → ZFSet.{u}
  cases : (t : ι.SortIdx) → Slots.{u} (ι.allNctors t)
  indices : Slots.{u} (ι.allNindices s)
  major : ZFSet.{u}

namespace RecSlots

variable (γ : RecSlots.{u} ι s)

def prefixValues : Slots ι.casesEnd :=
  Fin.append
    (Fin.append
      (Fin.append
        (Fin.append γ.params (fun t => γ.motives (.inl t)))
        (fun a => γ.motives (.inr a)))
      (fun tag => let ⟨s₁, c⟩ := Fin.decodeSigma ι.nctors tag; γ.cases (.inl s₁) c))
    (fun tag => let ⟨a, c⟩ := Fin.decodeSigma ι.auxNctors tag; γ.cases (.inr a) c)

def valuation : Slots (ι.recrEnd s) :=
  Fin.snoc (Fin.append γ.prefixValues γ.indices) γ.major

instance : CoeFun (RecSlots.{u} ι s)
    (fun _ => Fin (ι.recrEnd s) → ZFSet.{u}) :=
  ⟨valuation⟩

theorem denote_recrSubst {ℓ n : Nat}
    (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat) (γ : Slots n)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n)
    (is : Fin (ι.allNindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
    (ε[ν; γ]⟦Inductive.recrSubst ps ms mins is maj ·⟧) =
      (mk (ε[ν; γ]⟦ps ·⟧) (ε[ν; γ]⟦ms ·⟧) (ε[ν; γ]⟦mins · ·⟧)
        (ε[ν; γ]⟦is ·⟧) ε[ν; γ]⟦maj⟧).valuation := by
  change Expr.denote ε ν γ ∘ Inductive.recrSubst _ _ _ _ _ = _
  rw [Inductive.recrSubst, Fin.comp_snoc]
  simp [Function.comp_def, Fin.append_comp, valuation, prefixValues]

end RecSlots

theorem SemDefeq.recr
    {l : Level 0}
    {tele : SemTele.{u} 0 (ι.recrEnd s)}
    {leaf : RecSlots.{u} ι s → ZFSet.{u}}
    (hrealizes : Realizes ε ![] ⊤ (E.allRecrTele η s ls l) tele)
    (hleaf : ∀ γ : RecSlots ι s, Reachable ⊤ tele γ.valuation →
      leaf γ ∈ ε[γ]⟦ι.recrBody s⟧)
    (hatom : ∀ vps vms vmins vis vmaj,
      ε (.recr η s ls l vps vms vmins vis vmaj) = leaf (RecSlots.mk vps vms vmins vis vmaj))
    {n : Nat} {γ : Slots n}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ 0 n}
    {ms₁ ms₂ : ι.SortIdx → Expr ζ 0 n}
    {mins₁ mins₂ : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ 0 n}
    {is₁ is₂ : Fin (ι.allNindices s) → Expr ζ 0 n}
    {maj₁ maj₂ : Expr ζ 0 n} :
    (∀ p, ε[γ] ⊨ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ t, ε[γ] ⊨ ms₁ t ≡ ms₂ t : E.allMotiveType η ls ps₁ l t) →
    (∀ t c, ε[γ] ⊨ mins₁ t c ≡ mins₂ t c : E.allCaseFnType η ls ps₁ ms₁ t c) →
    (∀ i, ε[γ] ⊨ is₁ i ≡ is₂ i : E.allIndexType η ls s ps₁ is₁ i) →
    ε[γ] ⊨ maj₁ ≡ maj₂ : (E.get η).block.sortType η s ls ps₁ is₁ →
    ε[γ] ⊨ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ :
      Inductive.motiveResult (ms₁ s) is₁ maj₁ := by
  intro hps hms hmins his hmaj
  have hreachable := SemDefeq.reachable hrealizes
    (E.forall_recrSubst (motive := fun _ e₁ e₂ t => ε[γ] ⊨ e₁ ≡ e₂ : t)
      hps hms hmins his hmaj)
  have hbody := Expr.denote_subst (ε := ε) (ν := ![]) γ
    (Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁) (ι.recrBody s)
  rw [IndSig.recrBody_subst] at hbody
  refine ⟨?_, ?_⟩
  · simp only [Expr.denote]
    rw [funext fun p => (hps p).eq, funext fun t => (hms t).eq,
      funext₂ fun t c => (hmins t c).eq,
      funext fun i => (his i).eq, hmaj.eq]
  · rw [hbody]
    change ε (.recr η s ls l _ _ _ _ _) ∈ _
    rw [hatom]
    rw [RecSlots.denote_recrSubst] at hreachable ⊢
    exact hleaf _ hreachable

end Metalean
