import Layered.Check.SuppliedRows
import Layered.Check.RowClausesMapHead
import Layered.Check.NameScoping

/-!
# Dropping Names from a Binding Table

`verify_recs` removes the generated recursors the stream leaves out. The logical block still has them,
but the physical correspondence no longer resolves them: the binding table forgets their names, and the
fixed spellings that name them lose their support. Readings that never mention a dropped name, and
literal expansions whose support spellings are kept, read the same under the smaller table.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Metalean Metalean.Checker.Value

namespace Layered.Check

open Classical in
/-- The binding table `B` with the names `D` unresolved and the spellings `S` unsupported. -/
noncomputable def _root_.Leap.EndStatement.BindingTable.drop {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (D : U32 → Prop) (S : Lean.Name → Prop) : BindingTable E pre :=
  { B with
    resolve := fun n => if D n then none else B.resolve n
    support := fun sp => if S sp then none else B.support sp }

/-- The spellings literal expansions read their support from. -/
def litSpellings : List Lean.Name :=
  [`Nat.zero, `Nat.succ, `List.nil, `Char, `List.cons, `Char.ofNat, `String.ofList]

section
variable {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
  {D : U32 → Prop} {S : Lean.Name → Prop}

theorem drop_resolve {n : U32} (h : ¬ D n) : (B.drop D S).resolve n = B.resolve n := by
  simp [BindingTable.drop, h]

theorem litC_drop {ℓ : Nat} {k : Lean.Name} {us : List (Level ℓ)} (h : ¬ S k) :
    litC E (B.drop D S) k us = litC E B k us := by
  simp [litC, BindingTable.drop, h]
  rfl

theorem litN_drop (hS : ∀ sp ∈ litSpellings, ¬ S sp) {ℓ : Nat} :
    ∀ k, litN E (B.drop D S) (ℓ := ℓ) k = litN E B k
  | 0 => by simp only [litN]; exact litC_drop (hS _ (by simp [litSpellings]))
  | k + 1 => by
    simp only [litN]
    rw [litC_drop (hS _ (by simp [litSpellings])), litN_drop hS k]

theorem litL_drop (hS : ∀ sp ∈ litSpellings, ¬ S sp) {ℓ : Nat} :
    ∀ cs, litL E (B.drop D S) (ℓ := ℓ) cs = litL E B cs
  | [] => by
    simp only [litL]
    rw [litC_drop (hS _ (by simp [litSpellings])), litC_drop (hS _ (by simp [litSpellings]))]
  | c :: cs => by
    simp only [litL]
    rw [litC_drop (hS _ (by simp [litSpellings])), litC_drop (hS _ (by simp [litSpellings])),
      litC_drop (hS _ (by simp [litSpellings])), litN_drop hS, litL_drop hS cs]

theorem litS_drop (hS : ∀ sp ∈ litSpellings, ¬ S sp) {ℓ : Nat} (text : String) :
    litS E (B.drop D S) (ℓ := ℓ) text = litS E B text := by
  simp only [litS]
  rw [litC_drop (hS _ (by simp [litSpellings])), litL_drop hS]

theorem denoteCoord_drop {ℓ : Nat} (rc : RoleCoord (ζ := ζ)) (ls : List (Level ℓ)) :
    denoteCoord E (B.drop D S) rc ls = denoteCoord E B rc ls := rfl

end

/-- A reading whose raw term names no dropped constant reads the same under the smaller table. -/
theorem exprDenotes_drop {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {D : U32 → Prop} {S : Lean.Name → Prop} (hS : ∀ sp ∈ litSpellings, ¬ S sp)
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : LocalTele ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {e' : Expr ζ ps.length n}
    (hd : ExprDenotes E K B nodes levels ps hnd Ξ φ e e') :
    ∀ raw, RawTermDenotes nodes e raw → (∀ c, ConstIn c raw → ¬ D c) →
      ExprDenotes E K (B.drop D S) nodes levels ps hnd Ξ φ e e' := by
  induction hd with
  | bound hlt hc => exact fun _ _ _ => .bound hlt hc
  | free hc hφ => exact fun _ _ _ => .free hc hφ
  | sort hc hu => exact fun _ _ _ => .sort hc hu
  | const hc hres hco hls hdt =>
    intro raw hr hav
    have hraw := raw_inv hc hr
    simp only [RawOfNode] at hraw
    subst hraw
    exact .const hc (by rw [drop_resolve (hav _ rfl)]; exact hres) hco hls hdt
  | app hc _ _ ihf iha =>
    intro raw hr hav
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr
    exact .app hc (ihf rf hf fun c h => hav c (.inl h)) (iha ra ha fun c h => hav c (.inr h))
  | lam hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .lam hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | pi hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .pi hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | letE hc _ _ _ iht ihv ihb =>
    intro raw hr hav
    obtain ⟨rt, rv, rb, rfl, ht, hv, hb⟩ := raw_inv hc hr
    exact .letE hc (iht rt ht fun c h => hav c (.inl h)) (ihv rv hv fun c h => hav c (.inr (.inl h)))
      (ihb rb hb fun c h => hav c (.inr (.inr h)))
  | natLit hc hlit => exact fun _ _ _ => .natLit hc (by rw [litN_drop hS]; exact hlit)
  | strLit hc hlit => exact fun _ _ _ => .strLit hc (by rw [litS_drop hS]; exact hlit)
  | proj hc hres hco hdec huniq hlt hfi _ hty hK hgp ihs =>
    intro raw hr hav
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact .proj hc (by rw [drop_resolve (hav _ (.inl rfl))]; exact hres) hco hdec huniq hlt hfi
      (ihs rs hs fun c h => hav c (.inr h)) hty hK hgp



/-- `ExprProjTeleOK` of a term naming no dropped constant holds under the smaller table. -/
theorem exprProjTeleOK_drop {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {D : U32 → Prop} {S : Lean.Name → Prop}
    {nodes : Nat → Option expr_ast.Node} {ℓ n : Nat} {e : U32} {e' : Expr ζ ℓ n}
    (hpt : ExprProjTeleOK E B nodes e e') :
    ∀ raw, RawTermDenotes nodes e raw → (∀ c, ConstIn c raw → ¬ D c) →
      ExprProjTeleOK E (B.drop D S) nodes e e' := by
  induction hpt with
  | bound hc => exact fun _ _ _ => .bound hc
  | free hc => exact fun _ _ _ => .free hc
  | sort hc => exact fun _ _ _ => .sort hc
  | const hc => exact fun _ _ _ => .const hc
  | natLit hc => exact fun _ _ _ => .natLit hc
  | strLit hc => exact fun _ _ _ => .strLit hc
  | app hc _ _ ihf iha =>
    intro raw hr hav
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr
    exact .app hc (ihf rf hf fun c h => hav c (.inl h)) (iha ra ha fun c h => hav c (.inr h))
  | lam hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .lam hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | pi hc _ _ iht ihb =>
    intro raw hr hav
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    exact .pi hc (iht rt ht fun c h => hav c (.inl h)) (ihb rb hb fun c h => hav c (.inr h))
  | letE hc _ _ _ iht ihv ihb =>
    intro raw hr hav
    obtain ⟨rt, rv, rb, rfl, ht, hv, hb⟩ := raw_inv hc hr
    exact .letE hc (iht rt ht fun c h => hav c (.inl h)) (ihv rv hv fun c h => hav c (.inr (.inl h)))
      (ihb rb hb fun c h => hav c (.inr (.inr h)))
  | proj hc hres hco hdec huniq hlt hfi _ hpt ihs =>
    intro raw hr hav
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact .proj hc (by rw [drop_resolve (hav _ (.inl rfl))]; exact hres) hco hdec huniq hlt hfi
      (ihs rs hs fun c h => hav c (.inr h)) hpt


/-- The logical world `L` with the names `D` unresolved and the spellings `S` unsupported. -/
noncomputable def _root_.Layered.Nbe.LogicalWorld.drop (L : LogicalWorld) (D : U32 → Prop) (S : Lean.Name → Prop) : LogicalWorld :=
  { L with B := L.B.drop D S }










end Layered.Check
