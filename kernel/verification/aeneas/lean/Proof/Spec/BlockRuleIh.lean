import Proof.Spec.BlockRuleCallMatch

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local Checking GeneratedPackage Constructor ConstructorView Minor Recursion
  renameLocals mentionsLocal apps arguments)

universe v

/-- **Fitting transfers across domains reading alike level by level.** -/
theorem spineFit_congr_dom {V : Type v} [SetTheory V] : ∀ (Ds₁ Ds₂ : List Term) (σ₁ σ₂ : Nat → V),
    Ds₁.length = Ds₂.length →
    (∀ zs : List V, SpineFit σ₁ (Ds₁.take zs.length) zs →
      Ds₁[zs.length]?.map (interp V (consList zs σ₁)) = Ds₂[zs.length]?.map (interp V (consList zs σ₂))) →
    ∀ zs, SpineFit σ₁ Ds₁ zs ↔ SpineFit σ₂ Ds₂ zs
  | [], [], _, _, _, _, zs => by cases zs <;> simp [SpineFit]
  | D₁ :: Ds₁, D₂ :: Ds₂, σ₁, σ₂, hlen, hdom, zs => by
    have h0 : interp V σ₁ D₁ = interp V σ₂ D₂ := by simpa using hdom [] trivial
    cases zs with
    | nil => simp [SpineFit]
    | cons x zs =>
      simp only [SpineFit]
      rw [h0]
      constructor
      · rintro ⟨hx, hzs⟩
        refine ⟨hx, (spineFit_congr_dom Ds₁ Ds₂ (cons x σ₁) (cons x σ₂) (by simpa using hlen)
          (fun ws hws => ?_) zs).mp hzs⟩
        have h := hdom (x :: ws) ⟨by rw [h0]; exact hx, by simpa using hws⟩
        simpa [consList_cons] using h
      · rintro ⟨hx, hzs⟩
        refine ⟨hx, (spineFit_congr_dom Ds₁ Ds₂ (cons x σ₁) (cons x σ₂) (by simpa using hlen)
          (fun ws hws => ?_) zs).mpr hzs⟩
        have h := hdom (x :: ws) ⟨by rw [h0]; exact hx, by simpa using hws⟩
        simpa [consList_cons] using h
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen

variable {E : Env}

theorem Opening.types_read {environment : env.Environment} {parameters : List Name}
    (reads : PhaseSyntaxReads E (Checking.interpretation environment parameters)) :
    ∀ {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr},
      Opening (Checking.interpretation environment parameters) Γ e xs rest → ∀ (i : Nat) (x : Local),
      xs[i]? = some x → Readable E x.type ∧ x.type.looseBVarsBounded 0 = true
  | _, _, _, _, .done _, _, _, hx => nomatch hx
  | _, _, _, _, .bind hw hty _ _, 0, _, hx => by
    cases hx
    rcases hty with h | h
    · obtain ⟨hr, hb⟩ := reads.1 _ _ _ hw
      rw [h]
      simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at hb
      exact ⟨hr.1, hb.1⟩
    · exact reads.2 _ _ _ h
  | _, _, _, _, .bind _ _ _ rest, i + 1, x, hx => Opening.types_read reads rest i x hx

theorem Opening.rest_read {environment : env.Environment} {parameters : List Name}
    (reads : PhaseSyntaxReads E (Checking.interpretation environment parameters)) :
    ∀ {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr},
      Opening (Checking.interpretation environment parameters) Γ e xs rest →
      Readable E rest ∧ rest.looseBVarsBounded 0 = true
  | _, _, _, _, .done hw => reads.1 _ _ _ hw
  | _, _, _, _, .bind _ _ _ rest => Opening.rest_read reads rest

/-- An opening in a phase with readable syntax has good local types and a good residual. -/
theorem Opening.good {environment : env.Environment} {parameters : List Name}
    (reads : PhaseSyntaxReads E (Checking.interpretation environment parameters))
    {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr}
    (h : Opening (Checking.interpretation environment parameters) Γ e xs rest) (hnd : (Γ.map Local.id).Nodup) :
    ((Γ ++ xs).map Local.id).Nodup ∧ GoodTele E (Γ.map Local.id) xs ∧
      Good E ((Γ ++ xs).map Local.id) rest := by
  obtain ⟨hnd', htypes, hrest⟩ := Opening.support h hnd
  refine ⟨hnd', fun i x hx => ?_, ?_⟩
  · obtain ⟨hr, hb⟩ := Opening.types_read reads h i x hx
    exact ⟨hr, hb, fun y hy => by simpa using htypes i x hx y hy⟩
  · exact ⟨(Opening.rest_read reads h).1, (Opening.rest_read reads h).2, hrest⟩

end Kernel.Proof.ModelConstruction
