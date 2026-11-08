import Proof.Nbe.SemanticReading

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Locality of term denotations

A stored term's denotation depends only on the values of the de Bruijn indices
it mentions (`TermDen.local`), under a reading that is the world's
(`ReadingMatches`):
- `OpenDenotes.local`: an expression's denotation depends only on its loose
  bound variables (`Loose`);
- `ExprReads.loose_mentions`: a loose bound variable of a stored term's
  reading is an index the world's term mentions. -/

universe v

variable {V : Type v} [SetTheory V]

/-- Bound variable `i` occurs loose in an expression. -/
inductive Loose : ConLeche.Expr → Nat → Prop
  | bvar {i} : Loose (.bvar i) i
  | appF {f a i} : Loose f i → Loose (.app f a) i
  | appA {f a i} : Loose a i → Loose (.app f a) i
  | lamT {t b i} : Loose t i → Loose (.lam t b) i
  | lamB {t b i} : Loose b (i + 1) → Loose (.lam t b) i
  | piT {t b i} : Loose t i → Loose (.forallE t b) i
  | piB {t b i} : Loose b (i + 1) → Loose (.forallE t b) i
  | letT {t v b i} : Loose t i → Loose (.letE t v b) i
  | letV {t v b i} : Loose v i → Loose (.letE t v b) i
  | letB {t v b i} : Loose b (i + 1) → Loose (.letE t v b) i
  | proj {T j e i} : Loose e i → Loose (.proj T j e) i

/-- A ground expression has no loose bound variable. -/
theorem Ground.not_loose {e : ConLeche.Expr} {i : Nat} (hg : Ground e) (h : Loose e i) : False := by
  induction h with
  | bvar => exact hg
  | appF _ ih | lamT _ ih | piT _ ih => exact ih hg.1
  | appA _ ih | lamB _ ih | piB _ ih => exact ih hg.2
  | letT _ ih => exact ih hg.1
  | letV _ ih => exact ih hg.2.1
  | letB _ ih => exact ih hg.2.2
  | proj _ ih => exact ih hg

/-- Environments agreeing below a binder agree on the binder's body. -/
theorem push_agree {ρ ρ' : Nat → V} {x : V} {P : Nat → Prop} (h : ∀ i, P (i + 1) → ρ i = ρ' i) :
    ∀ i, P i → push x ρ i = push x ρ' i
  | 0, _ => rfl
  | i + 1, hi => h i hi

/-- **An expression's denotation depends only on its loose bound
variables.** -/
theorem OpenDenotes.local {cval : ConLeche.Name → (ConLeche.Name → Nat) → V} {env φ loc}
    {ρ e x} (h : OpenDenotes cval env φ loc ρ e x) :
    ∀ {ρ'}, (∀ i, Loose e i → ρ i = ρ' i) → OpenDenotes cval env φ loc ρ' e x := by
  induction h with
  | bvar => intro ρ' hρ; rw [hρ _ .bvar]; exact .bvar
  | fvar => intro _ _; exact .fvar
  | sort => intro _ _; exact .sort
  | const hf hlen => intro _ _; exact .const hf hlen
  | app _ _ ihf iha =>
    intro ρ' hρ
    exact .app (ihf fun i hi => hρ i (.appF hi)) (iha fun i hi => hρ i (.appA hi))
  | lam _ _ ihA ihF =>
    intro ρ' hρ
    exact .lam (ihA fun i hi => hρ i (.lamT hi))
      fun x hx => ihF x hx (push_agree (P := Loose _) fun i hi => hρ i (.lamB hi))
  | pi _ _ ihA ihB =>
    intro ρ' hρ
    exact .pi (ihA fun i hi => hρ i (.piT hi))
      fun x hx => ihB x hx (push_agree (P := Loose _) fun i hi => hρ i (.piB hi))
  | letE _ _ ihv ihb =>
    intro ρ' hρ
    have hv := ihv fun i hi => hρ i (.letV hi)
    exact .letE hv (ihb (push_agree (P := Loose _) fun i hi => hρ i (.letB hi)))
  | proj_table ht _ ih =>
    intro ρ' hρ
    exact .proj_table ht (ih fun i hi => hρ i (.proj hi))
  | natLit h' _ =>
    intro ρ' _
    exact .natLit (.of_denotes (h'.ground (ground_natLitToConstructor _) ρ'))
  | strLit h' _ =>
    intro ρ' _
    exact .strLit (.of_denotes (h'.ground (ground_strLitToConstructor _) ρ'))

/-- **A loose bound variable of a stored term's reading is mentioned** by the
world's term, under a reading that is the world's. -/
theorem ExprReads.loose_mentions {W : World} {R : Reading V} (hR : ReadingMatches W R) {e E}
    (h : Spec.ExprReads R.t R.env R.locals e E) : ∀ {i}, Loose E i → Mentions W e i := by
  induction h with
  | bound hn =>
    intro i hi
    cases hi
    exact .bound (by rw [hR.nodes]; exact hn)
  | free | sort | const | nat | str => intro i hi; cases hi
  | app hn _ _ ihf iha =>
    intro i hi
    have hn' := (hR.nodes _).trans hn
    cases hi with
    | appF h => exact .appF hn' (ihf h)
    | appA h => exact .appA hn' (iha h)
  | lam hn _ _ iha ihb =>
    intro i hi
    have hn' := (hR.nodes _).trans hn
    cases hi with
    | lamT h => exact .lamD hn' (iha h)
    | lamB h => exact .lamB hn' (ihb h)
  | pi hn _ _ iha ihb =>
    intro i hi
    have hn' := (hR.nodes _).trans hn
    cases hi with
    | piT h => exact .piD hn' (iha h)
    | piB h => exact .piB hn' (ihb h)
  | letE hn _ _ _ iha ihv ihb =>
    intro i hi
    have hn' := (hR.nodes _).trans hn
    cases hi with
    | letT h => exact .letT hn' (iha h)
    | letV h => exact .letV hn' (ihv h)
    | letB h => exact .letB hn' (ihb h)
  | proj hn _ _ ih =>
    intro i hi
    have hn' := (hR.nodes _).trans hn
    cases hi with
    | proj h => exact .proj hn' (ih h)

/-- **A stored term's denotation depends only on the indices it mentions.** -/
theorem TermDen.local {W : World} {R : Reading V} (hR : ReadingMatches W R) {φ loc ρ ρ' e x}
    (h : TermDen R φ loc ρ e x) (hρ : ∀ i, Mentions W e i → ρ i = ρ' i) : TermDen R φ loc ρ' e x := by
  obtain ⟨E, hE, hx⟩ := h
  exact ⟨E, hE, hx.local fun i hi => hρ i (ExprReads.loose_mentions hR hE hi)⟩

end Kernel.Proof.Nbe
