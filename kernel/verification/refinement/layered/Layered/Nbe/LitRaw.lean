import Layered.Nbe.LitModes
import LeapRefinement.Terms.Arena

/-!
# Literals and free variables of decoded terms

A node DAG that decodes to a raw term reaches a gated literal or a free variable only where the raw term has one,
so the literal-free modes of `Derives` follow from facts about decoded raw terms.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Terms

namespace Layered.Nbe

/-- Raw term `r` has a literal of a gated kind. -/
def RawHasLit (g : LitGate) : RawTerm → Prop
  | .natLit _ => g.nat = true
  | .strLit _ => g.str = true
  | .app f a => RawHasLit g f ∨ RawHasLit g a
  | .lam t b => RawHasLit g t ∨ RawHasLit g b
  | .pi t b => RawHasLit g t ∨ RawHasLit g b
  | .letE t v b => RawHasLit g t ∨ RawHasLit g v ∨ RawHasLit g b
  | .proj _ _ s => RawHasLit g s
  | _ => False

/-- Raw term `r` has the free variable `i`. -/
def RawFree : RawTerm → Nat → Prop
  | .free fv, i => fv.val = i
  | .app f a, i => RawFree f i ∨ RawFree a i
  | .lam t b, i => RawFree t i ∨ RawFree b i
  | .pi t b, i => RawFree t i ∨ RawFree b i
  | .letE t v b, i => RawFree t i ∨ RawFree v i ∨ RawFree b i
  | .proj _ _ s, i => RawFree s i
  | _, _ => False

section
variable {nodes : Nat → Option expr_ast.Node}

theorem RawTermDenotes.hasLit {g : LitGate} {e : Std.U32} {raw : RawTerm} (h : RawTermDenotes nodes e raw) :
    TermHasLit (fun x => nodes x.val) g e → RawHasLit g raw := by
  induction h with
  | bound hn | free hn | sort hn | const hn =>
    intro ht; cases ht <;> simp_all
  | natLit hn =>
    intro ht; cases ht <;> simp_all [RawHasLit]
  | strLit hn =>
    intro ht; cases ht <;> simp_all [RawHasLit]
  | app hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | appL h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.App.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | appR h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.App.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | lam hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | lamDom h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Lam.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | lamBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Lam.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | pi hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | piDom h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Pi.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | piBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Pi.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | letE hn _ _ _ ih1 ih2 ih3 =>
    intro ht
    cases ht with
    | letTy h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | letVal h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inr (.inl (ih2 ht'))
    | letBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inr (.inr (ih3 ht'))
    | _ => simp_all
  | proj hn _ ih =>
    intro ht
    cases ht with
    | projRecv h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Proj.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact ih ht'
    | _ => simp_all

theorem RawTermDenotes.termFree {e : Std.U32} {raw : RawTerm} {i : Nat} (h : RawTermDenotes nodes e raw) :
    TermFree (fun x => nodes x.val) e i → RawFree raw i := by
  induction h with
  | free hn =>
    intro ht
    cases ht with
    | free h' => simp only [hn, Option.some.injEq, expr_ast.Node.Free.injEq] at h'; subst h'; rfl
    | _ => simp_all
  | bound hn | sort hn | const hn | natLit hn | strLit hn =>
    intro ht; cases ht <;> simp_all
  | app hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | appL h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.App.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | appR h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.App.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | lam hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | lamDom h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Lam.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | lamBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Lam.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | pi hn _ _ ih1 ih2 =>
    intro ht
    cases ht with
    | piDom h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Pi.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | piBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Pi.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact .inr (ih2 ht')
    | _ => simp_all
  | letE hn _ _ _ ih1 ih2 ih3 =>
    intro ht
    cases ht with
    | letTy h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inl (ih1 ht')
    | letVal h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inr (.inl (ih2 ht'))
    | letBody h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Let.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact .inr (.inr (ih3 ht'))
    | _ => simp_all
  | proj hn _ ih =>
    intro ht
    cases ht with
    | projRecv h' ht' => simp only [hn, Option.some.injEq, expr_ast.Node.Proj.injEq] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; exact ih ht'
    | _ => simp_all

/-- A term decoding to a raw term without gated literals, whose free variables lie in `F`, is literal-free. -/
theorem RawTermDenotes.litTerm {W : World} {g : LitGate} {F : Nat → Prop} {e : Std.U32} {raw : RawTerm}
    (hn : ∀ x, W.node x = nodes x.val) (h : RawTermDenotes nodes e raw) (hl : ¬ RawHasLit g raw)
    (hf : ∀ i, RawFree raw i → F i) : LitTerm W g F e := by
  have hW : W.node = fun x => nodes x.val := funext hn
  refine ⟨fun ht => hl (RawTermDenotes.hasLit h (by rw [← hW]; exact ht)),
    fun i hi => hf i (RawTermDenotes.termFree h (by rw [← hW]; exact hi))⟩

end

section Mono
variable {W : World} {g : LitGate} {F F' : Nat → Prop}

theorem LitTerm.mono (hF : ∀ i, F i → F' i) {e : Std.U32} (h : LitTerm W g F e) : LitTerm W g F' e :=
  ⟨h.1, fun i hi => hF i (h.2 i hi)⟩

mutual
theorem LitHead.mono (hF : ∀ i, F i → F' i) : ∀ {h : CHead}, LitHead W g F h → LitHead W g F' h
  | .rigid _ ty, h => LitVal.mono hF (v := ty) h
  | .loc _ _ ty _, ⟨hi, hty, hv⟩ => ⟨hF _ hi, LitVal.mono hF (v := ty) hty, fun e he => (hv e he).mono hF⟩
  | .const .., _ => trivial
  | .proj _ _ recv, h => LitVal.mono hF (v := recv) h

theorem LitVal.mono (hF : ∀ i, F i → F' i) : ∀ {v : CVal}, LitVal W g F v → LitVal W g F' v
  | .neutral hd args, ⟨h1, h2⟩ => ⟨LitHead.mono hF (h := hd) h1, LitSpine.mono hF (xs := args) h2⟩
  | .lam _ σ _, ⟨h1, h2, h3, h4⟩ => ⟨h1.mono hF, h2.mono hF, LitEnvFor.mono hF (σ := σ) h3, LitEnvForBody.mono hF (σ := σ) h4⟩
  | .pi _ σ _, ⟨h1, h2, h3, h4⟩ => ⟨h1.mono hF, h2.mono hF, LitEnvFor.mono hF (σ := σ) h3, LitEnvForBody.mono hF (σ := σ) h4⟩
  | .lamType d σ _, ⟨h1, h2, h3⟩ => ⟨LitVal.mono hF (v := d) h1, h2.mono hF, LitEnvForBody.mono hF (σ := σ) h3⟩
  | .sort _, h => h
  | .nat _, h => h
  | .str _, h => h
  | .unused, h => h

theorem LitSpine.mono (hF : ∀ i, F i → F' i) : ∀ {xs : List CVal}, LitSpine W g F xs → LitSpine W g F' xs
  | [], h => h
  | a :: rest, ⟨h1, h2⟩ => ⟨LitVal.mono hF (v := a) h1, LitSpine.mono hF (xs := rest) h2⟩

theorem LitCellsFor.mono (hF : ∀ i, F i → F' i) {P : Nat → Prop} :
    ∀ {k : Nat} {cs : List (Option CVal)}, LitCellsFor W g F P k cs → LitCellsFor W g F' P k cs
  | _, [], h => h
  | _, none :: cs, h => LitCellsFor.mono hF (cs := cs) h
  | _, some a :: cs, ⟨h1, h2⟩ => ⟨fun hp => LitVal.mono hF (v := a) (h1 hp), LitCellsFor.mono hF (cs := cs) h2⟩

theorem LitEnvFor.mono (hF : ∀ i, F i → F' i) {e : Std.U32} :
    ∀ {σ : CEnv}, LitEnvFor W g F e σ → LitEnvFor W g F' e σ
  | .mk _ cs, h => LitCellsFor.mono hF (cs := cs) h

theorem LitEnvForBody.mono (hF : ∀ i, F i → F' i) {b : Std.U32} :
    ∀ {σ : CEnv}, LitEnvForBody W g F b σ → LitEnvForBody W g F' b σ
  | .mk _ cs, h => LitCellsFor.mono hF (cs := cs) h
end

end Mono

end Layered.Nbe
