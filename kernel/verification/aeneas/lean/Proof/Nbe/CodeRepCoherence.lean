import Proof.Nbe.CodeRep

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Coherence of representations

Two representations of one code are equal expressions, at the first
representation's type. A closure's representations may come from different
source certificates in different telescopes: the term is read the same way, its
substitutions agree on the variables it mentions by coherence of the cells,
and functionality of substitution equates the results. No injectivity of type
formers is used. Lambda types are excluded: two certificates of one body give
two codomains, and equating them is unique typing. -/

open SExpr

/-- Variable `i` occurs free in an expression. -/
inductive SExpr.Free : SExpr → Nat → Prop
  | var {i} : Free (.var i) i
  | appF {f a i} : Free f i → Free (.app f a) i
  | appA {f a i} : Free a i → Free (.app f a) i
  | lamA {A b i} : Free A i → Free (.lam A b) i
  | lamB {A b i} : Free b (i + 1) → Free (.lam A b) i
  | piA {A B i} : Free A i → Free (.pi A B) i
  | piB {A B i} : Free B (i + 1) → Free (.pi A B) i

/-- Substitution reads only the free variables. -/
theorem SExpr.subst_congr : ∀ (e : SExpr) {σ τ : Nat → SExpr}, (∀ i, e.Free i → σ i = τ i) →
    e.subst σ = e.subst τ
  | .var _, _, _, h => h _ .var
  | .sort _, _, _, _ => rfl
  | .app f a, _, _, h => by
    simp only [subst, subst_congr f fun i hi => h i (.appF hi), subst_congr a fun i hi => h i (.appA hi)]
  | .lam A b, σ, τ, h => by
    simp only [subst, subst_congr A fun i hi => h i (.lamA hi)]
    congr 1
    exact subst_congr b fun i hi => by
      cases i with
      | zero => rfl
      | succ i => simp only [upSub, h i (.lamB hi)]
  | .pi A B, σ, τ, h => by
    simp only [subst, subst_congr A fun i hi => h i (.piA hi)]
    congr 1
    exact subst_congr B fun i hi => by
      cases i with
      | zero => rfl
      | succ i => simp only [upSub, h i (.piB hi)]

/-- A read term's free variables are the indices it mentions. -/
theorem TermRep.mentions {W : World} {us e E} (h : TermRep W us e E) :
    ∀ {i}, E.Free i → Mentions W e i := by
  induction h with
  | bound hn => intro i hi; cases hi; exact .bound hn
  | sort => intro i hi; cases hi
  | app hn _ _ ihf iha =>
    intro i hi
    cases hi with
    | appF h => exact .appF hn (ihf h)
    | appA h => exact .appA hn (iha h)
  | lam hn _ _ ihd ihb =>
    intro i hi
    cases hi with
    | lamA h => exact .lamD hn (ihd h)
    | lamB h => exact .lamB hn (ihb h)
  | pi hn _ _ ihd ihb =>
    intro i hi
    cases hi with
    | piA h => exact .piD hn (ihd h)
    | piB h => exact .piB hn (ihb h)

/-- A term is read one way. -/
theorem TermRep.functional {W : World} {us e E} (h : TermRep W us e E) :
    ∀ {E'}, TermRep W us e E' → E' = E := by
  induction h with
  | bound hn => intro E' h'; exact h'.bound_inv hn
  | sort hn hl => intro E' h'; exact h'.sort_inv hn hl
  | app hn _ _ ihf iha =>
    intro E' h'
    obtain ⟨F, A, rfl, hf, ha⟩ := h'.app_inv hn
    rw [ihf hf, iha ha]
  | lam hn _ _ ihd ihb =>
    intro E' h'
    obtain ⟨D, B, rfl, hd, hb⟩ := h'.lam_inv hn
    rw [ihd hd, ihb hb]
  | pi hn _ _ ihd ihb =>
    intro E' h'
    obtain ⟨D, B, rfl, hd, hb⟩ := h'.pi_inv hn
    rw [ihd hd, ihb hb]

/-- A code containing no lambda type: neither it nor its spine arguments and
captured cells are one. -/
inductive CVal.NoLamType : CVal → Prop
  | neutral {h es} : (∀ a, CElim.app a ∈ es → NoLamType a) → NoLamType (.neutral h es)
  | lam {d σ b} : (∀ i c, σ.cell i = some c → NoLamType c) → NoLamType (.lam d σ b)
  | pi {d σ b} : (∀ i c, σ.cell i = some c → NoLamType c) → NoLamType (.pi d σ b)
  | sort {u} : NoLamType (.sort u)
  | nat {k} : NoLamType (.nat k)
  | str {e} : NoLamType (.str e)
  | unused : NoLamType .unused

/-- The free variables of a typed expression are bound in its telescope. -/
def DForm.FreeBound : DForm → Prop
  | .typed Γ a _ => ∀ i, a.Free i → ∃ A, Γ.lookup i = some A
  | _ => True

theorem DJ.freeBound {f} (h : DJ f) : f.FreeBound := by
  induction h with
  | var _ hl => intro i hi; cases hi; exact ⟨_, hl⟩
  | sort => intro i hi; cases hi
  | pi _ _ ihA ihB =>
    intro i hi
    cases hi with
    | piA h => exact ihA i h
    | piB h =>
      obtain ⟨A, hA⟩ := ihB (i + 1) h
      simp only [Tele.lookup, Option.map_eq_some_iff] at hA
      obtain ⟨A', hA', -⟩ := hA
      exact ⟨A', hA'⟩
  | lam _ _ _ ihA _ ihb =>
    intro i hi
    cases hi with
    | lamA h => exact ihA i h
    | lamB h =>
      obtain ⟨A, hA⟩ := ihb (i + 1) h
      simp only [Tele.lookup, Option.map_eq_some_iff] at hA
      obtain ⟨A', hA', -⟩ := hA
      exact ⟨A', hA'⟩
  | app _ _ _ _ _ _ ihf iha =>
    intro i hi
    cases hi with
    | appF h => exact ihf i h
    | appA h => exact iha i h
  | conv _ _ ih => exact ih
  | _ => trivial

namespace CodeRep

variable {W : World} {ξ : RigidMap} {Θ : Tele}

theorem rigid_inv {k D e A} (h : CodeRep W ξ Θ (.neutral (.rigid k D) []) e A) :
    ∃ i, ξ k D = some i ∧ e = .var i := by
  generalize hc : CVal.neutral (.rigid k D) [] = c at h
  induction h with
  | rigid hξ => cases hc; exact ⟨_, hξ, rfl⟩
  | spine =>
    simp only [CVal.neutral.injEq] at hc
    exact absurd hc.2 (by simp)
  | conv _ _ ih => exact ih hc
  | _ => cases hc

theorem spine_inv {h es a e A} (hr : CodeRep W ξ Θ (.neutral h (es ++ [.app a])) e A) :
    ∃ f a' X Y u v, Formed Θ X u ∧ Formed (X :: Θ) Y v ∧ CodeRep W ξ Θ (.neutral h es) f (.pi X Y) ∧
      CodeRep W ξ Θ a a' X ∧ e = .app f a' := by
  generalize hc : CVal.neutral h (es ++ [.app a]) = c at hr
  induction hr with
  | rigid =>
    simp only [CVal.neutral.injEq] at hc
    exact absurd hc.2.symm (by simp)
  | spine hX hY hf ha =>
    simp only [CVal.neutral.injEq] at hc
    obtain ⟨rfl, h2⟩ := hc
    obtain ⟨rfl, h3⟩ := List.append_inj' h2 rfl
    simp only [List.cons.injEq, CElim.app.injEq, and_true] at h3
    subst h3
    exact ⟨_, _, _, _, _, _, hX, hY, hf, ha, rfl⟩
  | conv _ _ ih => exact ih hc
  | _ => cases hc

theorem sort_inv {u e A} (h : CodeRep W ξ Θ (.sort u) e A) : e = .sort u := by
  generalize hc : CVal.sort u = c at h
  induction h with
  | sort => cases hc; rfl
  | conv _ _ ih => exact ih hc
  | _ => cases hc

open Classical in
/-- A closure's representations agree: its term is read once, and its
substitutions agree, by coherence of the mentioned cells, on the variables the
term mentions. -/
theorem closure_eq {Γ s s₂ E T} {mentions : Nat → Prop} (hS : SubOK Θ Γ s) (hT : Typed Γ E T)
    (hfree : ∀ i, E.Free i → mentions i)
    (hcell : ∀ i A, mentions i → Γ.lookup i = some A → TmEq Θ (s i) (s₂ i) (A.subst s)) :
    TmEq Θ (E.subst s) (E.subst s₂) (T.subst s) := by
  let s' : Nat → SExpr := fun i => if E.Free i then s₂ i else s i
  have he : E.subst s₂ = E.subst s' :=
    SExpr.subst_congr E fun i hi => by simp only [s', if_pos hi]
  rw [he]
  refine Typed.subst_eq hT ⟨hS, fun i A hA => ?_⟩
  by_cases hi : E.Free i
  · simp only [s', if_pos hi]; exact hcell i A (hfree i hi) hA
  · simp only [s', if_neg hi]; exact .refl (hS.2 i A hA)

/-- **Coherence**: two representations of one code without lambda types are
equal expressions, at the first one's type. -/
theorem coherent {c e₁ A₁} (h : CodeRep W ξ Θ c e₁ A₁) (hc : c.NoLamType) :
    ∀ {e₂ A₂}, CodeRep W ξ Θ c e₂ A₂ → TmEq Θ e₁ e₂ A₁ := by
  induction h with
  | rigid hξ hl hD hDA =>
    intro e₂ A₂ h₂
    obtain ⟨i', hξ', rfl⟩ := h₂.rigid_inv
    rw [hξ] at hξ'; cases hξ'
    exact .refl (CodeRep.rigid hξ hl hD hDA).typed
  | spine hA hB _ _ ihf iha =>
    intro e₂ A₂ h₂
    cases hc with
    | neutral hargs =>
    obtain ⟨f₂, a₂, X, Y, _, _, _, _, hf₂, ha₂, rfl⟩ := h₂.spine_inv
    refine .appCong hA hB (ihf (.neutral fun a ha => hargs a (by simp [ha])) hf₂)
      (iha (hargs _ (by simp)) ha₂)
  | sort hc' => intro e₂ A₂ h₂; rw [h₂.sort_inv]; exact .refl (.sort hc')
  | conv _ hAB ih => intro e₂ A₂ h₂; exact .eqConv (ih hc h₂) hAB
  | @lam d σ b Γ s D Bb T hS hsome _ hd hb hT ihcell =>
    intro e₂ A₂ h₂
    cases hc with
    | lam hcells =>
    obtain ⟨Γ₂, s₂, D₂, Bb₂, T₂, -, -, hrep₂, hd₂, hb₂, hT₂, rfl, -⟩ := h₂.lam_inv
    obtain rfl := hd.functional hd₂
    obtain rfl := hb.functional hb₂
    refine closure_eq hS hT (mentions := (SExpr.lam _ _).Free) (fun i hi => hi) ?_
    intro i A hfi hA
    have hm : ClosureMentions W d b i := by
      cases hfi with
      | lamA h => exact Or.inl (hd.mentions h)
      | lamB h => exact Or.inr (hb.mentions h)
    obtain ⟨c, hcell⟩ := Option.isSome_iff_exists.mp (hsome i A hm hA)
    obtain ⟨A₂, hA₂⟩ := DJ.freeBound hT₂ i hfi
    exact ihcell i A c hm hA hcell (hcells i c hcell) (hrep₂ i A₂ c hm hA₂ hcell)
  | @pi d σ b Γ s D Bb T hS hsome _ hd hb hT ihcell =>
    intro e₂ A₂ h₂
    cases hc with
    | pi hcells =>
    obtain ⟨Γ₂, s₂, D₂, Bb₂, T₂, -, -, hrep₂, hd₂, hb₂, hT₂, rfl, -⟩ := h₂.pi_inv
    obtain rfl := hd.functional hd₂
    obtain rfl := hb.functional hb₂
    refine closure_eq hS hT (mentions := (SExpr.pi _ _).Free) (fun i hi => hi) ?_
    intro i A hfi hA
    have hm : ClosureMentions W d b i := by
      cases hfi with
      | piA h => exact Or.inl (hd.mentions h)
      | piB h => exact Or.inr (hb.mentions h)
    obtain ⟨c, hcell⟩ := Option.isSome_iff_exists.mp (hsome i A hm hA)
    obtain ⟨A₂, hA₂⟩ := DJ.freeBound hT₂ i hfi
    exact ihcell i A c hm hA hcell (hcells i c hcell) (hrep₂ i A₂ c hm hA₂ hcell)
  | lamType => intro _ _ _; cases hc

end CodeRep

end Kernel.Proof.Nbe
