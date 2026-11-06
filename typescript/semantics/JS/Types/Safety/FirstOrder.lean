import JS.Types.Safety.Bounds

/-!
# First-order expressions

Expressions without calls, allocation, functions or assignments: literals, variables, `this`,
the operators and tests, conditionals and logical operators, and property reads. Their safety
holds at every fuel.
-/

namespace JS

/-- An expression of the first-order fragment. -/
def Expr.firstOrder : Expr → Bool
  | .num _ | .str _ | .bool _ | .null | .undefined | .ident _ | .this => true
  | .unary _ e | .member e _ => e.firstOrder
  | .binary _ a b | .logical _ a b | .seq a b => a.firstOrder && b.firstOrder
  | .cond a b c => a.firstOrder && b.firstOrder && c.firstOrder
  | _ => false

end JS

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- First-order expressions. -/
def FirstOrder (e : Expr) : Prop := e.firstOrder = true

theorem safe_negLit {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy}
    {s : State} {env : EnvLoc} {n : Number} {l : Lit} (hl : Lit.ofNumber? n.neg = some l)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.unary .neg (.num n)).summary [] (ExprR env Γ σ (.lit l) (some Φ) (some Φ))
      (run (evalExpr (k + 1) env (.unary .neg (.num n))) s) := by
  rw [evalExpr_unary]
  cases k with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ k =>
    rw [run_bind, show run (evalExpr (k + 1) env (.num n)) s = (.ok (.number n), s) by
      simp [evalExpr, run_pure]]
    exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_lit]; exact ValueHasType.ofNumber hl)
      ht.flow)

end JS.Types

namespace JS.Types

open JS.Logic (run)

set_option maxHeartbeats 8000000 in
/-- The induction step for first-order expressions: safety at fuel `k + 1` from safety at `k`,
by recursion over the derivation for subsumption. -/
theorem firstOrder_step {k : Nat} (ih : ExprSafe FirstOrder k) (hnat : NatSucc) {Γ : Ctx} {Φ' : Fl}
    {e : Expr} {τ : Ty} {Φt Φf : Fl} (hd : HasType Γ Φ' e τ Φt Φf) :
    ∀ (Φ : Flow) (σ : List (String × Ty)) (W : StoreTy) (s : State) (env : EnvLoc), some Φ = Φ' →
      FirstOrder e → Γ.Covers e.summary → Typed W s env Γ σ Φ →
      Out W s env e.summary [] (ExprR env Γ σ τ Φt Φf) (run (evalExpr (k + 1) env e) s) := by
  has_type_rec (fun Γ Φ' e τ Φt Φf _ => ∀ (Φ : Flow) (σ : List (String × Ty)) (W : StoreTy)
      (s : State) (env : EnvLoc), some Φ = Φ' → FirstOrder e → Γ.Covers e.summary →
      Typed W s env Γ σ Φ →
      Out W s env e.summary [] (ExprR env Γ σ τ Φt Φf) (run (evalExpr (k + 1) env e) s)) using hd
  case dead => intro _ _ _ _ _ _ _ hΦ; cases hΦ
  case subsume =>
    intro Γ Φ e s t f τ _ hsub ihd Φ₀ σ W st env hΦ hfo hc ht
    exact (ihd Φ₀ σ W st env hΦ hfo hc ht).mono (fun _ h => h) (fun h => h) (fun _ h => h)
      (fun _ _ _ _ ⟨hv, hty, hf⟩ => ⟨hv, hty.of_subtype (sub_subst σ _ _ hsub), hf⟩)
  case num => intro n l Γ Φ hl Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_num hl ht
  case negLit => intro n l Γ Φ hl Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_negLit hl ht
  case nan => intro n Γ Φ _ Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_nan ht
  case str => intro Γ Φ str Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_str ht
  case bool => intro Γ Φ b Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_bool ht
  case null => intro Γ Φ Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_null ht
  case undefined => intro Γ Φ Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_undefined ht
  case ident =>
    intro Γ x vt Φ τ hx _ hτ Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_ident hx hτ ht
  case this => intro Γ Φ Φ₀ σ W st env hΦ _ _ ht; cases hΦ; exact safe_this ht
  case numeric =>
    intro op Γ Φ e τ t f hop he hsub _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_numeric ih hop hfo he hsub hc ht
  case not =>
    intro Γ Φ e τ t f he _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_not ih hfo he hc ht
  case typeof =>
    intro Γ Φ e τ t f he _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_typeof ih hfo he hc ht
  case void =>
    intro Γ Φ e τ t f he _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_void ih hfo he hc ht
  case binary =>
    intro Γ Φ a s at' af b t bt bf op τ hda hdb hop _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_binary ih hnat hfo.1 hfo.2 hda hdb hop hc ht
  case boundLt =>
    intro i I Γ Φ s t f a e ro hI hdi hsub _ hτ _ Φ₀ σ W st env hΦ hfo _ ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_boundLt ih hfo.1 hI hdi hsub hτ ht
  case boundGt =>
    intro i I Γ Φ s t f a e ro hI hdi hsub _ hτ _ Φ₀ σ W st env hΦ hfo _ ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_boundGt ih hfo.2 hI hdi hsub hτ ht
  case lengthZero =>
    intro op eq z Φ a Γ e ro hop hz _ hτ Φ₀ σ W st env hΦ _ _ ht; cases hΦ
    exact safe_lengthZero hop hz hτ ht
  case eqTypeof =>
    intro op eq Γ x vt Φ τ tag hop hx _ hτ Φ₀ σ W st env hΦ _ _ ht; cases hΦ
    exact safe_eqTypeof hop hx hτ ht
  case eqLit =>
    intro op eq Γ x vt Φ τ l v hop hx _ hτ hl Φ₀ σ W st env hΦ _ _ ht; cases hΦ
    exact safe_eqLit hop hx hτ hl ht
  case eqField =>
    intro op eq Γ x vt Φ τ fname ft l v hop hx _ hτ hrf hl Φ₀ σ W st env hΦ _ _ ht; cases hΦ
    exact safe_eqField hop hx hτ hrf hl ht
  case and =>
    intro Γ Φ a s at' af b t bt bf hda hdb _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_and ih hfo.1 hfo.2 hda hdb hc ht
  case or =>
    intro Γ Φ a s at' af b t bt bf hda hdb _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_or ih hfo.1 hfo.2 hda hdb hc ht
  case nullish =>
    intro Γ Φ a s at' af b t bt bf hda hdb _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_nullish ih hfo.1 hfo.2 hda hdb hc ht
  case cond =>
    intro Γ Φ c s ct cf a t at' af b u bt bf hdc hda hdb _ _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_cond ih hfo.1.1 hfo.1.2 hfo.2 hdc hda hdb hc ht
  case member =>
    intro Γ Φ o s t f name τ hdo hm _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_member ih hfo hdo hm hc ht
  case seq =>
    intro Γ Φ a s at' af b t bt bf hda hdb _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_seq ih hfo.1 hfo.2 hda hdb hc ht
  all_goals intros
  all_goals first
    | trivial
    | (rename_i hfo _ _; simp [FirstOrder, Expr.firstOrder] at hfo)

end JS.Types

namespace JS.Types

open JS.Logic (run)

/-- First-order expressions are safe at every fuel. -/
theorem firstOrder_safe (hnat : NatSucc) : ∀ k, ExprSafe FirstOrder k
  | 0 => expr_zero _
  | k + 1 => fun hfo hd hc ht => firstOrder_step (firstOrder_safe hnat k) hnat hd _ _ _ _ _ rfl hfo hc ht

theorem Flow.forget_nil (Φ : Flow) : Φ.forget [] = Φ := by
  simp only [Flow.forget, List.contains_nil, Bool.not_false, List.any_nil, Bool.and_self]
  have h {α : Type} (l : List α) : l.filter (fun _ => true) = l := List.filter_eq_self.mpr (by simp)
  rw [h, h]

/-- An expression outcome, from a typed outcome. -/
theorem ExprOutcome.of_out {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    {e : Expr} {τ : Ty} {Φt Φf : Fl} {o : Except Abort Value × State} (ht : Typed W s env Γ σ Φ)
    (h : Out W s env e.summary [] (ExprR env Γ σ τ Φt Φf) o) :
    ExprOutcome W env Γ σ τ Φt Φf (Φ.weaken Γ e.summary) o := by
  rcases o with ⟨r, s'⟩
  rcases r with ex | v
  · cases ex with
    | throw v =>
      obtain ⟨W', hst⟩ := h
      refine ⟨W', hst.ext, hst.ok, ?_⟩
      have := ht.flow.frame ht.store hst.ext hst.ok hst.preserves hst.assigns hst.newEnvs
      rwa [Flow.forget_nil] at this
    | outOfFuel => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, _, hty, hf⟩ := h
    exact ⟨W', hst.ext, hst.ok, hty, hf⟩

/-- `ExpressionSafety` for first-order expressions: literals, variables, `this`, operators and
tests, conditionals and logical operators, and property reads. -/
theorem firstOrder_expressionSafety (hnat : NatSucc) :
    ∀ Γ σ Φ e τ Φt Φf W s env, e.firstOrder = true → HasType Γ (some Φ) e τ Φt Φf →
      σ.map (·.1) = Γ.tvars → Γ.Covers e.summary → StoreOK W s → LibraryOK W s →
      EnvMatches W s env Γ σ (some Φ) →
      ∀ k, ExprOutcome W env Γ σ τ Φt Φf (Φ.weaken Γ e.summary) ((evalExpr k env e).run s) := by
  intro Γ σ Φ e τ Φt Φf W s env hfo hd hσ hc hs hl he k
  have ht : Typed W s env Γ σ Φ := ⟨hσ, hs, hl, he⟩
  exact ExprOutcome.of_out ht (firstOrder_safe hnat k hfo hd hc ht)

end JS.Types
