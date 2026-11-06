import JS.Types.Safety.Assign

/-!
# First-order expressions

Expressions without calls, allocation or functions: literals, variables, `this`, the operators
and tests, conditionals and logical operators, property reads, and assignments and updates of
variables. Their safety holds at every fuel.
-/

namespace JS

/-- An expression of the first-order fragment. -/
def Expr.firstOrder : Expr → Bool
  | .num _ | .str _ | .bool _ | .null | .undefined | .ident _ | .this => true
  | .unary _ e | .member e _ => e.firstOrder
  | .binary _ a b | .logical _ a b | .seq a b => a.firstOrder && b.firstOrder
  | .cond a b c => a.firstOrder && b.firstOrder && c.firstOrder
  | .assign _ (.ident _) v => v.firstOrder
  | .update _ _ (.ident _) => true
  | _ => false

end JS

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- First-order expressions. -/
def FirstOrder (e : Expr) : Prop := e.firstOrder = true

theorem Expr.firstOrder_unnamed {e : Expr} (h : e.firstOrder = true) : e.unnamed = true := by
  cases e <;> simp_all [Expr.firstOrder, Expr.unnamed]

/-- The place an identifier target denotes: its variable. -/
theorem HasPlace.ident_inv {Γ : Ctx} {Φ : Flow} {x : String} {pl : Place} {r w : Ty} {Φ₁ : Fl}
    (h : HasPlace Γ (some Φ) (.ident x) pl r w Φ₁) :
    ∃ vt, Γ.lookup x = some vt ∧ vt.mutable = true ∧ Φ.typeOf Γ x = some r ∧ pl = .var x ∧
      w = vt.ty ∧ Φ₁ = some Φ := by
  cases h with
  | var hx hm _ hr => exact ⟨_, hx, hm, hr, rfl, rfl, rfl⟩

set_option maxHeartbeats 8000000 in
/-- The induction step for first-order expressions: safety at fuel `k + 1` from safety at every
smaller fuel, by recursion over the derivation for subsumption. -/
theorem firstOrder_step {k : Nat} (ih : ∀ j ≤ k, ExprSafe FirstOrder j) (hnat : NatSucc) {Γ : Ctx} {Φ' : Fl}
    {e : Expr} {τ : Ty} {Φt Φf : Fl} (hd : HasType Γ Φ' e τ Φt Φf) :
    ∀ (Φ : Flow) (σ : List (String × Ty)) (W : StoreTy) (s : State) (env : EnvLoc), some Φ = Φ' →
      FirstOrder e → Γ.Covers e.summary → Typed W s env Γ σ Φ →
      Out W s env e.summary [] (ExprR env Γ σ τ Φt Φf) (run (evalExpr (k + 1) env e) s) := by
  have ihk : ExprSafe FirstOrder k := ih k (Nat.le_refl k)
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
    exact safe_numeric ihk hop hfo he hsub hc ht
  case not =>
    intro Γ Φ e τ t f he _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_not ihk hfo he hc ht
  case typeof =>
    intro Γ Φ e τ t f he _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_typeof ihk hfo he hc ht
  case void =>
    intro Γ Φ e τ t f he _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_void ihk hfo he hc ht
  case binary =>
    intro Γ Φ a s at' af b t bt bf op τ hda hdb hop _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_binary ihk hnat hfo.1 hfo.2 hda hdb hop hc ht
  case boundLt =>
    intro i I Γ Φ s t f a e ro hI hdi hsub _ hτ _ Φ₀ σ W st env hΦ hfo _ ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_boundLt ihk hfo.1 hI hdi hsub hτ ht
  case boundGt =>
    intro i I Γ Φ s t f a e ro hI hdi hsub _ hτ _ Φ₀ σ W st env hΦ hfo _ ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_boundGt ihk hfo.2 hI hdi hsub hτ ht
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
    exact safe_and ihk hfo.1 hfo.2 hda hdb hc ht
  case or =>
    intro Γ Φ a s at' af b t bt bf hda hdb _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_or ihk hfo.1 hfo.2 hda hdb hc ht
  case nullish =>
    intro Γ Φ a s at' af b t bt bf hda hdb _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_nullish ihk hfo.1 hfo.2 hda hdb hc ht
  case cond =>
    intro Γ Φ c s ct cf a t at' af b u bt bf hdc hda hdb _ _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_cond ihk hfo.1.1 hfo.1.2 hfo.2 hdc hda hdb hc ht
  case member =>
    intro Γ Φ o s t f name τ hdo hm _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    exact safe_member ihk hfo hdo hm hc ht
  case seq =>
    intro Γ Φ a s at' af b t bt bf hda hdb _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    simp only [FirstOrder, Expr.firstOrder, Bool.and_eq_true] at hfo
    exact safe_seq ihk hfo.1 hfo.2 hda hdb hc ht
  case assign =>
    intro Γ Φ target pl r w Φ₁ v s t f hpl hdv hsub _ _ _ Φ₀ σ W st env hΦ hfo hc ht; cases hΦ
    cases target with
    | ident x =>
      obtain ⟨vt, hx, hmut, _, rfl, rfl, rfl⟩ := hpl.ident_inv
      cases k with
      | zero =>
        simp only [evalExpr, Expr.isPattern, Bool.false_eq_true, ↓reduceIte, evalRef]
        rw [run_bind, run_throw]; trivial
      | succ k =>
        have ihk' : ExprSafe FirstOrder k := ih k (Nat.le_succ k)
        exact safe_assign_var ihk' hx hmut hfo (Expr.firstOrder_unnamed hfo) hdv hsub hc ht
    | _ => simp [FirstOrder, Expr.firstOrder] at hfo
  case assignOp =>
    intro Γ Φ target pl r w Φ₁ v s t f op τ hpl hdv hop hsub _ _ _ Φ₀ σ W st env hΦ hfo hc ht
    cases hΦ
    cases target with
    | ident x =>
      obtain ⟨vt, hx, hmut, hr, rfl, rfl, rfl⟩ := hpl.ident_inv
      cases k with
      | zero =>
        simp only [evalExpr, evalRef]
        rw [run_bind, run_throw]; trivial
      | succ k =>
        exact safe_assignOp_var ihk hnat hx hmut hr hfo hdv hop hsub hc ht
    | _ => simp [FirstOrder, Expr.firstOrder] at hfo
  case update =>
    intro Γ Φ target pl r w Φ₁ n incr pre hpl hr hn hsub _ _ Φ₀ σ W st env hΦ hfo hc ht
    cases hΦ
    cases target with
    | ident x =>
      obtain ⟨vt, hx, hmut, hτ, rfl, rfl, rfl⟩ := hpl.ident_inv
      cases k with
      | zero =>
        simp only [evalExpr, evalRef]
        rw [run_bind, run_throw]; trivial
      | succ k =>
        exact safe_update_var hnat hx hmut hτ hr hn hsub ht
    | _ => simp [FirstOrder, Expr.firstOrder] at hfo
  all_goals intros
  all_goals first
    | trivial
    | (rename_i hfo _ _; simp [FirstOrder, Expr.firstOrder] at hfo)


end JS.Types

namespace JS.Types

open JS.Logic (run)

/-- First-order expressions are safe at every fuel. -/
theorem firstOrder_safe_le (hnat : NatSucc) : ∀ k, ∀ j ≤ k, ExprSafe FirstOrder j
  | 0, j, hj => by
    rw [Nat.le_zero.mp hj]
    exact expr_zero _
  | k + 1, j, hj => by
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact firstOrder_safe_le hnat k j (Nat.le_of_lt_succ hj)
    · exact fun hfo hd hc ht =>
        firstOrder_step (firstOrder_safe_le hnat k) hnat hd _ _ _ _ _ rfl hfo hc ht

theorem firstOrder_safe (hnat : NatSucc) (k : Nat) : ExprSafe FirstOrder k :=
  firstOrder_safe_le hnat k k (Nat.le_refl k)

/-- `ExpressionSafety` for first-order expressions: literals, variables, `this`, operators and
tests, conditionals and logical operators, property reads, and assignments and updates of
variables. -/
theorem firstOrder_expressionSafety (hnat : NatSucc) :
    ∀ Γ σ Φ e τ Φt Φf W s env, e.firstOrder = true → HasType Γ (some Φ) e τ Φt Φf →
      σ.map (·.1) = Γ.tvars → Γ.Covers e.summary → StoreOK W s → LibraryOK W s →
      EnvMatches W s env Γ σ (some Φ) →
      ∀ k, ExprOutcome W env Γ σ τ Φt Φf (Φ.weaken Γ e.summary) ((evalExpr k env e).run s) := by
  intro Γ σ Φ e τ Φt Φf W s env hfo hd hσ hc hs hl he k
  have ht : Typed W s env Γ σ Φ := ⟨hσ, hs, hl, he⟩
  exact ExprOutcome.of_out ht (firstOrder_safe hnat k hfo hd hc ht)

end JS.Types
