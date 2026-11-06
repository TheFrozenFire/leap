import JS.Types.Safety.ForOf
import JS.Types.Safety.Induction

/-!
# `switch` statements

`switch (d) { case t₁: … default: … }` with literal case tests and no declarations in its
clauses: the discriminant is evaluated, the clauses run in a record of their own after the
enclosing one, from the first clause whose test strictly equals the discriminant, or else from the
default clause, falling through to the following clauses. A clause entered by its test learns
what the test says about a discriminant that is a variable or a property of one; when no test
matches, every test's failure is known.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-! ## Selecting a clause -/

/-- The value of a literal expression. -/
def litValue : Expr → Value
  | .num n => .number n
  | .str s => .string s
  | .bool b => .bool b
  | .null => .null
  | _ => .undefined

theorem run_literal {l : Expr} {u : Ty} (h : litExprTy l = some u) {k : Nat} {env : EnvLoc} {s : State} :
    run (evalExpr (k + 1) env l) s = (.ok (litValue l), s) := by
  cases l <;> simp_all [litExprTy, litValue, evalExpr, run_pure] <;> rfl

/-- Whether a clause's test strictly equals the discriminant. -/
def caseMatches (v : Value) (c : Option Expr × List Stmt) : Bool :=
  match c.1 with
  | some t => isStrictlyEqual v (litValue t)
  | none => false

/-- Selecting a clause with literal tests: the first whose test matches, without a change of
state. -/
theorem run_selectCase {env : EnvLoc} {v : Value} {s : State} :
    ∀ (cases : List (Option Expr × List Stmt)) (n : Nat),
      (∀ c ∈ cases, ∀ t, c.1 = some t → (litExprTy t).isSome = true) →
      run (selectCase n env v cases) s = (.ok (cases.findIdx? (caseMatches v)), s) ∨
        run (selectCase n env v cases) s = (.error .outOfFuel, s)
  | _, 0, _ => .inr (by simp [selectCase, run_throw])
  | [], _ + 1, _ => .inl (by simp [selectCase, run_pure])
  | (test, b) :: rest, n + 1, hl => by
    have ih := run_selectCase (env := env) (v := v) (s := s) rest n
      (fun c hc t ht => hl c (List.mem_cons_of_mem _ hc) t ht)
    cases test with
    | none =>
      simp only [selectCase, List.findIdx?_cons, caseMatches, Bool.false_eq_true, ↓reduceIte]
      rw [run_bind]
      rcases ih with h | h <;> simp [h, run_pure]
    | some t =>
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hl (some t, b) List.mem_cons_self t rfl)
      cases n with
      | zero =>
        right
        simp [selectCase, evalExpr, run_throw]
      | succ n =>
      simp only [selectCase, List.findIdx?_cons, caseMatches]
      rw [run_bind, run_literal hu]
      dsimp only
      by_cases hm : isStrictlyEqual v (litValue t) = true
      · left; simp [hm, run_pure]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        rw [run_bind]
        rcases ih with h | h <;> simp [h, run_pure]

/-! ## Inversions for the discriminant -/

set_option maxHeartbeats 4000000 in
/-- A variable's current type is below any type derived for it. -/
theorem HasType.ident_type_inv {Γ : Ctx} {Φ : Fl} {e : Expr} {τ : Ty} {t f : Fl}
    (hd : HasType Γ Φ e τ t f) : ∀ x Φ₀, e = .ident x → Φ = some Φ₀ →
      ∃ vt τx, Γ.lookup x = some vt ∧ Φ₀.typeOf Γ x = some τx ∧ sub τx τ = true := by
  has_type_rec (fun Γ Φ e τ _ _ _ => ∀ x Φ₀, e = .ident x → Φ = some Φ₀ →
    ∃ vt τx, Γ.lookup x = some vt ∧ Φ₀.typeOf Γ x = some τx ∧ sub τx τ = true) using hd
  case subsume =>
    intro _ _ _ _ _ _ _ _ hsub ih x Φ₀ he hΦ
    obtain ⟨vt, τx, hx, hτ, hs⟩ := ih x Φ₀ he hΦ
    exact ⟨vt, τx, hx, hτ, sub_trans _ _ _ hs hsub⟩
  case ident =>
    intro _ _ _ _ _ hx _ hτ x Φ₀ he hΦ
    cases he; cases hΦ
    exact ⟨_, _, hx, hτ, sub_refl _⟩
  all_goals intros
  all_goals first
    | trivial
    | (rename_i he _; cases he; done)
    | (rename_i _ he _; cases he; done)

set_option maxHeartbeats 4000000 in
/-- A property of a variable is read from a type of the variable's current type's supertypes
that has it. -/
theorem HasType.member_ident_inv {Γ : Ctx} {Φ : Fl} {e : Expr} {τ : Ty} {t f : Fl}
    (hd : HasType Γ Φ e τ t f) : ∀ x name Φ₀, e = .member (.ident x) name → Φ = some Φ₀ →
      ∃ vt τx sx δ, Γ.lookup x = some vt ∧ Φ₀.typeOf Γ x = some τx ∧ sub τx sx = true ∧
        memberTy sx name = some δ := by
  has_type_rec (fun Γ Φ e _ _ _ _ => ∀ x name Φ₀, e = .member (.ident x) name → Φ = some Φ₀ →
    ∃ vt τx sx δ, Γ.lookup x = some vt ∧ Φ₀.typeOf Γ x = some τx ∧ sub τx sx = true ∧
      memberTy sx name = some δ) using hd
  case subsume => intro _ _ _ _ _ _ _ _ _ ih; exact ih
  case member =>
    intro _ _ _ _ _ _ _ _ ho hm _ x name Φ₀ he hΦ
    cases he; cases hΦ
    obtain ⟨vt, τx, hx, hτ, hs⟩ := ho.ident_type_inv x _ rfl rfl
    exact ⟨vt, τx, _, _, hx, hτ, hs, hm⟩
  all_goals intros
  all_goals first
    | trivial
    | (rename_i he _; cases he; done)
    | (rename_i _ he _; cases he; done)

end JS.Types
