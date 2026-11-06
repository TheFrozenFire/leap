import JS.Types.Safety.Flow

/-!
# Expressions

The safety of typed expressions at each fuel, from that of their parts at one less: each rule of
`HasType` evaluates to a typed outcome.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- What a typed expression's result satisfies. -/
def ExprR (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) (τ : Ty) (Φt Φf : Fl) :
    StoreTy → Value → State → Prop :=
  fun W v s => v.Valid s ∧ ValueHasType W v (τ.subst σ) ∧
    EnvMatches W s env Γ σ (if toBoolean v then Φt else Φf)

/-- The hypotheses under which typed code is evaluated. -/
structure Typed (W : StoreTy) (s : State) (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty))
    (Φ : Flow) : Prop where
  tvars : σ.map (·.1) = Γ.tvars
  store : StoreOK W s
  library : LibraryOK W s
  flow : FlowOK W s env Γ σ Φ

theorem Typed.env {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : Typed W s env Γ σ Φ) : ∃ e, s.env? env = some e :=
  h.flow.this.elim fun _ hv => hv.1.exists_env

theorem Typed.next {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ Ψ : Flow}
    {sm : Summary} {inits : List String} (h : Typed W s env Γ σ Φ)
    (hst : Step W s W₁ s₁ env sm inits) (hf : FlowOK W₁ s₁ env Γ σ Ψ) : Typed W₁ s₁ env Γ σ Ψ :=
  ⟨h.tvars, hst.ok, h.library.step h.store hst, hf⟩

/-- Typed expressions are safe with fuel `k`. -/
def ExprSafe (k : Nat) : Prop :=
  ∀ {Γ σ Φ e τ Φt Φf W s env}, HasType Γ (some Φ) e τ Φt Φf → Γ.Covers e.summary →
    Typed W s env Γ σ Φ → Out W s env e.summary [] (ExprR env Γ σ τ Φt Φf) (run (evalExpr k env e) s)

theorem Ctx.Covers.left {Γ : Ctx} {a b : Summary} (h : Γ.Covers (a ++ b)) : Γ.Covers a :=
  fun y hy => h y (List.mem_append_left _ hy)

theorem Ctx.Covers.right {Γ : Ctx} {a b : Summary} (h : Γ.Covers (a ++ b)) : Γ.Covers b :=
  fun y hy => h y (List.mem_append_right _ hy)

/-- Outcomes along `bind`, into a summary that covers both parts'. -/
theorem Out.bind_into {α β : Type} {W : StoreTy} {s : State} {env : EnvLoc} {sm₁ sm₂ sm : Summary}
    {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop}
    {c : M α} {d : α → M β} (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e)
    (h₁ : Out W s env sm₁ [] R₁ (run c s))
    (h₂ : ∀ W₁ a s₁, Step W s W₁ s₁ env sm₁ [] → R₁ W₁ a s₁ →
      Out W₁ s₁ env sm₂ [] R (run (d a) s₁))
    (ha : ∀ x ∈ sm₁.assigned ++ sm₂.assigned, x ∈ sm.assigned)
    (hc : (sm₁.calls || sm₂.calls) = true → sm.calls = true) :
    Out W s env sm [] R (run (c >>= d) s) :=
  (Out.bind hs henv h₁ h₂).mono ha hc (fun _ h => h) (fun _ _ _ _ h => h)

/-- The value of an initialized binding refers to an existing object. -/
theorem BindingAt.valid {W : StoreTy} {s : State} {env l : EnvLoc} {x : String} {b : Binding}
    {v : Value} (hs : StoreOK W s) (h : BindingAt s env x l b) (hv : b.value = some v) : v.Valid s := by
  obtain ⟨_, e, he, hb⟩ := h
  exact (hs.cells.envs l e he).vars (x, b) (lookup_mem hb) v hv

theorem ThisIs.valid {W : StoreTy} {s : State} {env : EnvLoc} {v : Value} (hs : StoreOK W s)
    (h : ThisIs s env v) : v.Valid s := by
  induction h with
  | here he ht hv => exact ((hs.cells.envs _ _ he).this _ ht).1 _ hv
  | outer _ _ _ _ ih => exact ih

theorem expr_zero : ExprSafe 0 := by
  intro Γ σ Φ e τ Φt Φf W s env _ _ _
  simp only [evalExpr, run_throw]
  trivial

section cases

variable {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s : State}
  {env : EnvLoc}

theorem ExprR.of_flow {τ : Ty} {v : Value} (hv : v.Valid s) (hty : ValueHasType W v (τ.subst σ))
    (h : FlowOK W s env Γ σ Φ) : ExprR env Γ σ τ (some Φ) (some Φ) W v s :=
  ⟨hv, hty, by split <;> exact h⟩

theorem ExprR.of_val {τ : Ty} {v : Value} {t f : Fl} (hv : v.Valid s)
    (hty : ValueHasType W v (τ.subst σ)) (h : EnvMatches W s env Γ σ (Fl.val t f)) :
    ExprR env Γ σ τ (Fl.val t f) (Fl.val t f) W v s :=
  ⟨hv, hty, by split <;> exact h⟩

theorem safe_num {n : Number} {l : Lit} (hl : Lit.ofNumber? n = some l) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.num n).summary [] (ExprR env Γ σ (.lit l) (some Φ) (some Φ))
      (run (evalExpr (k + 1) env (.num n)) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_lit]; exact ValueHasType.ofNumber hl) ht.flow)

theorem safe_nan {n : Number} (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.num n).summary [] (ExprR env Γ σ .number (some Φ) (some Φ))
      (run (evalExpr (k + 1) env (.num n)) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_number]; exact ⟨n, rfl⟩) ht.flow)

theorem safe_str {str : JSString} (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.str str).summary [] (ExprR env Γ σ (.lit (.str str)) (some Φ) (some Φ))
      (run (evalExpr (k + 1) env (.str str)) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_lit]; rfl) ht.flow)

theorem safe_bool {b : Bool} (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.bool b).summary [] (ExprR env Γ σ (.lit (.bool b)) (some Φ) (some Φ))
      (run (evalExpr (k + 1) env (.bool b)) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_lit]; rfl) ht.flow)

theorem safe_null (ht : Typed W s env Γ σ Φ) :
    Out W s env Expr.null.summary [] (ExprR env Γ σ .null (some Φ) (some Φ))
      (run (evalExpr (k + 1) env .null) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_null]; rfl) ht.flow)

theorem safe_undefined (ht : Typed W s env Γ σ Φ) :
    Out W s env Expr.undefined.summary [] (ExprR env Γ σ .undefined (some Φ) (some Φ))
      (run (evalExpr (k + 1) env .undefined) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_undefined]; rfl) ht.flow)

theorem safe_ident {x : String} {vt : VarTy} {τ : Ty} (hx : Γ.lookup x = some vt)
    (hτ : Φ.typeOf Γ x = some τ) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.ident x).summary []
      (ExprR env Γ σ τ (Φ.refine x (τ.narrowTruthy true)) (Φ.refine x (τ.narrowTruthy false)))
      (run (evalExpr (k + 1) env (.ident x)) s) := by
  simp only [evalExpr]
  obtain ⟨l, b, bs, hb, _⟩ := ht.flow.vars x vt hx
  cases hv : b.value with
  | none =>
    rw [run_getBinding_none ht.store hb hv]
    exact Out.throwError ht.store ht.library _ _
  | some v =>
    rw [Logic.run_getBinding (hb.lookupBinding ht.store) hv]
    have hf : EnvMatches W s env Γ σ (some Φ) := ht.flow
    refine Out.pure ht.store ⟨hb.valid ht.store hv, hf.current_value hx hτ hb hv, ?_⟩
    cases htest : toBoolean v
    · exact hf.narrowTruthy hx hτ hb hv htest
    · exact hf.narrowTruthy hx hτ hb hv htest

theorem safe_this (ht : Typed W s env Γ σ Φ) :
    Out W s env Expr.this.summary [] (ExprR env Γ σ Γ.this (some Φ) (some Φ))
      (run (evalExpr (k + 1) env .this) s) := by
  simp only [evalExpr]
  obtain ⟨v, hv, hty⟩ := ht.flow.this
  rw [run_resolveThis ht.store hv]
  exact Out.pure ht.store (.of_flow (hv.valid ht.store) hty ht.flow)

end cases

end JS.Types
