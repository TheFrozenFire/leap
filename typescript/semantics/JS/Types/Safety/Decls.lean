import JS.Types.Safety.Stmt

/-!
# Declarations

`let` and `const` declarations of names: each initializer's value initializes the binding the
scope declared in its own record, after which the name's current type is the value's.
-/

namespace JS.Types

/-- The names are declared in the record `env` itself. -/
def DeclaredIn (s : State) (env : EnvLoc) (xs : List String) : Prop :=
  ∃ e, s.env? env = some e ∧ ∀ x ∈ xs, (e.vars.lookup x).isSome = true

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw writeBinding)

section

variable {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}

/-- The names are bound in `env`'s record, which `x` then resolves to. -/
theorem DeclaredIn.resolves {xs : List String} {x : String} (h : DeclaredIn s env xs)
    (hx : x ∈ xs) : Resolves s env x env := by
  obtain ⟨e, he, hd⟩ := h
  exact .here he (hd x hx)

theorem DeclaredIn.preserve {W : StoreTy} {s' : State} {xs : List String} (h : DeclaredIn s env xs)
    (hp : Preserves W s s') : DeclaredIn s' env xs := by
  obtain ⟨e, he, hd⟩ := h
  obtain ⟨e', he', _, _, _, hv, _⟩ := hp.envs env e he
  exact ⟨e', he', fun x hx => by rw [lookup_isSome_eq hv]; exact hd x hx⟩

theorem DeclaredIn.sub {xs ys : List String} (h : DeclaredIn s env xs) (hs : ∀ y ∈ ys, y ∈ xs) :
    DeclaredIn s env ys := by
  obtain ⟨e, he, hd⟩ := h
  exact ⟨e, he, fun y hy => hd y (hs y hy)⟩

/-- Initializing a declared name with a value of a subtype of its declared type. -/
theorem initializeBinding_out {x : String} {vt : VarTy} {v : Value} {τ : Ty}
    (ht : Typed W s env Γ σ Φ) (hx : Γ.lookup x = some vt) (hdecl : DeclaredIn s env [x])
    (hv : ValueHasType W v (τ.subst σ)) (hsub : sub τ vt.ty = true) (hvv : v.Valid s) :
    Out W s env {} [x] (fun W' _ s' => FlowOK W' s' env Γ σ (Φ.init x τ))
      (run (initializeBinding env x v) s) := by
  obtain ⟨l, b, bs, hb, hw, hm, _⟩ := ht.flow.vars x vt hx
  have hl : l = env := (hb.1.unique (hdecl.resolves (by simp))).symm ▸ rfl
  subst hl
  obtain ⟨_, e, he, hbe⟩ := hb
  rw [Logic.run_initializeBinding he hbe]
  have hp : Preserves W s (writeBinding s l e x { b with value := some v }) :=
    Preserves.write he hbe rfl rfl
  have hs' := ht.store.write he hbe hw hm (hv.of_subtype (sub_subst σ _ _ hsub)) hvv
  have ha : Assigns W s (writeBinding s l e x { b with value := some v }) l {} [x] := by
    intro l' bs' y t e₁ e₂ _ _ he₁ he₂
    rw [writeBinding_env?' he] at he₂
    split at he₂
    · rename_i hll
      subst hll
      cases Option.some.inj (he.symm.trans he₁)
      cases he₂
      rw [lookup_updateVars]
      split
      · rename_i hy; subst hy; exact .inr (.inr (.inr ⟨by simp, rfl⟩))
      · exact .inl rfl
    · rw [he₁] at he₂; cases he₂; exact .inl rfl
  refine ⟨W, ⟨WorldExtends.refl W, hs', hp, ha, fun _ _ h h' => (by rw [h] at h'; cases h'),
    fun _ _ h h' => (by rw [h] at h'; cases h'), id⟩, ?_⟩
  have hf := ht.flow.frame ht.store (WorldExtends.refl W) hs' hp ha
    (fun _ _ h h' => by rw [h] at h'; cases h')
  have hbind : BindingAt (writeBinding s l e x { b with value := some v }) l x l
      { b with value := some v } := by
    refine ⟨hp.resolves (hdecl.resolves (by simp)),
      { e with vars := Logic.updateVars e.vars x { b with value := some v } }, ?_, ?_⟩
    · rw [writeBinding_env?' he]; simp
    · rw [lookup_updateVars]; simp [hbe]
  refine hf.retype (fun i a hi => ?_) (fun y t' hy => ?_) ?_
  · simp only [Flow.init, Flow.assign, Flow.forget, Flow.weaken, Flow.capture, Bool.false_eq_true,
      ↓reduceIte] at hi ⊢
    obtain ⟨hi, hp'⟩ := List.mem_filter.mp hi
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hi, by simp⟩, ?_⟩
    simpa using hp'
  · simp only [Flow.init, Flow.assign] at hy
    rcases List.mem_cons.mp hy with he | hy
    · cases he; simp [hx]
    · exact ht.flow.types y t' (List.mem_filter.mp hy).1
  · intro y vt' l' b' v' t' hy hb' hv' ht'
    have hinit' : (Φ.init x τ).typeOf Γ = (Φ.assign x τ).typeOf Γ := rfl
    by_cases hyx : y = x
    · subst hyx
      rw [hinit', Flow.assign_typeOf_self] at ht'
      cases ht'
      obtain ⟨rfl, rfl⟩ := hb'.unique hbind
      cases hv'; exact hv
    · rw [hinit', Flow.assign_typeOf_other Γ Φ x y τ hyx] at ht'
      have ht'' : ((Φ.weaken Γ {}).forget [x]).typeOf Γ y = some t' := by
        rw [Flow.weaken_typeOf]
        simp [hyx, ht']
      exact EnvMatches.current_value (Φ := (Φ.weaken Γ {}).forget [x]) hf hy ht'' hb' hv'

theorem BindsPattern.ident_inv {Φ₀ : Flow} {x : String} {τ : Ty} {n : Nat} {Φ₁ : Fl}
    (h : BindsPattern Γ (some Φ₀) (.ident x) τ n Φ₁) :
    ∃ vt, Γ.lookup x = some vt ∧ sub τ vt.ty = true ∧ Φ₁ = some (Φ₀.init x τ) := by
  cases h with
  | ident hx hsub _ => exact ⟨_, hx, hsub, rfl⟩

theorem bindPattern_ident {k : Nat} {x : String} {v : Value} :
    bindPattern (k + 1) env .init (.ident x) v = initializeBinding env x v := by
  simp only [bindPattern]

/-- A declaration of the first-order fragment: a name, with a first-order initializer. -/
def DeclFO (d : Pattern × Option Expr) : Prop :=
  ∃ x, d.1 = .ident x ∧ ∀ e, d.2 = some e → e.inFragment = true ∧ e.unnamed = true

theorem declSummaries_cons (p : Pattern) (e : Option Expr) (ds : List (Pattern × Option Expr)) :
    Stmt.declSummaries ((p, e) :: ds) = p.summary ++ Expr.optSummary e ++ Stmt.declSummaries ds := by
  simp only [Stmt.declSummaries]

/-- `let` and `const` declarations of the fragment evaluate to typed outcomes. -/
theorem safe_decls {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) {kind : DeclKind}
    (hk : kind ≠ .var) :
    ∀ {ds : List (Pattern × Option Expr)} {n : Nat} {Φ : Flow} {Φ' : Fl} {W : StoreTy} {s : State},
    n ≤ k + 1 → (∀ d ∈ ds, DeclFO d) → HasDecls Γ (some Φ) kind ds Φ' →
    Γ.Covers (Stmt.declSummaries ds) → DeclaredIn s env (declNames ds) → Typed W s env Γ σ Φ →
    Out W s env (Stmt.declSummaries ds) (declNames ds) (fun W' _ s' => EnvMatches W' s' env Γ σ Φ')
      (run (evalDecls n env kind ds) s)
  | [], n, Φ, Φ', W, s, _, _, hd, _, _, ht => by
    cases hd
    cases n with
    | zero => simp only [evalDecls, run_throw]; trivial
    | succ n => simp only [evalDecls]; exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Φ) from ht.flow)
  | (p, init) :: ds, n, Φ, Φ', W, s, hn, hfo, hd, hc, hdecl, ht => by
    obtain ⟨x, hp, he⟩ := hfo (p, init) (by simp)
    dsimp only at hp he
    subst hp
    have hrest : ∀ d ∈ ds, DeclFO d := fun d hd => hfo d (by simp [hd])
    have hnames : declNames ((.ident x, init) :: ds) = x :: declNames ds := by
      simp [declNames, Pattern.listNames, Pattern.names]
    rw [hnames] at hdecl ⊢
    rw [declSummaries_cons] at hc ⊢
    cases n with
    | zero => simp only [evalDecls, run_throw]; trivial
    | succ n =>
      have hmode : (if kind = .var then BindMode.assign else .init) = .init := by simp [hk]
      have initThen : ∀ {W₁ : StoreTy} {s₁ : State} {v : Value} {τ : Ty} {vt : VarTy} {Ψ : Flow}
          {Φ₁ : Fl}, Typed W₁ s₁ env Γ σ Ψ → Γ.lookup x = some vt → ValueHasType W₁ v (τ.subst σ) →
          sub τ vt.ty = true → v.Valid s₁ → Φ₁ = some (Ψ.init x τ) → HasDecls Γ Φ₁ kind ds Φ' →
          DeclaredIn s₁ env (x :: declNames ds) →
          Out W₁ s₁ env ({} ++ Stmt.declSummaries ds) (x :: declNames ds)
            (fun W' _ s' => EnvMatches W' s' env Γ σ Φ')
            (run (initializeBinding env x v >>= fun _ => evalDecls n env kind ds) s₁) := by
        intro W₁ s₁ v τ vt Ψ Φ₁ ht₁ hx hv hsub hvv hΦ₁ hds hdecl₁
        refine Out.bind ht₁.store ht₁.env
          ((initializeBinding_out ht₁ hx (hdecl₁.sub (by simp)) hv hsub hvv).mono (fun _ h => h)
            (fun h => h) (fun _ h => by simp_all) (fun _ _ _ _ h => h))
          (fun W₂ _ s₂ hst₂ hf₂ => ?_)
        rw [hΦ₁] at hds
        exact (safe_decls ihe hk (by omega) hrest hds hc.right
          ((hdecl₁.preserve hst₂.preserves).sub fun _ h => List.mem_cons_of_mem _ h)
          (ht₁.next hst₂ hf₂)).mono
          (fun _ h => h) (fun h => h) (fun _ h => by simp [h]) (fun _ _ _ _ h => h)
      cases hd with
      | init hde hb hds =>
        rename_i e sv t f Φ₁
        cases n with
        | zero =>
          simp only [evalDecls, hmode, evalNamed]
          simp only [run_bind, run_throw]; trivial
        | succ n =>
          have hfoe : e.inFragment = true := (he e rfl).1
          simp only [evalDecls, hmode, Pattern.name, evalNamed_unnamed (he e rfl).2,
            bindPattern_ident]
          have ihn : ExprSafe FragmentExpr n := ihe n (by omega)
          have hce : Γ.Covers e.summary := by simpa [Expr.optSummary] using hc.left.right
          refine (Out.bind (sm₂ := {} ++ Stmt.declSummaries ds) ht.store ht.env
            ((ihn hfoe hde hce ht).mono (fun _ h => h) (fun h => h) (fun _ h => by simp at h)
              (fun _ _ _ _ h => h)) (fun W₁ v s₁ hst ⟨hvv, hty, hf⟩ => ?_)).mono ?_ ?_
            (fun _ h => h) (fun _ _ _ _ h => h)
          · obtain ⟨Φv, heq, hfv⟩ := (hf.val hst.ok).some_of
            rw [heq] at hb
            obtain ⟨vt, hx, hsub, hΦ₁⟩ := hb.ident_inv
            exact initThen (ht.next hst hfv) hx hty hsub hvv hΦ₁ hds (hdecl.preserve hst.preserves)
          · intro y hy
            simp only [Summary.append_assigned, List.mem_append, Expr.optSummary] at hy ⊢
            simp only [Pattern.summary] at hy ⊢
            rcases hy with hy | hy | hy <;> simp_all
          · intro h
            simp only [Summary.append_calls, Bool.or_eq_true, Expr.optSummary] at h ⊢
            simp only [Pattern.summary] at h ⊢
            simp_all
      | uninit hb hds =>
        cases n with
        | zero =>
          simp only [evalDecls, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, bindPattern]
          simp only [run_bind, run_throw]; trivial
        | succ n =>
          simp only [evalDecls, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, bindPattern_ident]
          obtain ⟨vt, hx, hsub, hΦ₁⟩ := hb.ident_inv
          refine (initThen (v := .undefined) ht hx (by rw [Ty.subst_undefined]; rfl) hsub trivial hΦ₁
            hds hdecl).mono ?_ ?_ (fun _ h => h) (fun _ _ _ _ h => h)
          · intro y hy
            simp only [Summary.append_assigned, List.mem_append, Expr.optSummary] at hy ⊢
            simp_all
          · intro h
            simp only [Summary.append_calls, Bool.or_eq_true, Expr.optSummary] at h ⊢
            simp_all

end

end JS.Types
