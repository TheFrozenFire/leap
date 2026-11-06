import JS.Types.Semantics
import JS.Run

/-!
# Safety

The safety theorems of the typing layer, stated for every amount of fuel: a typed expression,
statement or call reaches no `unsupported` case and no ill-typed state. Its value has its type,
the flow facts hold afterwards, and the store typing only grows. Exceptions and running out of
fuel are allowed: typing proves neither the absence of explicit exceptions nor termination.

`ExpressionSafety`, `StatementSafety`, `CallSafety` and `ModuleSafety` are the statements; their
proofs are the next targets, by simultaneous induction on fuel with the primitive specifications.
The lemmas below are the parts proved so far.

The outcome theorem does not distinguish an implicit TypeError from an explicit `throw`; proving
the absence of implicit errors needs an instrumented semantics that marks where errors arise.
-/

namespace JS.Types

/-- The outcome of evaluating an expression of type `τ` whose truthy and falsy results establish
`Φt` and `Φf`; after a `throw`, the facts `Φx` that hold anywhere in the expression. -/
def ExprOutcome (W : StoreTy) (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) (τ : Ty)
    (Φt Φf : Fl) (Φx : Flow) : Except Abort Value × State → Prop
  | (.ok v, s') => ∃ W', W ≼ W' ∧ StoreOK W' s' ∧ ValueHasType W' v (τ.subst σ) ∧
      EnvMatches W' s' env Γ σ (if toBoolean v then Φt else Φf)
  | (.error (.throw _), s') => ∃ W', W ≼ W' ∧ StoreOK W' s' ∧ EnvMatches W' s' env Γ σ (some Φx)
  | (.error .outOfFuel, _) => True
  | (.error (.unsupported _), _) => False

/-- The outcome of a statement: normal completion establishes `Φ'`, a `break` or `continue`
the facts recorded for it in `J`, a `return` gives a value of the result type. -/
def StmtOutcome (W : StoreTy) (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) (Φ' : Fl)
    (J : Jumps) (Φx : Flow) : Except Abort Completion × State → Prop
  | (.ok .normal, s') => ∃ W', W ≼ W' ∧ StoreOK W' s' ∧ EnvMatches W' s' env Γ σ Φ'
  | (.ok (.brk l), s') => ∃ W' Ψ, W ≼ W' ∧ StoreOK W' s' ∧ ((true, l), Ψ) ∈ J ∧
      EnvMatches W' s' env Γ σ (some Ψ)
  | (.ok (.cont l), s') => ∃ W' Ψ, W ≼ W' ∧ StoreOK W' s' ∧ ((false, l), Ψ) ∈ J ∧
      EnvMatches W' s' env Γ σ (some Ψ)
  | (.ok (.ret v), s') => ∃ W', W ≼ W' ∧ StoreOK W' s' ∧ ValueHasType W' v (Γ.ret.subst σ)
  | (.error (.throw _), s') => ∃ W', W ≼ W' ∧ StoreOK W' s' ∧ EnvMatches W' s' env Γ σ (some Φx)
  | (.error .outOfFuel, _) => True
  | (.error (.unsupported _), _) => False

/-- Typed expressions are safe, for every fuel. -/
def ExpressionSafety : Prop :=
  ∀ Γ σ Φ e τ Φt Φf W s env, HasType Γ (some Φ) e τ Φt Φf → σ.map (·.1) = Γ.tvars →
    StoreOK W s → LibraryOK W s → EnvMatches W s env Γ σ (some Φ) →
    ∀ k, ExprOutcome W env Γ σ τ Φt Φf (Φ.weaken Γ e.summary) ((evalExpr k env e).run s)

/-- Typed statements are safe, for every fuel. -/
def StatementSafety : Prop :=
  ∀ Γ σ Φ L st Φ' J W s env, HasStmt Γ (some Φ) L st Φ' J → σ.map (·.1) = Γ.tvars →
    StoreOK W s → LibraryOK W s → EnvMatches W s env Γ σ (some Φ) →
    ∀ k, StmtOutcome W env Γ σ Φ' J (Φ.weaken Γ st.summary) ((evalLabeled k env L st).run s)

/-- Every function value behaves as its type says: closures by their typing derivations,
built-ins by their contracts. -/
def CallSafety : Prop :=
  ∀ W s f F, StoreOK W s → LibraryOK W s → ValueHasType W f F → CallOK W f F

/-- The empty store typing, for primitive arguments. -/
def StoreTy.empty : StoreTy := ⟨fun _ => none, fun _ => none⟩

/-- A typed module's exports, called with primitive arguments of their parameter types, never
reach an unmodelled case, and return values of their result types. -/
def ModuleSafety : Prop :=
  ∀ m sig, HasModule m sig → ∀ e recv ps rest res, (e, .fn [] recv ps rest res) ∈ sig →
    ∀ args, (∀ v ∈ args, isPrimitive v = true) → ArgsHaveTypes .empty args ps rest →
    ValueHasType .empty .undefined recv → ∀ k,
      (∀ what, (runExport k m e args).1 ≠ .unsupported what) ∧
      (∀ v, (runExport k m e args).1 = .value v → ∃ W, ValueHasType W v res)

/-! ## Proved lemmas -/

theorem WorldExtends.refl (W : StoreTy) : W ≼ W :=
  ⟨fun _ _ h => h, fun _ bs h => ⟨bs, h, fun _ hb => hb⟩⟩

theorem WorldExtends.trans {W₁ W₂ W₃ : StoreTy} (h₁ : W₁ ≼ W₂) (h₂ : W₂ ≼ W₃) : W₁ ≼ W₃ := by
  refine ⟨fun l d h => h₂.1 l d (h₁.1 l d h), fun l bs h => ?_⟩
  obtain ⟨bs₂, h₂', hsub₂⟩ := h₁.2 l bs h
  obtain ⟨bs₃, h₃, hsub₃⟩ := h₂.2 l bs₂ h₂'
  exact ⟨bs₃, h₃, fun b hb => hsub₃ b (hsub₂ b hb)⟩

mutual

/-- Value typing is stable under store typing extension: allocation does not change the types
of existing values. -/
theorem ValueHasType.mono {W W' : StoreTy} (hw : W ≼ W') {v : Value} :
    (t : Ty) → ValueHasType W v t → ValueHasType W' v t
  | .never, h | .var _, h => by simp [ValueHasType] at h
  | .unknown, _ => by simp [ValueHasType]
  | .undefined, h | .null, h | .boolean, h | .number, h | .nat, h | .string, h => by
    simpa [ValueHasType] using h
  | .lit (.bool _), h | .lit (.num _), h | .lit (.str _), h => by simpa [ValueHasType] using h
  | .union ms, h => by
    simp only [ValueHasType] at h ⊢
    exact AnyHasType.mono hw ms h
  | .array .., h | .tuple .., h | .object _, h | .fn .., h => by
    simp only [ValueHasType] at h ⊢
    obtain ⟨l, d, hv, hd, hs⟩ := h
    exact ⟨l, d, hv, hw.1 l d hd, hs⟩

theorem AnyHasType.mono {W W' : StoreTy} (hw : W ≼ W') {v : Value} :
    (ts : List Ty) → AnyHasType W v ts → AnyHasType W' v ts
  | [], h => by simp [AnyHasType] at h
  | t :: ts, h => by
    simp only [AnyHasType] at h ⊢
    rcases h with h | h
    · exact Or.inl (ValueHasType.mono hw t h)
    · exact Or.inr (AnyHasType.mono hw ts h)

end

theorem ArgsHaveTypes.mono {W W' : StoreTy} (hw : W ≼ W') :
    (args : List Value) → (ps : List Ty) → (rest : Option Ty) →
    ArgsHaveTypes W args ps rest → ArgsHaveTypes W' args ps rest
  | [], ps, _, h => by
    simp only [ArgsHaveTypes] at h ⊢
    exact fun p hp => ValueHasType.mono hw p (h p hp)
  | v :: vs, p :: ps, rest, h => by
    simp only [ArgsHaveTypes] at h ⊢
    exact ⟨ValueHasType.mono hw p h.1, ArgsHaveTypes.mono hw vs ps rest h.2⟩
  | v :: vs, [], some r, h => by
    simp only [ArgsHaveTypes] at h ⊢
    exact ⟨ValueHasType.mono hw r h.1, ArgsHaveTypes.mono hw vs [] (some r) h.2⟩
  | _ :: vs, [], none, h => by
    simp only [ArgsHaveTypes] at h ⊢
    exact ArgsHaveTypes.mono hw vs [] none h

/-- Unreachable program points match no environment, so derivations from `dead` hold
vacuously. -/
theorem EnvMatches.not_none {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} :
    ¬ EnvMatches W s env Γ σ none := by
  simp [EnvMatches]

theorem _root_.JS.Number.equal_self {x : Number} (hx : x.isNaN = false) : Number.equal x x = true := by
  unfold Number.equal
  simp only [hx, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all

theorem _root_.JS.Number.eq_zero_of_isZero {x : Number} (h : x.isZero = true) :
    x = .posZero ∨ x = .negZero := by
  have hm : x.bits.toNat % 2^63 = 0 := by
    simpa [Number.isZero, Number.magnitude] using h
  have hb := x.bits.toFin.isLt
  change x.bits.toNat < 2^64 at hb
  have : x.bits.toNat = 0 ∨ x.bits.toNat = 2^63 := by omega
  rcases this with h0 | h1
  · left; cases x; congr 1; exact UInt64.toNat_inj.mp h0
  · right; cases x; congr 1; exact UInt64.toNat_inj.mp h1

theorem _root_.JS.Number.equal_posZero_of_isZero {x : Number} (h : x.isZero = true) :
    Number.equal x .posZero = true := by
  rcases Number.eq_zero_of_isZero h with rfl | rfl <;>
    simp [Number.equal, Number.toRat?_posZero, Number.toRat?_negZero] <;> decide

/-- A Number has the literal type its literal gets. -/
theorem ValueHasType.ofNumber {W : StoreTy} {n : Number} {l : Lit} (h : Lit.ofNumber? n = some l) :
    ValueHasType W (.number n) (.lit l) := by
  unfold Lit.ofNumber? at h
  by_cases hn : n.isNaN = true
  · simp [hn] at h
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
    have hn' : n.isNaN = false := by simpa using hn
    by_cases hz : n.isZero = true
    · simp only [hz, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨n, rfl, Number.equal_posZero_of_isZero hz⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨n, rfl, Number.equal_self hn'⟩

/-- Literals are safe: they evaluate without effects to values of their literal types. -/
theorem num_safety {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow} {Φx : Flow}
    {n : Number} {l : Lit} (hl : Lit.ofNumber? n = some l) (hs : StoreOK W s)
    (he : EnvMatches W s env Γ σ (some Φ)) (k : Nat) :
    ExprOutcome W env Γ σ (.lit l) (some Φ) (some Φ) Φx ((evalExpr k env (.num n)).run s) := by
  cases k with
  | zero => exact trivial
  | succ k =>
    simp only [evalExpr]
    refine ⟨W, .refl W, hs, ?_, by split <;> exact he⟩
    simpa [Ty.subst] using ValueHasType.ofNumber hl

theorem str_safety {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow} {Φx : Flow}
    {str : JSString} (hs : StoreOK W s) (he : EnvMatches W s env Γ σ (some Φ)) (k : Nat) :
    ExprOutcome W env Γ σ (.lit (.str str)) (some Φ) (some Φ) Φx ((evalExpr k env (.str str)).run s) := by
  cases k with
  | zero => exact trivial
  | succ k =>
    simp only [evalExpr]
    exact ⟨W, .refl W, hs, by simp [Ty.subst, ValueHasType], by split <;> exact he⟩

theorem bool_safety {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow} {Φx : Flow}
    {b : Bool} (hs : StoreOK W s) (he : EnvMatches W s env Γ σ (some Φ)) (k : Nat) :
    ExprOutcome W env Γ σ (.lit (.bool b)) (some Φ) (some Φ) Φx ((evalExpr k env (.bool b)).run s) := by
  cases k with
  | zero => exact trivial
  | succ k =>
    simp only [evalExpr]
    exact ⟨W, .refl W, hs, by simp [Ty.subst, ValueHasType], by split <;> exact he⟩

theorem null_safety {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow} {Φx : Flow}
    (hs : StoreOK W s) (he : EnvMatches W s env Γ σ (some Φ)) (k : Nat) :
    ExprOutcome W env Γ σ .null (some Φ) (some Φ) Φx ((evalExpr k env .null).run s) := by
  cases k with
  | zero => exact trivial
  | succ k =>
    simp only [evalExpr]
    exact ⟨W, .refl W, hs, by simp [Ty.subst, ValueHasType], by split <;> exact he⟩

theorem undefined_safety {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow} {Φx : Flow}
    (hs : StoreOK W s) (he : EnvMatches W s env Γ σ (some Φ)) (k : Nat) :
    ExprOutcome W env Γ σ .undefined (some Φ) (some Φ) Φx ((evalExpr k env .undefined).run s) := by
  cases k with
  | zero => exact trivial
  | succ k =>
    simp only [evalExpr]
    exact ⟨W, .refl W, hs, by simp [Ty.subst, ValueHasType], by split <;> exact he⟩

end JS.Types
