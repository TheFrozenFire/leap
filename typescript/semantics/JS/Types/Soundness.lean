import JS.Types.Metatheory.World
import JS.Types.Metatheory.Numbers
import JS.Run

/-!
# Safety

The safety theorems of the typing layer, stated for every amount of fuel: a typed expression,
statement or call reaches no `unsupported` case and no ill-typed state. Its value has its type,
the flow facts hold afterwards, and the store typing only grows. Exceptions and running out of
fuel are allowed: typing proves neither the absence of explicit exceptions nor termination, nor
that a binding is never read in its temporal dead zone.

The statements assume what the typing context of a well-typed program provides: the functions
created in the code assign only variables the context records as assigned by closures, and a
declaration's bindings are declared in the record of its scope.

The outcome theorem does not distinguish an implicit TypeError from an explicit `throw`; proving
the absence of implicit errors needs an instrumented semantics that marks where errors arise.
-/

namespace JS.Types

/-- The variables that the functions created in code with summary `sm` assign are recorded as
assigned by closures. -/
def Ctx.Covers (Γ : Ctx) (sm : Summary) : Prop := ∀ y ∈ sm.innerAssigned, y ∈ Γ.closureWritten

/-- The names a statement declares in the current scope. -/
def _root_.JS.Stmt.declared : Stmt → List String
  | .decl _ decls => declNames decls
  | _ => []

/-- The names are declared in the record `env` itself. -/
def DeclaredIn (s : State) (env : EnvLoc) (xs : List String) : Prop :=
  ∃ e, s.env? env = some e ∧ ∀ x ∈ xs, (e.vars.lookup x).isSome = true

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
    Γ.Covers e.summary → StoreOK W s → LibraryOK W s → EnvMatches W s env Γ σ (some Φ) →
    ∀ k, ExprOutcome W env Γ σ τ Φt Φf (Φ.weaken Γ e.summary) ((evalExpr k env e).run s)

/-- Typed statements are safe, for every fuel. After a `throw`, the facts that hold anywhere in
the statement hold, except those about the names it declares. -/
def StatementSafety : Prop :=
  ∀ Γ σ Φ L st Φ' J W s env, HasStmt Γ (some Φ) L st Φ' J → σ.map (·.1) = Γ.tvars →
    Γ.Covers st.summary → DeclaredIn s env st.declared →
    StoreOK W s → LibraryOK W s → EnvMatches W s env Γ σ (some Φ) →
    ∀ k, StmtOutcome W env Γ σ Φ' J ((Φ.weaken Γ st.summary).forget st.declared)
      ((evalLabeled k env L st).run s)

/-- Every function value behaves as its type says: closures by their typing derivations,
built-ins by their contracts. -/
def CallSafety : Prop :=
  ∀ W s f F, StoreOK W s → LibraryOK W s → ValueHasType W f F → CallOK W f F

/-- The outcome of evaluating a module with the given export types: its exports are bound in the
module environment to values of their types, in a typed state whose library is intact. -/
def ModuleOutcome (m : Module) (sig : List (String × Ty)) : Except Abort EnvLoc × State → Prop
  | (.ok menv, s') => ∃ W, StoreOK W s' ∧ LibraryOK W s' ∧ ∀ e l t, (e, l) ∈ m.exports →
      (e, t) ∈ sig → ∃ b v, BindingAt s' menv l menv b ∧ b.value = some v ∧ ValueHasType W v t
  | (.error (.throw _), _) => True
  | (.error .outOfFuel, _) => True
  | (.error (.unsupported _), _) => False

/-- A typed module evaluates, from the initial realm, without reaching an unmodelled case, to
exports of their types; with `CallSafety`, calls of its exports with arguments of their
parameter types are safe. -/
def ModuleSafety : Prop :=
  ∀ m sig, HasModule m sig → ∀ k, ModuleOutcome m sig ((evalModule k m).run initialState)

/-! ## Proved lemmas -/

/-- Unreachable program points match no environment, so derivations from `dead` hold
vacuously. -/
theorem EnvMatches.not_none {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} :
    ¬ EnvMatches W s env Γ σ none := by
  simp [EnvMatches]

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
