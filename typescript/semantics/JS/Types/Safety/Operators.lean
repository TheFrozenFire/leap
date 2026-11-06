import JS.Types.Safety.Expr

/-!
# Operators

The operators typed code applies, on operands of their types: they run no code, change no state
and give values of the operator's result type.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure)

/-- Adding one to a natural Number gives a natural Number: the rounding of an integer between the
safe integers and the largest finite Number is an integer, and a finite one. -/
def NatSucc : Prop :=
  ∀ n m : Number, Number.isNatValued n = true → Number.equal m (.ofNat 1) = true →
    Number.isNatValued (Number.add n m) = true

section values

variable {W : StoreTy} {σ : List (String × Ty)} {v : Value}

theorem ValueHasType.number_of_sub {s : Ty} (hv : ValueHasType W v (s.subst σ))
    (h : sub s .number = true) : ∃ n, v = .number n := by
  have := hv.of_subtype (sub_subst σ _ _ h)
  rw [Ty.subst_number] at this
  exact this

theorem ValueHasType.string_of_sub {s : Ty} (hv : ValueHasType W v (s.subst σ))
    (h : sub s .string = true) : ∃ str, v = .string str := by
  have := hv.of_subtype (sub_subst σ _ _ h)
  rw [Ty.subst_string] at this
  exact this

theorem ValueHasType.nat_of_sub {s : Ty} (hv : ValueHasType W v (s.subst σ))
    (h : sub s .nat = true) : ∃ n, v = .number n ∧ Number.isNatValued n = true := by
  have := hv.of_subtype (sub_subst σ _ _ h)
  rw [Ty.subst_nat] at this
  exact this

theorem ValueHasType.one_of_sub {s : Ty} (hv : ValueHasType W v (s.subst σ))
    (h : sub s (.lit oneLit) = true) : ∃ m, v = .number m ∧ Number.equal m (.ofNat 1) = true := by
  have := hv.of_subtype (sub_subst σ _ _ h)
  rw [Ty.subst_lit] at this
  exact this

/-- A value of a primitive type: undefined, null, a Boolean, a Number or a String. -/
def PrimValue : Value → Prop
  | .undefined | .null | .bool _ | .number _ | .string _ => True
  | _ => False

theorem ValueHasType.prim_of_sub {s : Ty} (hv : ValueHasType W v (s.subst σ))
    (h : s.isPrimitive = true) : PrimValue v := by
  have := hv.of_subtype (sub_subst σ _ _ h)
  simp only [primitive, Ty.subst_union, List.map_cons, List.map_nil, Ty.subst_undefined,
    Ty.subst_null, Ty.subst_boolean, Ty.subst_number, Ty.subst_string] at this
  simp only [ValueHasType, AnyHasType] at this
  rcases this with rfl | rfl | ⟨b, rfl⟩ | ⟨n, rfl⟩ | ⟨str, rfl⟩ | h
  all_goals first | trivial | exact h.elim

end values

theorem run_toPrimitive_prim {call : CallFn} {v : Value} {hint : Hint} {s : State}
    (hv : PrimValue v) : run (toPrimitive call v hint) s = (.ok v, s) := by
  cases v <;> first | rfl | exact hv.elim

theorem run_primitiveToString {v : Value} {s : State} (hv : PrimValue v) :
    ∃ str, run (primitiveToString v) s = (.ok str, s) := by
  cases v <;> first | exact ⟨_, rfl⟩ | exact hv.elim

theorem run_toNumber_prim {call : CallFn} {v : Value} {s : State} (hv : PrimValue v) :
    ∃ n, run (toNumber call v) s = (.ok n, s) := by
  cases v <;> first | exact ⟨_, rfl⟩ | exact hv.elim

theorem run_add_string {call : CallFn} {x y : Value} {st : State} (px : PrimValue x)
    (py : PrimValue y) (h : (∃ a, x = .string a) ∨ (∃ b, y = .string b)) :
    ∃ str, run (binaryOp call .add x y) st = (.ok (.string str), st) := by
  rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · cases y <;> first | exact py.elim |
      simp [binaryOp, toPrimitive, primitiveToString]
  · cases x <;> first | exact px.elim |
      simp [binaryOp, toPrimitive, primitiveToString]

/-- A typed binary operator runs no code and gives a value of its result type. -/
theorem run_binaryOp {W : StoreTy} {σ : List (String × Ty)} {call : CallFn} {op : BinaryOp}
    {s t τ : Ty} {x y : Value} {st : State} (hnat : NatSucc) (hop : binopTy op s t = some τ)
    (hx : ValueHasType W x (s.subst σ)) (hy : ValueHasType W y (t.subst σ)) :
    ∃ v, run (binaryOp call op x y) st = (.ok v, st) ∧ ValueHasType W v (τ.subst σ) ∧
      v.Valid st := by
  cases op <;> simp only [binopTy, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at hop
  case add =>
    split at hop
    · rename_i h
      simp only [Bool.and_eq_true] at h
      cases hop
      obtain ⟨n, rfl, hn⟩ := hx.nat_of_sub h.1
      obtain ⟨m, rfl, hm⟩ := hy.one_of_sub h.2
      refine ⟨.number (n.add m), by simp [binaryOp, toPrimitive, toNumber], ?_, trivial⟩
      rw [Ty.subst_nat]
      exact ⟨_, rfl, hnat n m hn hm⟩
    · split at hop
      · rename_i _ h
        simp only [Bool.and_eq_true] at h
        cases hop
        obtain ⟨n, rfl⟩ := hx.number_of_sub h.1
        obtain ⟨m, rfl⟩ := hy.number_of_sub h.2
        exact ⟨.number (n.add m), by simp [binaryOp, toPrimitive, toNumber],
          by rw [Ty.subst_number]; exact ⟨_, rfl⟩, trivial⟩
      · split at hop
        · rename_i _ _ h
          cases hop
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨⟨hps, hpt⟩, hstr⟩ := h
          have px := hx.prim_of_sub hps
          have py := hy.prim_of_sub hpt
          have hone : (∃ a, x = .string a) ∨ (∃ b, y = .string b) := by
            rcases hstr with h | h
            · exact .inl (hx.string_of_sub h)
            · exact .inr (hy.string_of_sub h)
          obtain ⟨str, hr⟩ := run_add_string (call := call) (st := st) px py hone
          exact ⟨_, hr, by rw [Ty.subst_string]; exact ⟨_, rfl⟩, trivial⟩
        · cases hop
  case strictEq =>
    cases hop
    exact ⟨_, rfl, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, trivial⟩
  case strictNe =>
    cases hop
    exact ⟨_, rfl, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, trivial⟩
  case lt | gt | le | ge =>
    obtain ⟨h, rfl⟩ := hop
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨n, rfl⟩ := hx.number_of_sub h1
      obtain ⟨m, rfl⟩ := hy.number_of_sub h2
      exact ⟨_, rfl, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, trivial⟩
    · obtain ⟨n, rfl⟩ := hx.string_of_sub h1
      obtain ⟨m, rfl⟩ := hy.string_of_sub h2
      exact ⟨_, rfl, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, trivial⟩
  all_goals
    obtain ⟨h, rfl⟩ := hop
    simp only [Bool.and_eq_true] at h
    obtain ⟨n, rfl⟩ := hx.number_of_sub h.1
    obtain ⟨m, rfl⟩ := hy.number_of_sub h.2
    exact ⟨_, rfl, by rw [Ty.subst_number]; exact ⟨_, rfl⟩, trivial⟩

theorem Operators.evalExpr_binary {k : Nat} {env : EnvLoc} {op : BinaryOp} {a b : Expr}
    (hi : op ≠ .instanceof) (hn : op ≠ .in) :
    evalExpr (k + 1) env (.binary op a b) =
      (do let x ← evalExpr k env a; let y ← evalExpr k env b; binaryOp (callFunction k) op x y) := by
  cases op <;> first | (exact absurd rfl hi) | (exact absurd rfl hn) | simp only [evalExpr]

theorem binopTy_ne {op : BinaryOp} {s t τ : Ty} (h : binopTy op s t = some τ) :
    op ≠ .instanceof ∧ op ≠ .in := by
  constructor <;> rintro rfl <;> simp [binopTy] at h

theorem safe_binary {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy}
    {s : State} {env : EnvLoc} {P : Expr → Prop} (ih : ExprSafe P k) (hnat : NatSucc) {op : BinaryOp}
    {a b : Expr} (hPa : P a) (hPb : P b)
    {sa t τ : Ty} {at' af bt bf : Fl}
    (hda : HasType Γ (some Φ) a sa at' af) (hdb : HasType Γ (Fl.val at' af) b t bt bf)
    (hop : binopTy op sa t = some τ) (hc : Γ.Covers (Expr.binary op a b).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.binary op a b).summary [] (ExprR env Γ σ τ (Fl.val bt bf) (Fl.val bt bf))
      (run (evalExpr (k + 1) env (.binary op a b)) s) := by
  rw [Operators.evalExpr_binary (binopTy_ne hop).1 (binopTy_ne hop).2]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := b.summary) ht.store ht.env (ih hPa hda hc.left ht)
    (fun W₁ x s₁ hst ⟨_, hx, hf⟩ => ?_) (fun _ h => h) (fun h => h)
  obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
  rw [heq] at hdb
  refine Out.bind_into (sm₂ := {}) hst.ok (ht.next hst hf₁).env (ih hPb hdb hc.right (ht.next hst hf₁))
    (fun W₂ y s₂ hst₂ ⟨_, hy, hf₂⟩ => ?_) (by simp) (by simp)
  obtain ⟨v, hr, hv, hvv⟩ := run_binaryOp (call := callFunction k) (st := s₂) hnat hop
    (ValueHasType.mono hst₂.ext _ hx) hy
  rw [hr]
  exact ⟨W₂, Step.refl hst₂.ok env {} [], .of_val hvv hv (hf₂.val hst₂.ok)⟩

end JS.Types
