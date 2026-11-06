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
open _root_.JS.JSString (ofString)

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

/-! ## What the discriminant's value says -/

/-- What evaluating a discriminant that is a variable, or a property of a variable, says about its
value: the variable's binding holds it, or holds an object from which it is read. -/
def Disc (Γ : Ctx) (s : State) (env : EnvLoc) : Expr → Value → Prop
  | .ident x, v => ∃ vt l b, Γ.lookup x = some vt ∧ BindingAt s env x l b ∧ b.value = some v
  | .member (.ident x) name, v => ∃ vt l b xv, Γ.lookup x = some vt ∧ BindingAt s env x l b ∧
      b.value = some xv ∧ ∀ loc o, xv = .object loc → s.obj? loc = some o → FieldRead s (.ofString name) o v
  | _, _ => True

/-- Reading a property a type has from a value of the type: a value read as a field, without a
change of state. -/
theorem member_read {W : StoreTy} {s : State} {σ : List (String × Ty)} {xv : Value} {sx δ : Ty}
    {name : String} {call : CallFn} (hs : StoreOK W s) (hv : ValueHasType W xv (sx.subst σ))
    (hm : memberTy sx name = some δ) :
    ∃ fv, run (getMember call xv (.string (ofString name))) s = (.ok fv, s) ∧
      ∀ loc o, xv = .object loc → s.obj? loc = some o → FieldRead s (.ofString name) o fv := by
  have arr : (∃ e ro, sx = .array e ro) ∨ (∃ ts ro, sx = .tuple ts ro) → name = "length" →
      ∃ fv, run (getMember call xv (.string (ofString name))) s = (.ok fv, s) ∧
        ∀ loc o, xv = .object loc → s.obj? loc = some o → FieldRead s (.ofString name) o fv := by
    intro hsx hn
    subst hn
    obtain ⟨loc, len, rfl, _, _, hfind⟩ := hv.array_length_finds hs hsx
    rw [show ofString "length" = lengthKey from rfl, run_getMember_object hs hfind, run_propertyValue_data]
    exact ⟨_, rfl, fun loc' o he ho => by cases he; exact (hfind.fieldRead ho).1 _ _ _ _ rfl⟩
  have str : (∃ str, xv = .string str) → name = "length" →
      ∃ fv, run (getMember call xv (.string (ofString name))) s = (.ok fv, s) ∧
        ∀ loc o, xv = .object loc → s.obj? loc = some o → FieldRead s (.ofString name) o fv := by
    rintro ⟨str, rfl⟩ rfl
    exact ⟨_, rfl, fun _ _ he => by cases he⟩
  have fields : sx.readField name = some δ →
      ∃ fv, run (getMember call xv (.string (ofString name))) s = (.ok fv, s) ∧
        ∀ loc o, xv = .object loc → s.obj? loc = some o → FieldRead s (.ofString name) o fv := by
    intro hrf
    obtain ⟨fv, hrun, _, hfr⟩ := record_field_value (call := call) hs hv hrf
    exact ⟨fv, hrun, hfr⟩
  cases sx with
  | array e ro =>
    simp only [memberTy, Option.ite_none_right_eq_some, beq_iff_eq] at hm
    exact arr (.inl ⟨e, ro, rfl⟩) hm.1
  | tuple ts ro =>
    simp only [memberTy, Option.ite_none_right_eq_some, beq_iff_eq] at hm
    exact arr (.inr ⟨ts, ro, rfl⟩) hm.1
  | string =>
    simp only [memberTy, Option.ite_none_right_eq_some, beq_iff_eq] at hm
    exact str (by rw [Ty.subst_string] at hv; exact hv) hm.1
  | lit l =>
    cases l with
    | str x =>
      simp only [memberTy, Option.ite_none_right_eq_some, beq_iff_eq] at hm
      exact str (by rw [Ty.subst_lit] at hv; exact ⟨_, hv⟩) hm.1
    | _ => exact fields (by simpa [memberTy] using hm)
  | _ => exact fields (by simpa [memberTy] using hm)

/-- A discriminant evaluates as `Disc` says. -/
theorem disc_eval {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s s' : State}
    {env : EnvLoc} {d : Expr} {δ : Ty} {t f : Fl} {v : Value} (ht : Typed W s env Γ σ Φ)
    (hd : HasType Γ (some Φ) d δ t f) (hr : run (evalExpr k env d) s = (.ok v, s')) : Disc Γ s' env d v := by
  have binding : ∀ {x vt}, Γ.lookup x = some vt → ∀ {β : Type} {g : Value → M β} {a : β} {s'' : State},
      run (getBinding env x >>= g) s = (.ok a, s'') →
      ∃ l b xv, BindingAt s env x l b ∧ b.value = some xv ∧ run (getBinding env x >>= g) s = run (g xv) s := by
    intro x vt hx β g a s'' hrun
    obtain ⟨l, b, bs, hb, _⟩ := ht.flow.vars x vt hx
    cases hv : b.value with
    | none =>
      rw [run_bind, run_getBinding_none ht.store hb hv, run_throwError] at hrun
      cases hrun
    | some xv =>
      exact ⟨l, b, xv, hb, hv, by rw [run_bind, Logic.run_getBinding (hb.lookupBinding ht.store) hv]⟩
  cases d with
  | ident x =>
    obtain ⟨vt, τx, hx, _, _⟩ := hd.ident_type_inv x Φ rfl rfl
    cases k with
    | zero => simp [evalExpr, run_throw] at hr
    | succ k =>
    rw [evalExpr_ident] at hr
    have hr' : run (getBinding env x >>= pure) s = (.ok v, s') := by simpa using hr
    obtain ⟨l, b, xv, hb, hv, heq⟩ := binding hx hr'
    rw [heq, run_pure] at hr'
    cases hr'
    exact ⟨vt, l, b, hx, hb, hv⟩
  | member o name =>
    cases o with
    | ident x =>
      obtain ⟨vt, τx, sx, δ', hx, hτ, hsub, hm⟩ := hd.member_ident_inv x name Φ rfl rfl
      cases k with
      | zero => simp [evalExpr, run_throw] at hr
      | succ k =>
      cases k with
      | zero => simp [evalExpr, run_throw] at hr
      | succ k =>
      rw [evalExpr_member, evalExpr_ident] at hr
      obtain ⟨l, b, xv, hb, hv, heq⟩ := binding hx hr
      rw [heq] at hr
      have hxv := ((show EnvMatches W s env Γ σ (some Φ) from ht.flow).current_value hx hτ hb hv).of_subtype
        (sub_subst σ _ _ hsub)
      obtain ⟨fv, hrun, hfr⟩ := member_read (call := callFunction (k + 1)) ht.store hxv hm
      rw [hrun] at hr
      cases hr
      exact ⟨vt, l, b, xv, hx, hb, hv, hfr⟩
    | _ => trivial
  | _ => trivial

/-! ## Narrowing by the tests -/

/-- A literal test's outcome holds of the discriminant. -/
theorem caseFlow_sound {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}
    {Φ : Flow} {d t : Expr} {v : Value} {u : Ty} {eq : Bool} (hs : StoreOK W s)
    (hf : EnvMatches W s env Γ σ (some Φ)) (hdisc : Disc Γ s env d v) (hl : litExprTy t = some u)
    (heq : isStrictlyEqual v (litValue t) = eq) : EnvMatches W s env Γ σ (caseFlow Γ Φ d u eq) := by
  obtain ⟨w, w', hw, hw', he⟩ := lit_eval hl
  have hwv : w = litValue t := by
    have h1 := hw 0 env s
    rw [run_literal hl] at h1
    cases h1; rfl
  subst hwv
  have htest : isStrictlyEqual v w' = eq := by rw [← he]; exact heq
  cases d with
  | ident x =>
    obtain ⟨vt, l, b, hx, hb, hv⟩ := hdisc
    simp only [caseFlow]
    split
    · exact hf.narrowEq hx (by assumption) hb hv hw' htest
    · exact hf
  | member o name =>
    cases o with
    | ident x =>
      obtain ⟨vt, l, b, xv, hx, hb, hv, hfr⟩ := hdisc
      simp only [caseFlow]
      split
      · exact hf.narrowField_test hs hx (by assumption) hb hv hw' hfr htest
      · exact hf
    | _ => exact hf
  | _ => exact hf

theorem clauseFlow_sound {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}
    {Φ : Flow} {d : Expr} {v : Value} {test : Option Expr} (hs : StoreOK W s)
    (hf : EnvMatches W s env Γ σ (some Φ)) (hdisc : Disc Γ s env d v)
    (hm : ∀ t, test = some t → isStrictlyEqual v (litValue t) = true) :
    EnvMatches W s env Γ σ (clauseFlow Γ Φ d test) := by
  cases test with
  | none => exact hf
  | some t =>
    simp only [clauseFlow]
    split
    · exact caseFlow_sound hs hf hdisc (by assumption) (hm t rfl)
    · exact hf

/-- When no test matches, every test's failure holds of the discriminant. -/
theorem noMatchFlow_sound {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}
    {d : Expr} {v : Value} (hs : StoreOK W s) (hdisc : Disc Γ s env d v) :
    ∀ (tests : List (Option Expr)) (Φ : Flow), EnvMatches W s env Γ σ (some Φ) →
      (∀ t, some t ∈ tests → isStrictlyEqual v (litValue t) = false) →
      EnvMatches W s env Γ σ (noMatchFlow Γ Φ d tests)
  | [], _, hf, _ => hf
  | none :: ts, Φ, hf, hts => by
    simp only [noMatchFlow]
    exact noMatchFlow_sound hs hdisc ts Φ hf (fun t ht => hts t (List.mem_cons_of_mem _ ht))
  | some t :: ts, Φ, hf, hts => by
    simp only [noMatchFlow]
    split
    · rename_i u hu
      have hc := caseFlow_sound hs hf hdisc hu (hts t List.mem_cons_self)
      obtain ⟨Φ', hΦ', hf'⟩ := hc.some_of
      rw [hΦ', Option.bind_some]
      exact noMatchFlow_sound hs hdisc ts Φ' hf' (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    · exact noMatchFlow_sound hs hdisc ts Φ hf (fun t ht => hts t (List.mem_cons_of_mem _ ht))

/-! ## Running the clauses -/

/-- Statements of the fragment that are not declarations. -/
def NoDecl (ss : List Stmt) : Prop := ∀ st ∈ ss, st.inFragment = true ∧ ∀ k ds, st ≠ .decl k ds

theorem HasCases.drop {Γ : Ctx} {Φd : Flow} {d : Expr} :
    ∀ {fall : Fl} {cases : List (Option Expr × List Stmt)} {Φ' : Fl} {J : Jumps},
      HasCases Γ Φd d fall cases Φ' J → ∀ i, ∃ fall' J', HasCases Γ Φd d fall' (cases.drop i) Φ' J' ∧ ∀ j ∈ J', j ∈ J
  | _, _, _, _, h, 0 => ⟨_, _, h, fun _ h => h⟩
  | _, [], _, _, h, _ + 1 => ⟨_, _, h, fun _ h => h⟩
  | _, _ :: _, _, _, h, i + 1 => by
    cases h with
    | cons _ hrest =>
      obtain ⟨fall', J', h', hJ⟩ := hrest.drop i
      exact ⟨fall', J', h', fun j hj => List.mem_append_right _ (hJ j hj)⟩

/-- The statements of a clause, then the following clauses, falling through: safe with each fuel
up to `k + 1`. -/
theorem safe_caseStmts {k : Nat} (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j) {Γ : Ctx}
    {σ : List (String × Ty)} {env : EnvLoc} {Φd : Flow} {d : Expr} :
    ∀ (n : Nat), n ≤ k + 1 → ∀ (cs : List (Option Expr × List Stmt)) (ss : List Stmt) {Ψ : Flow}
      {Φs Φ' : Fl} {J₁ J₂ : Jumps} {W : StoreTy} {s : State},
      NoDecl (ss ++ cs.flatMap (·.2)) → HasStmts Γ (some Ψ) ss Φs J₁ → HasCases Γ Φd d Φs cs Φ' J₂ →
      Γ.Covers (Stmt.summaries (ss ++ cs.flatMap (·.2))) → Typed W s env Γ σ Ψ →
      Out W s env (Stmt.summaries (ss ++ cs.flatMap (·.2))) [] (StmtR env Γ σ Φ' (J₁ ++ J₂))
        (run (evalStmts n env (ss ++ cs.flatMap (·.2))) s) := by
  intro n
  induction n with
  | zero => intros; simp only [evalStmts, run_throw]; trivial
  | succ n ih =>
  intro hn
  have consCase : ∀ (cs : List (Option Expr × List Stmt)) (st : Stmt) (ss : List Stmt) {Ψ : Flow}
      {Φs Φ' : Fl} {J₁ J₂ : Jumps} {W : StoreTy} {s : State},
      NoDecl (st :: ss ++ cs.flatMap (·.2)) → HasStmts Γ (some Ψ) (st :: ss) Φs J₁ →
      HasCases Γ Φd d Φs cs Φ' J₂ → Γ.Covers (Stmt.summaries (st :: ss ++ cs.flatMap (·.2))) →
      Typed W s env Γ σ Ψ →
      Out W s env (Stmt.summaries (st :: ss ++ cs.flatMap (·.2))) [] (StmtR env Γ σ Φ' (J₁ ++ J₂))
        (run (evalStmts (n + 1) env (st :: ss ++ cs.flatMap (·.2))) s) := by
    intro cs st ss Ψ Φs Φ' J₁ J₂ W s hnd hss hcs hc ht
    have hst := hnd st List.mem_cons_self
    cases hss with
    | decl _ _ _ => exact absurd rfl (hst.2 _ _)
    | cons hd₁ hrest =>
      rename_i Φ₁ Jst Jss
      rw [List.cons_append, summaries_cons] at hc ⊢
      rw [evalStmts_cons]
      have ho : Out W s env st.summary [] (StmtR env Γ σ Φ₁ Jst) (run (evalStmt n env st) s) := by
        cases n with
        | zero => simp only [evalStmt, run_throw]; trivial
        | succ m => rw [evalStmt_succ]; exact ihs m (by omega) hst.1 hd₁ hc.left ht
      refine Out.bind ht.store ht.env ho fun W₁ c s₁ hst₁ hR => ?_
      cases c with
      | normal =>
        obtain ⟨Φ₂, heq, hf⟩ := (show EnvMatches W₁ s₁ env Γ σ Φ₁ from hR).some_of
        rw [heq] at hrest
        exact (ih (by omega) cs ss (fun x hx => hnd x (List.mem_cons_of_mem _ hx)) hrest hcs hc.right
          (ht.next hst₁ hf)).mono (fun _ h => h) (fun h => h) (fun _ h => h)
          (fun _ _ _ _ hR' => hR'.mono (fun h => h)
            (fun j Ψ hm hf => ⟨Ψ, by rw [List.append_assoc]; exact List.mem_append_right _ hm, hf⟩) rfl)
      | brk l =>
        obtain ⟨Ψ, hm, hf⟩ := hR
        exact Out.pure hst₁.ok ⟨Ψ, List.mem_append_left _ (List.mem_append_left _ hm), hf⟩
      | cont l =>
        obtain ⟨Ψ, hm, hf⟩ := hR
        exact Out.pure hst₁.ok ⟨Ψ, List.mem_append_left _ (List.mem_append_left _ hm), hf⟩
      | ret v => exact Out.pure hst₁.ok hR
  intro cs
  induction cs with
  | nil =>
    intro ss Ψ Φs Φ' J₁ J₂ W s hnd hss hcs hc ht
    cases ss with
    | nil =>
      cases hss
      cases hcs
      simp only [List.flatMap_nil, List.append_nil, evalStmts]
      exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Ψ) from ht.flow)
    | cons st ss => exact consCase [] st ss hnd hss hcs hc ht
  | cons c cs ihc =>
    intro ss Ψ Φs Φ' J₁ J₂ W s hnd hss hcs hc ht
    cases ss with
    | cons st ss => exact consCase (c :: cs) st ss hnd hss hcs hc ht
    | nil =>
      cases hss
      cases hcs with
      | cons hbody hrest =>
      obtain ⟨Ψ', heq, hf⟩ := (EnvMatches.join_right _ (show EnvMatches W s env Γ σ (some Ψ) from ht.flow)
        ht.store).some_of
      rw [heq] at hbody
      have := ihc _ (by simpa [List.flatMap_cons] using hnd) hbody hrest (by simpa [List.flatMap_cons] using hc)
        (ht.next (Step.refl ht.store env {} []) hf)
      simpa [List.flatMap_cons] using this

end JS.Types
