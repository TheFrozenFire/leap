import Proof.Spec.BlockRuleClosed

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local Checking Opens FullTelescope LocalSupport mentionsLocal bindLambda bindPi apps
  arguments)

/-! ## Readable, closed syntax over given locals -/

/-- An expression reads in `env`, has no loose bound variables and mentions only the locals `A`. -/
def Good (env : Env) (A : List Nat) (e : ConLeche.Expr) : Prop :=
  Readable env e ∧ e.looseBVarsBounded 0 = true ∧ ∀ y, mentionsLocal y e = true → y ∈ A

/-- Each local's type is good over `A` and the locals before it. -/
def GoodTele (env : Env) (A : List Nat) (xs : List Local) : Prop :=
  ∀ i x, xs[i]? = some x → Good env (A ++ (xs.take i).map Local.id) x.type

variable {E : Env}

theorem Good.mono {A A' : List Nat} {e : ConLeche.Expr} (h : Good E A e) (hA : ∀ y ∈ A, y ∈ A') :
    Good E A' e :=
  ⟨h.1, h.2.1, fun y hy => hA y (h.2.2 y hy)⟩

theorem GoodTele.mono {A A' : List Nat} {xs : List Local} (h : GoodTele E A xs) (hA : ∀ y ∈ A, y ∈ A') :
    GoodTele E A' xs := fun i x hx =>
  (h i x hx).mono fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ (hA y hy)
    · exact List.mem_append_right _ hy

theorem good_app {A : List Nat} {f a : ConLeche.Expr} (hf : Good E A f) (ha : Good E A a) :
    Good E A (.app f a) := by
  refine ⟨⟨hf.1, ha.1⟩, ?_, fun y hy => ?_⟩
  · simp [ConLeche.Expr.looseBVarsBounded, hf.2.1, ha.2.1]
  · simp only [mentionsLocal, Bool.or_eq_true] at hy
    exact hy.elim (hf.2.2 y) (ha.2.2 y)

theorem good_apps {A : List Nat} : ∀ (args : List ConLeche.Expr) {f : ConLeche.Expr}, Good E A f →
    (∀ a ∈ args, Good E A a) → Good E A (apps f args)
  | [], _, hf, _ => hf
  | a :: args, f, hf, has => good_apps args (f := .app f a) (good_app hf (has a (List.mem_cons_self ..)))
      fun b hb => has b (List.mem_cons_of_mem _ hb)

theorem good_apps_inv {A : List Nat} : ∀ (args : List ConLeche.Expr) {f : ConLeche.Expr},
    Good E A (apps f args) → Good E A f ∧ ∀ a ∈ args, Good E A a := by
  intro args f h
  obtain ⟨hr, hb, hm⟩ := h
  have hr' := readable_apps args f hr
  have hb' := looseBVarsBounded_apps args f hb
  refine ⟨⟨hr'.1, hb'.1, fun y hy => hm y ?_⟩, fun a ha => ⟨hr'.2 a ha, hb'.2 a ha, fun y hy => hm y ?_⟩⟩
  · by_contra hn
    have := (mentionsLocal_apps (i := y) args f (by simpa using hn)).1
    simp_all
  · by_contra hn
    have := (mentionsLocal_apps (i := y) args f (by simpa using hn)).2 a ha
    simp_all

theorem good_fvar {A : List Nat} {x : Local} (h : x.id ∈ A) : Good E A x.expr := by
  refine ⟨trivial, rfl, fun y hy => ?_⟩
  have : y = x.id := by simpa [Local.expr, mentionsLocal] using hy
  exact this ▸ h

theorem good_const {A : List Nat} {n : Name} {us : List Level} (h : Readable E (.const n us)) :
    Good E A (.const n us) :=
  ⟨h, rfl, fun y hy => by simp [mentionsLocal] at hy⟩

theorem good_sort {A : List Nat} {u : Level} : Good E A (.sort u) :=
  ⟨trivial, rfl, fun y hy => by simp [mentionsLocal] at hy⟩

theorem readable_abstract1 {x : Nat} :
    ∀ (e : ConLeche.Expr) (k : Nat), Readable E e → Readable E (e.abstract1 x k) := by
  intro e
  induction e with
  | fvar i t _ => intro k _; simp only [ConLeche.Expr.abstract1]; split <;> trivial
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    intro k h; exact ⟨iha _ h.1, ihb _ h.2⟩
  | letE a v b iha ihv ihb => intro k h; exact ⟨iha _ h.1, ihv _ h.2.1, ihb _ h.2.2⟩
  | proj n j a ih => intro k h; exact ⟨ih k h.1, h.2⟩
  | bvar | sort | const | lit => intro k h; exact h

theorem mentionsLocal_abstract1_self {x : Nat} :
    ∀ (e : ConLeche.Expr) (k : Nat), mentionsLocal x (e.abstract1 x k) = false := by
  intro e
  induction e with
  | fvar i t _ =>
    intro k
    simp only [ConLeche.Expr.abstract1]
    split
    · rfl
    · next h => simp [mentionsLocal]; exact fun he => h he.symm
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    intro k; simp [ConLeche.Expr.abstract1, mentionsLocal, iha, ihb]
  | letE a v b iha ihv ihb => intro k; simp [ConLeche.Expr.abstract1, mentionsLocal, iha, ihv, ihb]
  | proj n j a ih => intro k; exact ih k
  | bvar | sort | const | lit => intro k; rfl

theorem good_binder {A : List Nat} {x : Local} {body : ConLeche.Expr} (hx : Good E A x.type)
    (hb : Good E (A ++ [x.id]) body) (mk : ConLeche.Expr → ConLeche.Expr → ConLeche.Expr)
    (hr : ∀ a c, Readable E (mk a c) ↔ Readable E a ∧ Readable E c)
    (hl : ∀ a c, (mk a c).looseBVarsBounded 0 = (a.looseBVarsBounded 0 && c.looseBVarsBounded 1))
    (hm : ∀ y a c, mentionsLocal y (mk a c) = (mentionsLocal y a || mentionsLocal y c)) :
    Good E A (mk x.type (body.abstract1 x.id 0)) := by
  refine ⟨(hr _ _).mpr ⟨hx.1, readable_abstract1 _ _ hb.1⟩, ?_, fun y hy => ?_⟩
  · rw [hl]; simp [hx.2.1, looseBVarsBounded_abstract1 _ _ hb.2.1]
  · rw [hm, Bool.or_eq_true] at hy
    rcases hy with hy | hy
    · exact hx.2.2 y hy
    · have hne : y ≠ x.id := fun he => by rw [he, mentionsLocal_abstract1_self] at hy; exact absurd hy (by simp)
      rcases List.mem_append.mp (hb.2.2 y (mentionsLocal_abstract1 _ _ hy)) with h | h
      · exact h
      · exact absurd (List.mem_singleton.mp h) hne

theorem good_bindPi {A : List Nat} : ∀ (xs : List Local) (body : ConLeche.Expr), GoodTele E A xs →
    Good E (A ++ xs.map Local.id) body → Good E A (bindPi xs body)
  | [], body, _, hb => by simpa [bindPi] using hb
  | x :: xs, body, ht, hb => by
    have hx : Good E A x.type := by simpa using ht 0 x rfl
    have ht' : GoodTele E (A ++ [x.id]) xs := fun i y hy => by simpa using ht (i + 1) y hy
    have hrest := good_bindPi xs body ht' (by simpa using hb)
    exact good_binder hx hrest ConLeche.Expr.forallE (fun _ _ => Iff.rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl)

theorem good_bindLambda {A : List Nat} : ∀ (xs : List Local) (body : ConLeche.Expr), GoodTele E A xs →
    Good E (A ++ xs.map Local.id) body → Good E A (bindLambda xs body)
  | [], body, _, hb => by simpa [bindLambda] using hb
  | x :: xs, body, ht, hb => by
    have hx : Good E A x.type := by simpa using ht 0 x rfl
    have ht' : GoodTele E (A ++ [x.id]) xs := fun i y hy => by simpa using ht (i + 1) y hy
    have hrest := good_bindLambda xs body ht' (by simpa using hb)
    exact good_binder hx hrest ConLeche.Expr.lam (fun _ _ => Iff.rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl)

theorem goodTele_append {A : List Nat} {xs ys : List Local} (hx : GoodTele E A xs)
    (hy : GoodTele E (A ++ xs.map Local.id) ys) : GoodTele E A (xs ++ ys) := by
  intro i z hz
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at hz
    rw [List.take_append_of_le_length hi.le]
    exact hx i z hz
  · rw [List.getElem?_append_right (by omega)] at hz
    have h := hy (i - xs.length) z hz
    rw [List.take_append, List.take_of_length_le (by omega)]
    simpa [List.append_assoc] using h

/-- A weak-head result in a phase with readable syntax is good over the phase's telescope. -/
theorem whnf_good {environment : env.Environment} {parameters : List Name} {Γ : List Local}
    {e w : ConLeche.Expr} (reads : PhaseSyntaxReads E (Checking.interpretation environment parameters))
    (h : (Checking.interpretation environment parameters).whnf Γ e w) : Good E (Γ.map Local.id) w :=
  ⟨(reads.1 _ _ _ h).1, (reads.1 _ _ _ h).2, (interpretation_whnf_support h).mentions⟩

theorem opens_types_read {environment : env.Environment} {parameters : List Name}
    (reads : PhaseSyntaxReads E (Checking.interpretation environment parameters)) :
    ∀ {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr},
      Opens (Checking.interpretation environment parameters) Γ e xs rest → ∀ (i : Nat) (x : Local), xs[i]? = some x →
      Readable E x.type ∧ x.type.looseBVarsBounded 0 = true
  | _, _, _, _, .nil, _, _, hx => nomatch hx
  | _, _, _, _, .cons _ hdef _ _, 0, _, hx => by cases hx; exact reads.2 _ _ _ hdef
  | _, _, _, _, .cons _ _ _ rest, i + 1, x, hx => opens_types_read reads rest i x hx

/-- An opening in a phase with readable syntax has good local types. -/
theorem opens_goodTele {environment : env.Environment} {parameters : List Name}
    (reads : PhaseSyntaxReads E (Checking.interpretation environment parameters))
    {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr}
    (h : Opens (Checking.interpretation environment parameters) Γ e xs rest) (hnd : (Γ.map Local.id).Nodup) :
    GoodTele E (Γ.map Local.id) xs := by
  intro i x hx
  obtain ⟨-, hsup⟩ := Opens.support h hnd
  obtain ⟨hr, hb⟩ := opens_types_read reads h i x hx
  exact ⟨hr, hb, fun y hy => by simpa using (hsup i x hx).mentions y hy⟩

end Kernel.Proof.ModelConstruction
