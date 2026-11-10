import Proof.Native.DependencyMemo

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- An explicit constant occurrence in mathematical declaration syntax.
Literal expansion and projection-owner names are separate dependency cases. -/
inductive ConstantOccurs (name_ : Name) : Expr → Prop where
  | const (us) : ConstantOccurs name_ (.const name_ us)
  | appLeft {f a} : ConstantOccurs name_ f → ConstantOccurs name_ (.app f a)
  | appRight {f a} : ConstantOccurs name_ a → ConstantOccurs name_ (.app f a)
  | lamType {t b} : ConstantOccurs name_ t → ConstantOccurs name_ (.lam t b)
  | lamBody {t b} : ConstantOccurs name_ b → ConstantOccurs name_ (.lam t b)
  | piType {t b} : ConstantOccurs name_ t → ConstantOccurs name_ (.forallE t b)
  | piBody {t b} : ConstantOccurs name_ b → ConstantOccurs name_ (.forallE t b)
  | letType {t v b} : ConstantOccurs name_ t → ConstantOccurs name_ (.letE t v b)
  | letValue {t v b} : ConstantOccurs name_ v → ConstantOccurs name_ (.letE t v b)
  | letBody {t v b} : ConstantOccurs name_ b → ConstantOccurs name_ (.letE t v b)
  | proj {n i e} : ConstantOccurs name_ e → ConstantOccurs name_ (.proj n i e)

/-- Closed memo graphs and first-visit dependency recording expose every
explicit constant in a reference expression reading as a worklist name.
The induction follows the finite reading, so shared or cyclic memo edges do
not introduce a semantic or dependency-closure assumption. -/
theorem ExprGraph.constant_dependency {m : native.Match}
    (hg : ExprGraph m (cacheKeys m.expressions) levels) (hc : ConstDependencyMemo m)
    {a b E name_}
    (hr : Spec.ExprReads m.reference.input.t m.reference.input.env Spec.noLocals b E)
    (hm : (a, b) ∈ cacheKeys m.expressions) (ho : ConstantOccurs name_ E) :
    ∃ n ∈ m.dependencies.val, Spec.CNameReads m.reference.input.env n name_ := by
  induction hr generalizing a with
  | bound | sort | nat | str => cases ho
  | free _ h => cases h
  | @const b n us nm ls hnode hname hlevels =>
    cases ho
    exact ⟨n, hc a b n us hm hnode, ⟨nm, hname, rfl⟩⟩
  | app hnode hf hx ih₁ ih₂ | lam hnode hf hx ih₁ ih₂ | pi hnode hf hx ih₁ ih₂ =>
    obtain ⟨u, v, hu, hv, hp⟩ := hg _ _ hm
    rw [hnode] at hv
    cases Option.some.inj hv
    cases hp
    all_goals cases ho <;> first
    | exact ih₁ (by assumption) (by assumption)
    | exact ih₂ (by assumption) (by assumption)
  | letE hnode ht hv hb ih₁ ih₂ ih₃ =>
    obtain ⟨u, v, hu, hv', hp⟩ := hg _ _ hm
    rw [hnode] at hv'
    cases Option.some.inj hv'
    cases hp
    cases ho <;> first
    | exact ih₁ (by assumption) (by assumption)
    | exact ih₂ (by assumption) (by assumption)
    | exact ih₃ (by assumption) (by assumption)
  | proj hnode hn he ih =>
    obtain ⟨u, v, hu, hv, hp⟩ := hg _ _ hm
    rw [hnode] at hv
    cases Option.some.inj hv
    cases hp
    cases ho
    exact ih (by assumption) (by assumption)

/-- A comparison started with empty expression and universe memos records
all explicit constants in its reference expression on the dependency list. -/
theorem match_expr_constant_dependency {m out : native.Match} {a b : U32}
    (storage : MatchStorage m)
    (he : cacheKeys m.expressions = []) (hl : cacheKeys m.levels = [])
    (h : native.Match.expr m a b = ok (true, out))
    {E name_} (hr : Spec.ExprReads m.reference.input.t m.reference.input.env Spec.noLocals b E)
    (ho : ConstantOccurs name_ E) :
    ∃ n ∈ out.dependencies.val, Spec.CNameReads m.reference.input.env n name_ := by
  have trace := match_expr_trace _ _ _ _ h
  have hempty : ExprGraphOpen m [] := by intro p q hp; rw [he] at hp; cases hp
  have hlempty : LevelGraphOpen m [] := by intro p q hp; rw [hl] at hp; cases hp
  have hconst : ConstDependencyMemo m := by intro p q n us hp; rw [he] at hp; cases hp
  obtain ⟨hg, _⟩ := trace.graph storage [] hempty hlempty
  have hgraph : ExprGraph out (cacheKeys out.expressions) (cacheKeys out.levels) :=
    fun p q hp => hg p q hp (by simp)
  obtain ⟨n, hn, hname⟩ := hgraph.constant_dependency (trace.constDependencies storage hconst)
    (by simpa only [trace.growth.1.frame.2.2.1] using hr) trace.growth.2 ho
  exact ⟨n, hn, by simpa only [trace.growth.1.frame.2.2.1] using hname⟩

end Kernel.Proof.Native
