import Proof.Native.UniverseSequence
import Proof.Terms.NodeEq

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- Local expression-node agreement. Recursive edges are memo memberships;
universe edges use the separately closed universe memo graph. -/
inductive ExprNodePair (m : native.Match) (exprEdge levelEdge : U32 → U32 → Prop) :
    expr_ast.Node → expr_ast.Node → Prop
  | bound {i} : ExprNodePair m exprEdge levelEdge (.Bound i) (.Bound i)
  | sort {u v} : levelEdge u v → ExprNodePair m exprEdge levelEdge (.Sort u) (.Sort v)
  | const {n k us vs} : native.Match.name m n k = ok true →
      (Spec.universeIds us).length = (Spec.universeIds vs).length →
      (∀ p ∈ (Spec.universeIds us).zip (Spec.universeIds vs), levelEdge p.1 p.2) →
      ExprNodePair m exprEdge levelEdge (.Const n us) (.Const k vs)
  | app {f x g y} : exprEdge f g → exprEdge x y →
      ExprNodePair m exprEdge levelEdge (.App f x) (.App g y)
  | lam {f x g y} : exprEdge f g → exprEdge x y →
      ExprNodePair m exprEdge levelEdge (.Lam f x) (.Lam g y)
  | pi {f x g y} : exprEdge f g → exprEdge x y →
      ExprNodePair m exprEdge levelEdge (.Pi f x) (.Pi g y)
  | letE {t x f u y g} : exprEdge t u → exprEdge x y → exprEdge f g →
      ExprNodePair m exprEdge levelEdge (.Let t x f) (.Let u y g)
  | proj {n k i x y} : native.Match.name m n k = ok true → exprEdge x y →
      ExprNodePair m exprEdge levelEdge (.Proj n i x) (.Proj k i y)
  | nat {n} : ExprNodePair m exprEdge levelEdge (.Nat n) (.Nat n)
  | str {s} : ExprNodePair m exprEdge levelEdge (.Str s) (.Str s)

/-- A stored node pair whose immediate structure has been checked. -/
def ExprLocal (m : native.Match) (pairs levels : List (U32 × U32)) (a b : U32) : Prop :=
  ∃ u v,
    (Spec.arenaData m.actual.scope.nodes)[a.val]? = some u ∧
    (Spec.arenaData m.reference.input.t.scope.nodes)[b.val]? = some v ∧
    ExprNodePair m (fun a b => (a, b) ∈ pairs) (fun a b => (a, b) ∈ levels) u v

/-- Every expression memo pair has locally aligned stored nodes. -/
def ExprGraph (m : native.Match) (pairs levels : List (U32 × U32)) : Prop :=
  ∀ a b, (a, b) ∈ pairs → ExprLocal m pairs levels a b

private theorem level_list_reads {m : native.Match} {pairs : List (U32 × U32)}
    (hg : LevelGraph m pairs) {ps qs : List Name}
    (hw : Spec.ArenaWF m.env.name_keys) (hw' : Spec.ArenaWF m.reference.input.env.name_keys)
    (hia : ∀ a b nm, Spec.CNameReads m.env a nm → Spec.CNameReads m.env b nm → a = b)
    (hib : ∀ a b nm, Spec.CNameReads m.reference.input.env a nm →
      Spec.CNameReads m.reference.input.env b nm → a = b)
    (hp : List.Forall₂ (Spec.CNameReads m.env) m.params.val ps)
    (hq : List.Forall₂ (Spec.CNameReads m.reference.input.env) m.reference_params.val qs)
    {xs ys : List U32} {As Bs : List Level}
    (ha : List.Forall₂ (Spec.LevelReads m.env.name_keys m.actual.u.levels) xs As)
    (hb : List.Forall₂ (Spec.LevelReads m.reference.input.env.name_keys m.reference.input.t.u.levels) ys Bs)
    (hlen : xs.length = ys.length)
    (he : ∀ p ∈ xs.zip ys, p ∈ pairs) (us : List Level) (hu : us.length = ps.length) :
    As.map (Level.subst ps us) = Bs.map (Level.subst qs us) := by
  induction ha generalizing ys Bs with
  | nil =>
    cases hb <;> simp_all
  | cons head tail ih =>
    cases hb with
    | nil => simp at hlen
    | cons head' tail' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons]
      exact congrArg₂ List.cons (hg.reads hw hw' hia hib hp hq head head' (he _ (by simp)) us hu)
        (ih tail' hlen (fun p hm => he p (by simp [hm])) )

private theorem congrArg3 {α β γ δ : Sort _} (f : α → β → γ → δ)
    {a a' b b' c c'} (ha : a = a') (hb : b = b') (hc : c = c') :
    f a b c = f a' b' c' := by cases ha; cases hb; cases hc; rfl

/-- A closed expression memo graph preserves complete expression readings at
every common positional instantiation of the declarations' universe binders.
The induction is over the finite actual reading, so cached ancestors create
no circular semantic premise. -/
theorem ExprGraph.reads {m : native.Match} {pairs levels : List (U32 × U32)}
    (hg : ExprGraph m pairs levels) (hl : LevelGraph m levels) {ps qs : List Name}
    (hw : Spec.ArenaWF m.env.name_keys) (hw' : Spec.ArenaWF m.reference.input.env.name_keys)
    (hia : ∀ a b nm, Spec.CNameReads m.env a nm → Spec.CNameReads m.env b nm → a = b)
    (hib : ∀ a b nm, Spec.CNameReads m.reference.input.env a nm →
      Spec.CNameReads m.reference.input.env b nm → a = b)
    (hp : List.Forall₂ (Spec.CNameReads m.env) m.params.val ps)
    (hq : List.Forall₂ (Spec.CNameReads m.reference.input.env) m.reference_params.val qs)
    {a b : U32} {A B : Expr}
    (ha : Spec.ExprReads m.actual m.env Spec.noLocals a A)
    (hb : Spec.ExprReads m.reference.input.t m.reference.input.env Spec.noLocals b B)
    (hm : (a, b) ∈ pairs) (us : List Level) (hu : us.length = ps.length) :
    A.instantiateLevelParams ps us = B.instantiateLevelParams qs us := by
  induction ha generalizing b B with
  | free _ h => cases h
  | bound hA =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs
    cases hb <;> simp_all [Expr.instantiateLevelParams]
  | sort hA hlevel =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs with
    | sort hedge =>
      cases hb <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Sort.injEq]
      exact congrArg Expr.sort (hl.reads hw hw' hia hib hp hq hlevel (by assumption) hedge us hu)
  | const hA hn hlevels =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs with
    | const hname hlen hedge =>
      cases hb <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Const.injEq]
      have hnames := match_name_reads hw hw' ⟨_, hn, rfl⟩ ⟨_, by assumption, rfl⟩ hname
      dsimp only [Expr.instantiateLevelParams]
      exact congrArg₂ Expr.const hnames
        (level_list_reads hl hw hw' hia hib hp hq hlevels (by assumption) hlen hedge us hu)
  | app hA _ _ ih₁ ih₂ | lam hA _ _ ih₁ ih₂ | pi hA _ _ ih₁ ih₂ =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs
    all_goals
      cases hb <;> simp_all only [Option.some.injEq, reduceCtorEq,
        expr_ast.Node.App.injEq, expr_ast.Node.Lam.injEq, expr_ast.Node.Pi.injEq]
      first
      | exact congrArg₂ Expr.app (ih₁ (by assumption) (by assumption)) (ih₂ (by assumption) (by assumption))
      | exact congrArg₂ Expr.lam (ih₁ (by assumption) (by assumption)) (ih₂ (by assumption) (by assumption))
      | exact congrArg₂ Expr.forallE (ih₁ (by assumption) (by assumption)) (ih₂ (by assumption) (by assumption))
  | letE hA _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs
    cases hb <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Let.injEq]
    dsimp only [Expr.instantiateLevelParams]
    exact congrArg3 Expr.letE (ih₁ (by assumption) (by assumption))
      (ih₂ (by assumption) (by assumption)) (ih₃ (by assumption) (by assumption))
  | proj hA hn _ ih =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs with
    | proj hname hedge =>
      cases hb <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Proj.injEq]
      have hnames := match_name_reads hw hw' ⟨_, hn, rfl⟩ ⟨_, by assumption, rfl⟩ hname
      dsimp only [Expr.instantiateLevelParams]
      rw [hnames, ih (by assumption) hedge]
  | nat hA hn =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs
    cases hb <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Nat.injEq]
    rw [hn.functional (by assumption)]
    rfl
  | str hA =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs
    cases hb <;> simp_all only [Option.some.injEq, reduceCtorEq, expr_ast.Node.Str.injEq]
    rfl

end Kernel.Proof.Native
