import Proof.Native.BoundPositions
import Proof.Native.Cache

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- One locally checked universe-node pair in a matcher memo graph. Recursive
edges refer to graph membership, rather than assuming the inserted pair's
semantic correctness before its children have been checked. -/
inductive LevelNodePair (m : native.Match) (edge : U32 → U32 → Prop) :
    level_ast.Univ → level_ast.Univ → Prop
  | zero : LevelNodePair m edge .Zero .Zero
  | param {a b} : ParameterAlignment m a b → LevelNodePair m edge (.Param a) (.Param b)
  | succ {a b} : edge a b → LevelNodePair m edge (.Succ a) (.Succ b)
  | max {a b c d} : edge a c → edge b d → LevelNodePair m edge (.Max a b) (.Max c d)
  | imax {a b c d} : edge a c → edge b d → LevelNodePair m edge (.IMax a b) (.IMax c d)

/-- A closed graph of locally matching stored universe pairs. The graph need
not be topologically ordered, and its edges need not be interpreted eagerly. -/
def LevelLocal (m : native.Match) (pairs : List (U32 × U32)) (a b : U32) : Prop :=
  ∃ u v,
    (Spec.arenaData m.actual.u.levels)[a.val]? = some u ∧
    (Spec.arenaData m.reference.input.t.u.levels)[b.val]? = some v ∧
    LevelNodePair m (fun a b => (a, b) ∈ pairs) u v

/-- Every recorded edge has a locally matching node pair. -/
def LevelGraph (m : native.Match) (pairs : List (U32 × U32)) : Prop :=
  ∀ a b, (a, b) ∈ pairs → LevelLocal m pairs a b

/-- Finite syntax readings turn a closed universe memo graph into exact
reading equality at every common universe instantiation. This justifies
memo reuse without a circular assumption about freshly inserted pairs. -/
theorem LevelGraph.reads {m : native.Match} {pairs : List (U32 × U32)}
    (hg : LevelGraph m pairs) {ps qs : List Name}
    (hw : Spec.ArenaWF m.env.name_keys) (hw' : Spec.ArenaWF m.reference.input.env.name_keys)
    (hia : ∀ a b nm, Spec.CNameReads m.env a nm → Spec.CNameReads m.env b nm → a = b)
    (hib : ∀ a b nm, Spec.CNameReads m.reference.input.env a nm →
      Spec.CNameReads m.reference.input.env b nm → a = b)
    (hp : List.Forall₂ (Spec.CNameReads m.env) m.params.val ps)
    (hq : List.Forall₂ (Spec.CNameReads m.reference.input.env) m.reference_params.val qs)
    {a b : U32} {A B : Level}
    (ha : Spec.LevelReads m.env.name_keys m.actual.u.levels a A)
    (hb : Spec.LevelReads m.reference.input.env.name_keys m.reference.input.t.u.levels b B)
    (hm : (a, b) ∈ pairs) (us : List Level) (hu : us.length = ps.length) :
    Level.subst ps us A = Level.subst qs us B := by
  induction ha generalizing b B with
  | zero hA =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs
    cases hb <;> simp_all [Level.subst]
  | param hA hn =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs with
    | param halign =>
      cases hb <;> simp_all only [Option.some.injEq, reduceCtorEq, level_ast.Univ.Param.injEq]
      exact parameterAlignment_subst hw hw' hia hib hp hq ⟨_, hn, rfl⟩ ⟨_, by assumption, rfl⟩ halign us hu
  | succ hA _ ih =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs with
    | succ hedge =>
      cases hb <;> simp_all only [Option.some.injEq, reduceCtorEq, level_ast.Univ.Succ.injEq, Level.subst]
      exact congrArg Level.succ (ih (by assumption) hedge)
  | max hA _ _ ih₁ ih₂ =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs with
    | max hedge₁ hedge₂ =>
      cases hb <;> simp_all only [Option.some.injEq, reduceCtorEq, level_ast.Univ.Max.injEq, Level.subst]
      exact congrArg₂ Level.max (ih₁ (by assumption) hedge₁) (ih₂ (by assumption) hedge₂)
  | imax hA _ _ ih₁ ih₂ =>
    obtain ⟨u, v, hU, hV, hs⟩ := hg _ _ hm
    rw [hA] at hU
    cases Option.some.inj hU
    cases hs with
    | imax hedge₁ hedge₂ =>
      cases hb <;> simp_all only [Option.some.injEq, reduceCtorEq, level_ast.Univ.IMax.injEq, Level.subst]
      exact congrArg₂ Level.imax (ih₁ (by assumption) hedge₁) (ih₂ (by assumption) hedge₂)

end Kernel.Proof.Native
