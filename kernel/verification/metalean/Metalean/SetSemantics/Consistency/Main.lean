/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Axioms
public import Metalean.SetSemantics.Consistency.Extension

/-!
# Consistency

Here we prove that the standard axioms in Lean have a model in set theory
-/

public section

universe u

namespace Metalean

open ClassicalEnv in
noncomputable def Env.Model.classical : Model.{u} ClassicalEnv.E :=
  let pre : Env.nil.as ⟶ env₄.as := Prefix.refl.step.step.step.step
  have hfree : Env.Prefix.ForallEnv (fun E entry => ¬ IsAxiom entry ∧ entry.SetSupported E) pre :=
    .step (.step (.step (.step .refl
      ⟨nofun, Or.inl ⟨rfl, fun _ _ f => Fin.elim0 f, fun _ _ f => Fin.elim0 f⟩⟩)
      ⟨nofun, trivial⟩)
      ⟨nofun, Or.inl ⟨rfl, fun _ _ _ => Inductive.levelOK_of_zero _ rfl, fun _ _ f => Fin.elim0 f⟩⟩)
      ⟨nofun, Or.inl ⟨rfl, fun _ _ _ => Inductive.levelOK_of_zero _ rfl, fun _ _ f => Fin.elim0 f⟩⟩
  let m := Model.nil
  let m₄ := m.extend pre hfree wf₄
  let m₅ := m₄.addAxiom
    (quotSound_valid m₄ (by simp! [Env.get, Entry.block]))
  let m₆ := m₅.addAxiom
    (propext_valid m₅ (by simp! [Env.get, Entry.block]) (by simp! [Env.get, Entry.block]))
  let m₇ := m₆.addAxiom
    (classicalChoice_valid m₆ (by simp! [Env.get, Entry.block]))
  m₇

/-- Consistency statement for well-formed extensions of `ClassicalEnv.E` (`Quot.sound`, `propext`,
`Classical.choice`).

Scope: covers axiom-free extensions (`¬ IsAxiom`) whose inductive entries satisfy
`Entry.SetSupported` at their declaring predecessors — ordinary small blocks (`SetSmall`) and
genuinely nested blocks (`NestedSupported₀`, covering both positive-level and level-zero /
universe-polymorphic valuations). Nothing is claimed for extensions adding fresh axioms. -/
@[expose] def Con : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ (pre : ClassicalEnv.E.as ⟶ E.as),
    Env.Prefix.ForallEnv (fun E entry => ¬ IsAxiom entry ∧ entry.SetSupported E) pre →
    EnvWF E → E.Con

/-- Set-theoretic consistency (`Con`) of every well-formed, axiom-free, `SetSupported` extension
of `ClassicalEnv.E` (using `Cardinal.exists_inaccessibles`).

Scope: axiom-free extensions above `ClassicalEnv.E` whose inductive entries satisfy
`Entry.SetSupported` (ordinary `SetSmall` blocks and genuinely nested `NestedSupported₀` blocks,
including level-zero and `Sort u` nested blocks). -/
theorem consistency : Con := by
  intro ζ E pre hax hE
  have m := Env.Model.classical.{0}.extend pre hax hE
  exact con_wf ![] m.semDecls m.semDeclRules hE

end Metalean
