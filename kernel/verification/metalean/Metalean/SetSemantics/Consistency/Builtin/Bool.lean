/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Builtin.Blocks
public import Metalean.SetSemantics.Consistency.Environment
import Mathlib.Tactic.FinCases

/-!
# Semantic characterization of canonical `Bool`

Proves that canonical `Bool` denotes a two-element set with `⟦Bool.true⟧ ≠ ⟦Bool.false⟧`.
-/

public section

universe u

namespace Metalean.Bool

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive Bool.sig)}

/-- Semantic interpretation of a canonical `Bool` inductive head. -/
structure Sem (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Bool.sig)) : Prop where
  sort_mem : ε (.ind η 0 ![] ![] ![]) ∈ S_ 1
  false_mem : ε (.ctor η 0 0 ![] ![] ![] ![]) ∈ ε (.ind η 0 ![] ![] ![])
  true_mem : ε (.ctor η 0 1 ![] ![] ![] ![]) ∈ ε (.ind η 0 ![] ![] ![])
  true_ne_false : ε (.ctor η 0 1 ![] ![] ![] ![]) ≠ ε (.ctor η 0 0 ![] ![] ![] ![])
  eq_false_or_true : ∀ v ∈ ε (.ind η 0 ![] ![] ![]),
    v = ε (.ctor η 0 0 ![] ![] ![] ![]) ∨ v = ε (.ctor η 0 1 ![] ![] ![] ![])

namespace Sem

theorem of_model (m : Env.Model.{u} E) (hblock : (E.get η).block = Bool.block) :
    Sem m.atoms η := by
  have hpub := m.sound.inductivePublic η ![]
  have hatoms : AtomsMap (.refl : ζ ⟶ ζ) m.atoms m.atoms :=
    funext fun a => congrArg m.atoms ((Atom.functor _).map_id_apply _ a)
  have hrules := hpub.rules .refl hatoms
  have hnz : (E.get η).block.level{(![] : Fin 0 → Level 0)}.eval ![] ≠ 0 := by
    simp [hblock, Bool.block]
  have hpack0 : m.atoms (.ctor η 0 0 ![] ![] ![] ![]) =
      entryValue (tagOf (nctors := Bool.sig.nctors) 0 0) (packFin ![] (tuple ![])) :=
    hpub.ctorPack 0 0 ![] ![] ![] hnz (by rw [hblock]; exact nofun) nofun
  have hpack1 : m.atoms (.ctor η 0 1 ![] ![] ![] ![]) =
      entryValue (tagOf (nctors := Bool.sig.nctors) 0 1) (packFin ![] (tuple ![])) :=
    hpub.ctorPack 0 1 ![] ![] ![] hnz (by rw [hblock]; exact nofun) nofun
  refine
    { sort_mem := by
        have hind := hrules.ind (γ := ![]) (s := 0) (ps₁ := ![]) (ps₂ := ![])
          (is₁ := ![]) (is₂ := ![]) nofun nofun
        simpa! [Env.Prefix.sigs, Head.map, hblock, Bool.block, Expr.denote, Matrix.empty_eq] using
          hind.mem
      false_mem := by
        have hctor := hrules.ctor (γ := ![]) (s := 0) (c := 0) (ps₁ := ![]) (ps₂ := ![])
          (fds₁ := ![]) (fds₂ := ![]) (recFds₁ := ![]) (recFds₂ := ![]) nofun nofun nofun
        simpa! [Env.Prefix.sigs, Head.map, Expr.denote, Matrix.empty_eq] using hctor.mem
      true_mem := by
        have hctor := hrules.ctor (γ := ![]) (s := 0) (c := 1) (ps₁ := ![]) (ps₂ := ![])
          (fds₁ := ![]) (fds₂ := ![]) (recFds₁ := ![]) (recFds₂ := ![]) nofun nofun nofun
        simpa! [Env.Prefix.sigs, Head.map, Expr.denote, Matrix.empty_eq] using hctor.mem
      true_ne_false := fun h => by
        rw [hpack1, hpack0] at h
        have hc : (1 : Fin 2) = 0 := entryValue_packFin_inj h
        exact absurd hc (by decide)
      eq_false_or_true := fun v hv => by
        obtain ⟨c, vfds, vrecFds, _, _, _, hvEq⟩ :=
          hpub.posDecode 0 ![] ![] v hnz (by rw [hblock]; exact nofun) hv
        fin_cases c
        · left
          simp [hvEq, hpack0, Subsingleton.elim vfds ![], Subsingleton.elim vrecFds ![]]
        · right
          simp [hvEq, hpack1, Subsingleton.elim vfds ![], Subsingleton.elim vrecFds ![]] }

theorem mem_iff (h : Sem ε η) (v : ZFSet.{u}) :
    v ∈ ε (.ind η 0 ![] ![] ![]) ↔
      v = ε (.ctor η 0 0 ![] ![] ![] ![]) ∨ v = ε (.ctor η 0 1 ![] ![] ![] ![]) := by
  constructor
  · exact h.eq_false_or_true v
  · rintro (rfl | rfl)
    · exact h.false_mem
    · exact h.true_mem

/-- The semantic value of a Lean `Bool` in the model. -/
def val (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Bool.sig)) : Bool → ZFSet.{u}
  | false => ε (.ctor η 0 0 ![] ![] ![] ![])
  | true => ε (.ctor η 0 1 ![] ![] ![] ![])

@[simp] theorem denote_boolLit {n : Nat} (γ : Slots.{u} n) (b : Bool) :
    ε[γ]⟦Expr.boolLit η b⟧ = val ε η b := by
  cases b <;> simp [Expr.boolLit, Expr.boolFalse, Expr.boolTrue, val, Expr.denote, Fin.fun_vecEmpty]

theorem val_mem (h : Sem ε η) (b : Bool) :
    val ε η b ∈ ε (.ind η 0 ![] ![] ![]) := by
  cases b
  · exact h.false_mem
  · exact h.true_mem

theorem val_injective (h : Sem ε η) : Function.Injective (val ε η) := by
  intro b₁ b₂ heq
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd heq.symm h.true_ne_false
  · exact absurd heq h.true_ne_false
  · rfl

end Sem

end Metalean.Bool
