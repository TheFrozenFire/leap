/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Builtin.Env
public import Metalean.SetSemantics.Consistency.Environment

public section

universe u

namespace Metalean.Nonempty

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}
  {η : Head ζ (.inductive sig)} {l : Level 0}
  {w : InductiveModel.{u} Nonempty.sig}

structure Sem (ε : Atom ζ 0 → ZFSet.{u})
    (η : Head ζ (.inductive sig)) : Prop where
  exists_mem {l : Level 0} {α h : ZFSet.{u}} (hα : α ∈ S_ (l.eval ![]))
    (hh : h ∈ ε (.ind η ⟨0, by decide⟩ (fun _ => l) ![α] ![])) :
    ∃ x, x ∈ α
  intro {l : Level 0} {α x : ZFSet.{u}} (hα : α ∈ S_ (l.eval ![])) (hx : x ∈ α) :
    proof ∈ ε (.ind η ⟨0, by decide⟩ (fun _ => l) ![α] ![])
  mem_truth (l : Level 0) (α : ZFSet.{u}) :
    ε (.ind η ⟨0, by decide⟩ (fun _ => l) ![α] ![]) ∈ truth

namespace Sem

theorem inhabited_iff (h : Sem ε η) {l : Level 0} {α : ZFSet.{u}} (hα : α ∈ S_ (l.eval ![])) :
    (∃ p, p ∈ ε (.ind η ⟨0, by decide⟩ (fun _ => l) ![α] ![])) ↔ ∃ x, x ∈ α :=
  ⟨fun ⟨_, hp⟩ => h.exists_mem hα hp, fun ⟨_, hx⟩ => ⟨proof, h.intro hα hx⟩⟩

private theorem reachable (h : InductiveModel.Sound E ε Nonempty.block η (fun _ => l) w)
    {α : ZFSet.{u}} (hα : α ∈ S_ (l.eval ![])) :
    Reachable ⊤ w.paramsSem ![α] :=
  h.realizes.params.reachable_of_semCtx ![α]
    (by simpa! [Ctx.instL] using (.nil : ε[![]] ⊨ ![] : #t[]).snoc hα) trivial

theorem ofSound (h : ∀ level, ∃ w : InductiveModel.{u} Nonempty.sig,
      InductiveModel.Sound E ε Nonempty.block η (fun _ => level) w) :
    Sem ε η where
  exists_mem {level α raw} hα hraw := by
    have ⟨w, hclause⟩ := h level
    have ⟨vargs, hargs, _⟩ := hclause.uniqueCtor_of_mem_sort hclause.realizes.level_eq
      ⟨0, by decide⟩ ⟨0, by decide⟩ Fin.eq_zero Fin.eq_zero hraw
    have hparam : w.ordinaryOf 0 0 ![α] vargs 0 = α :=
      hclause.realizes.ordinaryOf_castLE ⟨0, by decide⟩ ⟨0, by decide⟩ ![α] vargs 0
    exact ⟨_, by
      simpa! [Ctor.ordinaryTeleAux, Ctx.instL, Expr.wk, hparam] using
        hclause.realizes.fieldsRealize ⟨0, by decide⟩ ⟨0, by decide⟩ ![α]
          (reachable hclause hα) vargs hargs ⟨1, by decide⟩⟩
  intro {level α x} hα hx := by
    have ⟨w, hclause⟩ := h level
    have hps (p : Fin 1) : ε[![α, x]] ⊨
        (Expr.var ⟨0, by decide⟩ : Expr ζ 0 2) ≡ .var ⟨0, by decide⟩ :
        (E.get η).block.paramType (fun _ => level) (fun _ => .var ⟨0, by decide⟩) p := by
      rw [hclause.block_eq]
      obtain rfl := Fin.eq_zero p
      exact ⟨rfl, hα⟩
    have hfds (f : Fin 1) : ε[![α, x]] ⊨
        (Expr.var ⟨1, by decide⟩ : Expr ζ 0 2) ≡ .var ⟨1, by decide⟩ :
        (((E.get η).block.ctors 0 0).ordinary f).type{fun _ : Fin 1 => level}.subst
          (Fin.append (fun _ : Fin 1 => (.var ⟨0, by decide⟩ : Expr ζ 0 2))
            fun _ : Fin f.val => .var ⟨1, by decide⟩) := by
      rw [hclause.block_eq]
      obtain rfl := Fin.eq_zero f
      exact ⟨rfl, hx⟩
    have hctor := (hclause.rules (E₂ := E) (ε₂ := ε) .refl
      (funext fun a => congrArg ε ((Atom.functor _).map_id_apply _ a))).ctor
      (γ := ![α, x]) (s := ⟨0, by decide⟩) (c := ⟨0, by decide⟩)
      (ps₁ := fun _ => .var ⟨0, by decide⟩) (ps₂ := fun _ => .var ⟨0, by decide⟩)
      (fds₁ := fun _ => .var ⟨1, by decide⟩) (fds₂ := fun _ => .var ⟨1, by decide⟩)
      (recFds₁ := ![]) (recFds₂ := ![]) hps hfds nofun
    have hmem : ε (.ctor η 0 0 (fun _ => level) ![α] ![x] ![]) ∈
        ε (.ind η 0 (fun _ => level) ![α] ![]) := by
      simpa! [Env.Prefix.sigs, Head.map, Matrix.empty_eq, Fin.const_fin_one] using
        hctor.mem
    rw [hclause.sortAtom, InductiveModel.sortValue,
      show w.level = 0 by simpa using hclause.realizes.level_eq] at hmem ⊢
    exact propVal_mem_propSet (level := 0) (propGet_mem hmem)
  mem_truth level α := by
    have ⟨w, hclause⟩ := h level
    rw [hclause.sortAtom, InductiveModel.sortValue,
      show w.level = 0 by simpa using hclause.realizes.level_eq, propSet_zero]
    exact squash_mem_truth _

theorem of_model (m : Env.Model.{u} E)
    (hblock : (E.get η).block = Nonempty.block) :
    Sem m.atoms η :=
  ofSound fun l => by simpa [hblock] using m.sound.inductiveModel η (fun _ => l) rfl

end Sem

end Metalean.Nonempty
