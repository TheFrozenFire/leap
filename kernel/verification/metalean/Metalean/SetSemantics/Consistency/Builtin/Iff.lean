/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Builtin.Env
public import Metalean.SetSemantics.Consistency.Environment
import Mathlib.Tactic.FinCases

public section

universe u

namespace Metalean.Iff

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive sig)}
  {w : InductiveModel.{u} Iff.sig}

structure Sem (ε : Atom ζ 0 → ZFSet.{u})
    (η : Head ζ (.inductive sig)) : Prop where
  sound {a b h : ZFSet.{u}} (ha : a ∈ truth) (hb : b ∈ truth)
    (hh : h ∈ ε (.ind η ⟨0, by decide⟩ ![] ![a, b] ![])) :
    a = b
  intro {a b : ZFSet.{u}} (ha : a ∈ truth) (hb : b ∈ truth) (hab : a = b) :
    proof ∈ ε (.ind η ⟨0, by decide⟩ ![] ![a, b] ![])
  mem_truth (a b : ZFSet.{u}) :
    ε (.ind η ⟨0, by decide⟩ ![] ![a, b] ![]) ∈ truth

namespace Sem

theorem inhabited_iff (h : Sem ε η) {a b : ZFSet.{u}} (ha : a ∈ truth) (hb : b ∈ truth) :
    (∃ p, p ∈ ε (.ind η ⟨0, by decide⟩ ![] ![a, b] ![])) ↔ a = b :=
  ⟨fun ⟨_, hp⟩ => h.sound ha hb hp, fun hab => ⟨proof, h.intro ha hb hab⟩⟩

theorem inhabited_iff_iff (h : Sem ε η) {a b : ZFSet.{u}} (ha : a ∈ truth) (hb : b ∈ truth) :
    (∃ p, p ∈ ε (.ind η ⟨0, by decide⟩ ![] ![a, b] ![])) ↔ ((∃ x, x ∈ a) ↔ (∃ y, y ∈ b)) := by
  rw [h.inhabited_iff ha hb]
  rcases ZFSet.mem_truth.mp ha with rfl | rfl <;> rcases ZFSet.mem_truth.mp hb with rfl | rfl
  · simp
  · simp
  · simp [falsum_ne_verum.symm]
  · simp

private theorem reachable (h : InductiveModel.Sound E ε Iff.block η ![] w)
    {a b : ZFSet.{u}} (ha : a ∈ truth) (hb : b ∈ truth) :
    Reachable ⊤ w.paramsSem ![a, b] :=
  h.realizes.params.reachable_of_semCtx ![a, b]
    (by
      simpa [Ctx.instL] using
        ((.nil : ε[![]] ⊨ ![] : #t[]).snoc ha).snoc
          hb)
    trivial

theorem ofSound (h : ∃ w : InductiveModel.{u} Iff.sig,
      InductiveModel.Sound E ε Iff.block η ![] w) :
    Sem ε η where
  sound {a b raw} ha hb hraw := by
    have ⟨w, hclause⟩ := h
    have ⟨vargs, hargs, _⟩ := hclause.uniqueCtor_of_mem_sort
      (by simpa using hclause.realizes.level_eq)
      ⟨0, by decide⟩ ⟨0, by decide⟩ Fin.eq_zero Fin.eq_zero hraw
    have hfields := hclause.realizes.fieldsRealize ⟨0, by decide⟩ ⟨0, by decide⟩ ![a, b]
      (reachable hclause ha hb) vargs hargs
    have hfirst : w.ordinaryOf 0 0 ![a, b] vargs 0 = a :=
      hclause.realizes.ordinaryOf_castLE ⟨0, by decide⟩ ⟨0, by decide⟩ ![a, b] vargs 0
    have hsecond : w.ordinaryOf 0 0 ![a, b] vargs 1 = b :=
      hclause.realizes.ordinaryOf_castLE ⟨0, by decide⟩ ⟨0, by decide⟩ ![a, b] vargs 1
    have himp (i : Fin 4) (x y : ZFSet.{u})
        (hi : w.ordinaryOf ⟨0, by decide⟩ ⟨0, by decide⟩ ![a, b] vargs i ∈ [zf|x → y])
        (hx : proof ∈ x) : y ≠ ∅ := by
      have hmem := Aczel.app_mem hi hx
      rw [app_map hx] at hmem
      exact fun h => (notMem_empty _ (h ▸ hmem)).elim
    have hforward := himp ⟨2, by decide⟩ a b (by
      simpa! [Ctor.ordinaryTeleAux, Ctx.instL, Expr.wk,
        Fin.snoc, hfirst, hsecond] using
        hfields ⟨2, by decide⟩)
    have hbackward := himp ⟨3, by decide⟩ b a (by
      simpa! [Ctor.ordinaryTeleAux, Ctx.instL, Expr.wk,
        hfirst, hsecond] using
        hfields ⟨3, by decide⟩)
    rcases ZFSet.mem_truth.mp ha with rfl | rfl <;> rcases ZFSet.mem_truth.mp hb with rfl | rfl
    · rfl
    · exact (hbackward proof_mem_verum rfl).elim
    · exact (hforward proof_mem_verum rfl).elim
    · rfl
  intro {a b} ha _ hab := by
    subst hab
    have ⟨w, hclause⟩ := h
    let idFn : ZFSet.{u} := Aczel.lam a id
    have hid : idFn ∈ [zf|a → a] :=
      Aczel.lam_mem_piMap fun x hx => (app_map hx).symm ▸ hx
    have hps (p : Fin 2) : ε[![a, a, idFn]] ⊨
        (Expr.var (p.castAdd 1) : Expr ζ 0 3) ≡ .var (p.castAdd 1) :
        (E.get η).block.paramType ![] (fun q : Fin 2 => .var (q.castAdd 1)) p := by
      rw [hclause.block_eq]
      refine Fin.cases ⟨rfl, ha⟩ (fun p => ?_) p
      obtain rfl := Fin.eq_zero p
      exact ⟨rfl, ha⟩
    have hfds (f : Fin 2) : ε[![a, a, idFn]] ⊨
        (Expr.var ⟨2, by decide⟩ : Expr ζ 0 3) ≡ .var ⟨2, by decide⟩ :
        (((E.get η).block.ctors 0 0).ordinary f).type{(![] : Fin 0 → Level 0)}.subst
          (Fin.append (fun q : Fin 2 => (.var (q.castAdd 1) : Expr ζ 0 3))
            fun _ : Fin f.val => .var ⟨2, by decide⟩) := by
      rw [hclause.block_eq]
      refine Fin.cases ?_ (fun f => ?_) f
      · refine ⟨rfl, ?_⟩
        rw [Expr.denote_subst]
        simpa [Iff.block, Expr.denote, Fin.snoc, Fin.append, Fin.addCases] using hid
      · obtain rfl := Fin.eq_zero f
        refine ⟨rfl, ?_⟩
        rw [Expr.denote_subst]
        simpa [Iff.block, Expr.denote, Fin.snoc, Fin.append, Fin.addCases] using hid
    have hctor := (hclause.rules (E₂ := E) (ε₂ := ε) .refl
      (funext fun x => congrArg ε ((Atom.functor _).map_id_apply _ x))).ctor
      (γ := ![a, a, idFn]) (s := ⟨0, by decide⟩) (c := ⟨0, by decide⟩)
      (ps₁ := fun q : Fin 2 => .var (q.castAdd 1)) (ps₂ := fun q : Fin 2 => .var (q.castAdd 1))
      (fds₁ := fun _ => .var ⟨2, by decide⟩) (fds₂ := fun _ => .var ⟨2, by decide⟩)
      (recFds₁ := ![]) (recFds₂ := ![]) hps hfds nofun
    have hpsEq : (fun x : Fin 2 => ![a, a, idFn] (Fin.castAdd 1 x)) = ![a, a] := by
      funext i; fin_cases i <;> rfl
    have hfdsEq : (fun _ : Fin 2 => idFn) = ![idFn, idFn] := by
      funext i; fin_cases i <;> rfl
    have hmem : ε (.ctor η 0 0 ![] ![a, a] ![idFn, idFn] ![]) ∈
        ε (.ind η 0 ![] ![a, a] ![]) := by
      have hm := hctor.mem
      simpa! [Env.Prefix.sigs, Head.map, Matrix.empty_eq, hpsEq, hfdsEq] using hm
    rw [hclause.sortAtom, InductiveModel.sortValue,
      show w.level = 0 by simpa using hclause.realizes.level_eq] at hmem ⊢
    exact propVal_mem_propSet (level := 0) (propGet_mem hmem)
  mem_truth a b := by
    have ⟨w, hclause⟩ := h
    rw [hclause.sortAtom, InductiveModel.sortValue,
      show w.level = 0 by simpa using hclause.realizes.level_eq, propSet_zero]
    exact squash_mem_truth _

theorem of_model (m : Env.Model.{u} E)
    (hblock : (E.get η).block = Iff.block) :
    Sem m.atoms η :=
  ofSound (by simpa [hblock] using m.sound.inductiveModel η ![] rfl)

end Sem

end Metalean.Iff
