/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

import Mathlib.Data.Fintype.Shrink
public import Metalean.SetSemantics.Consistency.Environment
public import Metalean.SetSemantics.Soundness.NoRec
import Metalean.SetTheory.ZFC.Aczel.Universe
import Metalean.SetTheory.ZFC.FixedPoint
import Metalean.SetTheory.ZFC.SmallSupport
import Metalean.Typing.Inductive
import Metalean.Typing.Map

/-!
# Set-theoretic consistency model for nested inductive blocks

Constructs `Env.Model (E₀.snoc (.inductive I))` for a genuinely nested inductive block `I`
(`ι.nnested ≠ 0`) certified by `I.NestedSupported E₀`, using:
- parameter-independent constructor packing (`entryValue (tagOf s c) (packFin vfds (tuple vrecFds))`)
- direct well-founded rank induction for monotonicity of container fibres
- a single `WType`-bounded universe set `W ∈ U_ level`
- Knaster-Tarski least fixed point `P := lfp (prod (U_ ambient) W) Φ`
- well-founded recursion on `ZFSet.rank` for the mutual primary/auxiliary recursor.
-/

@[expose] public section

universe u

namespace Metalean

open CategoryTheory ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

/-! ## General helper lemmas -/

theorem packFin_cast {k₁ k₂ : Nat} (h : k₁ = k₂) (v : Slots.{u} k₁) (tail : ZFSet.{u}) :
    packFin (fun f : Fin k₂ => v (f.cast h.symm)) tail = packFin v tail := by
  subst h; rfl

theorem tuple_cast {k₁ k₂ : Nat} (h : k₁ = k₂) (v : Fin k₁ → ZFSet.{u}) :
    tuple (fun f : Fin k₂ => v (f.cast h.symm)) = tuple v := by
  subst h; rfl

theorem Expr.instSelf_liftSelf_step {ζ₀ : Sigs} {sig₀ : Sig} {ℓ n : Nat}
    (e : Expr (ζ₀.snoc sig₀) ℓ n) :
    (e.mapHead ((Sigs.Prefix.step (sig := sig₀) .refl).toHeadRen.liftSelf sig₀)).instSelf .here = e := by
  have h := Expr.instSelf_prefix_liftSelf (sig₀ := sig₀) (pre₀ := .refl) e
  have h1 : Head.map (Sigs.Prefix.refl (ζ := ζ₀.snoc sig₀)) (Head.here (sig := sig₀)) = .here := by
    change (Head.functor sig₀).map (𝟙 (ζ₀.snoc sig₀)) Head.here = Head.here
    exact (Head.functor sig₀).map_id_apply (ζ₀.snoc sig₀) Head.here
  have h2 : Expr.map Sigs.Prefix.refl e = e := (Expr.functor ℓ n).map_id_apply _ e
  simpa only [Sigs.Prefix.trans, h1, h2] using h

/-- Guard a set so it always lies in `U_ level`. -/
noncomputable def guardU (level : Nat) (A : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in if A ∈ U_ level then A else ∅

theorem guardU_mem_type (level : Nat) (A : ZFSet.{u}) : guardU level A ∈ U_ level := by
  classical
  unfold guardU
  split
  · assumption
  · exact empty_mem_type

theorem guardU_eq_of_mem {level : Nat} {A : ZFSet.{u}} (h : A ∈ U_ level) :
    guardU level A = A := by
  classical
  exact ite_eq_left h

theorem levelOK_mem_type {u₀ l level : Nat}
    (hpos : l ≠ 0) (hle : l ≤ level + 1) (hok : Nat.imax u₀ l ≤ l)
    {A : ZFSet.{u}} (hA : A ∈ S_ u₀) : A ∈ U_ level :=
  mem_type_of_mem_sort (Nat.le_trans (Nat.le_of_imax_le hok hpos) hle) hA

theorem Ctx.proj_instL {ζ : Sigs} {ℓ ℓ' a k : Nat} (ls : Param ℓ → Level ℓ')
    (f : Fin k) (Δ : Ctx ζ ℓ a (a + k)) :
    (Δ.proj f){ls} = (Δ{ls}).proj f := by
  rw [Ctx.proj_eq_entry, Ctx.proj_eq_entry, Ctx.entry_instL]

theorem Ctx.proj_substN {ζ : Sigs} {ℓ a b k : Nat} (σ : Subst ζ ℓ a b)
    (Δ : Ctx ζ ℓ a (a + k)) (f : Fin k) :
    (Δ.substN σ k).proj f = (Δ.proj f).subst (Subst.liftN σ f.val) := by
  induction f using Fin.lastInduction with
  | last k =>
    cases Δ with
    | snoc Δ t => simp [Ctx.substN]
  | cast f ih =>
    cases Δ with
    | snoc Δ t => simpa [Ctx.substN] using ih Δ

theorem SemCtx.append_iff {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {a k : Nat}
    {Γ : Ctx ζ 0 0 a} {Δ : Ctx ζ 0 a (a + k)}
    {γ : Slots.{u} a} {δ : Slots.{u} k} :
    ε[![]] ⊨ Fin.append γ δ : (Γ ++ Δ) ↔
      (ε[![]] ⊨ γ : Γ) ∧
      ∀ f : Fin k, δ f ∈ ε[Fin.append γ (fun g : Fin f.val => δ (g.castLE f.isLt.le))]⟦Δ.proj f⟧ := by
  have hcast {p : Nat} (hp : p < a) :
      (Fin.append γ δ ∘ fun v : Fin p => v.castLE (by omega)) =
      (γ ∘ fun v : Fin p => v.castLE hp.le) := by
    funext v
    change Fin.append γ δ ((v.castLE hp.le).castAdd k) = γ (v.castLE hp.le)
    rw [Fin.append_left]
  have hcastR (f : Fin k) :
      (Fin.append γ δ ∘ fun v : Fin (a + f.val) => v.castLE (by omega)) =
      Fin.append γ (fun g : Fin f.val => δ (g.castLE f.isLt.le)) := by
    funext v
    cases v using Fin.addCases with
    | left p =>
      change Fin.append γ δ (p.castAdd k) = _
      rw [Fin.append_left, Fin.append_left]
    | right g =>
      have h : ((Fin.natAdd a g).castLE (by omega) : Fin (a + k)) = Fin.natAdd a (g.castLE f.isLt.le) := by
        ext; simp
      change Fin.append γ δ ((Fin.natAdd a g).castLE (by omega)) = _
      rw [h, Fin.append_right, Fin.append_right]
  constructor
  · intro h
    refine ⟨fun p => ?_, fun f => ?_⟩
    · have hp := h (p.castAdd k)
      rw [Ctx.get_eq_entry_rename (Γ ++ Δ) (p.castAdd k) p.val (by omega) rfl,
        Ctx.entry_append_left _ _ (Nat.zero_le _) p.isLt (by omega),
        Expr.denote_rename, hcast p.isLt] at hp
      rw [Ctx.get_eq_entry_rename Γ p p.val p.isLt rfl, Expr.denote_rename]
      simpa only [Fin.append_left] using hp
    · have hf := h (Fin.natAdd a f)
      rw [Ctx.get_eq_entry_rename (Γ ++ Δ) (Fin.natAdd a f) (a + f.val) (by omega) rfl,
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (by omega),
        ← Ctx.proj_eq_entry, Expr.denote_rename, hcastR f] at hf
      simpa only [Fin.append_right] using hf
  · rintro ⟨hΓ, hΔ⟩ v
    cases v using Fin.addCases with
    | left p =>
      have hp := hΓ p
      rw [Ctx.get_eq_entry_rename Γ p p.val p.isLt rfl, Expr.denote_rename] at hp
      rw [Ctx.get_eq_entry_rename (Γ ++ Δ) (p.castAdd k) p.val (by omega) rfl,
        Ctx.entry_append_left _ _ (Nat.zero_le _) p.isLt (by omega),
        Expr.denote_rename, hcast p.isLt]
      simpa only [Fin.append_left] using hp
    | right f =>
      have hf := hΔ f
      rw [Ctx.get_eq_entry_rename (Γ ++ Δ) (Fin.natAdd a f) (a + f.val) (by omega) rfl,
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (by omega),
        ← Ctx.proj_eq_entry, Expr.denote_rename, hcastR f]
      simpa only [Fin.append_right] using hf

theorem SemTele.lam_eq_of_proj_eq {ζ₁ ζ₂ : Sigs}
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {a₁ a₂ k : Nat} {Δ₁ : Ctx ζ₁ 0 a₁ (a₁ + k)} {Δ₂ : Ctx ζ₂ 0 a₂ (a₂ + k)}
    {γ₁ : Slots.{u} a₁} {γ₂ : Slots.{u} a₂} {f : Slots.{u} k → ZFSet.{u}}
    (hdom : ∀ (j : Fin k) (δ : Slots.{u} j.val),
      ε₁[Fin.append γ₁ δ]⟦Δ₁.proj j⟧ = ε₂[Fin.append γ₂ δ]⟦Δ₂.proj j⟧) :
    (Ctx.denote ε₁ ![] Δ₁).lam (fun s => f (fun j => s (Fin.natAdd a₁ j))) γ₁ =
    (Ctx.denote ε₂ ![] Δ₂).lam (fun s => f (fun j => s (Fin.natAdd a₂ j))) γ₂ := by
  induction k with
  | zero =>
    cases Δ₁ with
    | nil =>
      cases Δ₂ with
      | nil => exact congrArg f (funext fun j => Fin.elim0 j)
      | snoc Δ _ => exact absurd Δ.le (Nat.not_succ_le_self _)
    | snoc Δ _ => exact absurd Δ.le (Nat.not_succ_le_self _)
  | succ k ih =>
    cases Δ₁ with
    | snoc Δ₁ t₁ =>
      cases Δ₂ with
      | snoc Δ₂ t₂ =>
        change (Ctx.denote ε₁ ![] Δ₁).lam (fun s =>
            Aczel.lam ε₁[s]⟦t₁⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₁ j))) γ₁ =
          (Ctx.denote ε₂ ![] Δ₂).lam (fun s =>
            Aczel.lam ε₂[s]⟦t₂⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₂ j))) γ₂
        have h1 : (Ctx.denote ε₁ ![] Δ₁).lam (fun s =>
              Aczel.lam ε₁[s]⟦t₁⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₁ j))) γ₁ =
            (Ctx.denote ε₁ ![] Δ₁).lam (fun s =>
              Aczel.lam ε₁[Fin.append γ₁ (fun j => s (Fin.natAdd a₁ j))]⟦t₁⟧
                fun x => f (Fin.snoc (fun j => s (Fin.natAdd a₁ j)) x)) γ₁ := by
          apply SemTele.fold_congr (Ctx.denote ε₁ ![] Δ₁) Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) γ₁
          intro s hs
          have hbase : (fun p : Fin a₁ => s (p.castAdd k)) = γ₁ := by
            simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = γ₁)) hs
          have hsEq : Fin.append γ₁ (fun j => s (Fin.natAdd a₁ j)) = s := by
            rw [← hbase]; exact Fin.append_castAdd_natAdd
          rw [hsEq]
          exact Aczel.lam_congr fun x _ => congrArg f (funext fun j => by
            cases j using Fin.lastCases with
            | last => simp [Slots.snoc]
            | cast j => simp [Slots.snoc, Fin.snoc, j.isLt]; rfl)
        have h2 : (Ctx.denote ε₂ ![] Δ₂).lam (fun s =>
              Aczel.lam ε₂[s]⟦t₂⟧ fun x => f (fun j => (s.snoc x) (Fin.natAdd a₂ j))) γ₂ =
            (Ctx.denote ε₂ ![] Δ₂).lam (fun s =>
              Aczel.lam ε₂[Fin.append γ₂ (fun j => s (Fin.natAdd a₂ j))]⟦t₂⟧
                fun x => f (Fin.snoc (fun j => s (Fin.natAdd a₂ j)) x)) γ₂ := by
          apply SemTele.fold_congr (Ctx.denote ε₂ ![] Δ₂) Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) γ₂
          intro s hs
          have hbase : (fun p : Fin a₂ => s (p.castAdd k)) = γ₂ := by
            simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = γ₂)) hs
          have hsEq : Fin.append γ₂ (fun j => s (Fin.natAdd a₂ j)) = s := by
            rw [← hbase]; exact Fin.append_castAdd_natAdd
          rw [hsEq]
          exact Aczel.lam_congr fun x _ => congrArg f (funext fun j => by
            cases j using Fin.lastCases with
            | last => simp [Slots.snoc]
            | cast j => simp [Slots.snoc, Fin.snoc, j.isLt]; rfl)
        rw [h1, h2]
        have hlast (δ : Slots k) : ε₁[Fin.append γ₁ δ]⟦t₁⟧ = ε₂[Fin.append γ₂ δ]⟦t₂⟧ := by
          simpa using hdom (Fin.last k) δ
        have hprev (j : Fin k) (δ : Slots j.val) :
            ε₁[Fin.append γ₁ δ]⟦Ctx.proj j Δ₁⟧ = ε₂[Fin.append γ₂ δ]⟦Ctx.proj j Δ₂⟧ := by
          simpa using hdom j.castSucc δ
        simpa only [hlast] using ih (Δ₁ := Δ₁) (Δ₂ := Δ₂)
          (f := fun δ => Aczel.lam ε₂[Fin.append γ₂ δ]⟦t₂⟧ fun x => f (Fin.snoc δ x)) hprev

theorem SemTele.reachable_iff_of_proj_eq {ζ₁ ζ₂ : Sigs}
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {a₁ a₂ k : Nat} {Δ₁ : Ctx ζ₁ 0 a₁ (a₁ + k)} {Δ₂ : Ctx ζ₂ 0 a₂ (a₂ + k)}
    {γ₁ : Slots.{u} a₁} {γ₂ : Slots.{u} a₂}
    (hdom : ∀ (j : Fin k) (δ : Slots.{u} j.val),
      ε₁[Fin.append γ₁ δ]⟦Δ₁.proj j⟧ = ε₂[Fin.append γ₂ δ]⟦Δ₂.proj j⟧)
    (δ : Slots.{u} k) :
    Reachable (· = γ₁) (Ctx.denote ε₁ ![] Δ₁) (Fin.append γ₁ δ) ↔
    Reachable (· = γ₂) (Ctx.denote ε₂ ![] Δ₂) (Fin.append γ₂ δ) := by
  have hpref {a : Nat} (γ : Slots.{u} a) (j : Fin k) :
      (fun x : Fin (a + j.val) => Fin.append γ δ (x.castLE (by omega))) =
      Fin.append γ (fun g : Fin j.val => δ (g.castLE j.isLt.le)) := by
    funext x
    cases x using Fin.addCases with
    | left p =>
      change Fin.append γ δ (p.castAdd k) = _
      rw [Fin.append_left, Fin.append_left]
    | right g =>
      have h : ((Fin.natAdd a g).castLE (by omega) : Fin (a + k)) = Fin.natAdd a (g.castLE j.isLt.le) := by
        ext; simp
      rw [h, Fin.append_right, Fin.append_right]
  rw [Realizes.denote.reachable_iff, Realizes.denote.reachable_iff]
  constructor <;> rintro ⟨_, hmem⟩
  · refine ⟨by funext p; simp, fun v hv => ?_⟩
    cases v using Fin.addCases with
    | left p => exact absurd p.isLt (Nat.not_lt.mpr hv)
    | right j =>
      have hj := hmem (Fin.natAdd a₁ j) (Nat.le_add_right _ _)
      change Fin.append γ₁ δ (Fin.natAdd a₁ j) ∈
          ε₁[fun x : Fin (a₁ + j.val) => Fin.append γ₁ δ (x.castLE (by omega))]⟦
            Δ₁.entry (Nat.le_add_right _ _) (by omega)⟧ at hj
      rw [← Ctx.proj_eq_entry, hpref γ₁ j] at hj
      change Fin.append γ₂ δ (Fin.natAdd a₂ j) ∈
          ε₂[fun x : Fin (a₂ + j.val) => Fin.append γ₂ δ (x.castLE (by omega))]⟦
            Δ₂.entry (Nat.le_add_right _ _) (by omega)⟧
      rw [← Ctx.proj_eq_entry, hpref γ₂ j, ← hdom j]
      simpa only [Fin.append_right] using hj
  · refine ⟨by funext p; simp, fun v hv => ?_⟩
    cases v using Fin.addCases with
    | left p => exact absurd p.isLt (Nat.not_lt.mpr hv)
    | right j =>
      have hj := hmem (Fin.natAdd a₂ j) (Nat.le_add_right _ _)
      change Fin.append γ₂ δ (Fin.natAdd a₂ j) ∈
          ε₂[fun x : Fin (a₂ + j.val) => Fin.append γ₂ δ (x.castLE (by omega))]⟦
            Δ₂.entry (Nat.le_add_right _ _) (by omega)⟧ at hj
      rw [← Ctx.proj_eq_entry, hpref γ₂ j] at hj
      change Fin.append γ₁ δ (Fin.natAdd a₁ j) ∈
          ε₁[fun x : Fin (a₁ + j.val) => Fin.append γ₁ δ (x.castLE (by omega))]⟦
            Δ₁.entry (Nat.le_add_right _ _) (by omega)⟧
      rw [← Ctx.proj_eq_entry, hpref γ₁ j, hdom j]
      simpa only [Fin.append_right] using hj

theorem SemTele.mem_pi_of_proj_eq {ζ₁ ζ₂ : Sigs}
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {a₁ a₂ k : Nat} {Δ₁ : Ctx ζ₁ 0 a₁ (a₁ + k)} {Δ₂ : Ctx ζ₂ 0 a₂ (a₂ + k)}
    {γ₁ : Slots.{u} a₁} {γ₂ : Slots.{u} a₂}
    {cod₁ : Dom.{u} (a₁ + k)} {cod₂ : Dom.{u} (a₂ + k)} {fn : ZFSet.{u}}
    (hdom : ∀ (j : Fin k) (δ : Slots.{u} j.val),
      ε₁[Fin.append γ₁ δ]⟦Δ₁.proj j⟧ = ε₂[Fin.append γ₂ δ]⟦Δ₂.proj j⟧)
    (hcod : ∀ δ : Slots.{u} k,
      Reachable (· = γ₁) (Δ₁.denote ε₁ ![]) (Fin.append γ₁ δ) →
      Aczel.apps fn δ ∈ cod₁ (Fin.append γ₁ δ) →
      Aczel.apps fn δ ∈ cod₂ (Fin.append γ₂ δ))
    (hfn : fn ∈ (Δ₁.denote ε₁ ![]).pi cod₁ γ₁) :
    fn ∈ (Δ₂.denote ε₂ ![]).pi cod₂ γ₂ := by
  have hid := (SemTele.lamAt_id (Ctx.denote ε₁ ![] Δ₁) cod₁ γ₁ fn hfn).symm
  simp only [SemTele.lamAt, SemTele.foldAt, SemTele.app_eq_apps] at hid
  change fn = (Ctx.denote ε₁ ![] Δ₁).lam (fun final => Aczel.apps fn fun f => final (Fin.natAdd a₁ f)) γ₁ at hid
  rw [hid, SemTele.lam_eq_of_proj_eq hdom (f := fun δ => Aczel.apps fn δ)]
  refine Reachable.lam_mem_pi (reach := (· = γ₂)) (fun s hs => ?_) γ₂ rfl
  let δ : Slots k := fun j => s (Fin.natAdd a₂ j)
  have hbase : (fun p : Fin a₂ => s (p.castAdd k)) = γ₂ := by
    simpa [Fin.castAdd, Fin.castLE] using Reachable.base (reach := (· = γ₂)) hs
  have hsEq : Fin.append γ₂ δ = s := by
    rw [← hbase]; exact Fin.append_castAdd_natAdd
  rw [← hsEq] at hs ⊢
  have hs1 : Reachable (· = γ₁) (Δ₁.denote ε₁ ![]) (Fin.append γ₁ δ) :=
    (SemTele.reachable_iff_of_proj_eq hdom δ).mpr hs
  have happ : Aczel.apps fn δ ∈ cod₁ (Fin.append γ₁ δ) := by
    have h := Reachable.apps_mem_of_base hs1 (fun p => by simp) hfn
    simpa only [Fin.append_right] using h
  simpa only [Fin.append_right] using hcod δ hs1 happ

theorem SemCtx.reachable_denote {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {a k : Nat}
    {Γ : Ctx ζ 0 0 a} {Δ : Ctx ζ 0 a (a + k)}
    {γ : Slots.{u} a} {δ : Slots.{u} k}
    (h : ε[![]] ⊨ Fin.append γ δ : (Γ ++ Δ)) :
    Reachable (· = γ) (Δ.denote ε ![]) (Fin.append γ δ) :=
  Realizes.denote.reachable_of_semCtx (Γ := Γ) (Fin.append γ δ) h (by funext p; simp)

/-- Two atom interpretations agreeing on everything except `.ctor .here` and `.recr .here`
agree on any expression with `NoSelfCtorRecr`. -/
theorem Expr.denote_eq_of_noSelfCtorRecr {ζ₀ : Sigs} {ι : IndSig}
    {ε₁ ε₂ : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}}
    (hconst : ∀ {kind nlevels} (η : Head (ζ₀.snoc (.inductive ι)) (.const kind nlevels)) ls,
      ε₁ (.const η ls) = ε₂ (.const η ls))
    (hind : ∀ {ι'} (η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')) s ls vps vis,
      ε₁ (.ind η s ls vps vis) = ε₂ (.ind η s ls vps vis))
    (hctor : ∀ {ι'} (η : Head ζ₀ (.inductive ι')) s c ls vps vfds vrecFds,
      ε₁ (.ctor (.there η) s c ls vps vfds vrecFds) =
      ε₂ (.ctor (.there η) s c ls vps vfds vrecFds))
    (hrecr : ∀ {ι'} (η : Head ζ₀ (.inductive ι')) s ls l vps vms vmins vis vmaj,
      ε₁ (.recr (.there η) s ls l vps vms vmins vis vmaj) =
      ε₂ (.recr (.there η) s ls l vps vms vmins vis vmaj))
    (hquot : ∀ (η : Head (ζ₀.snoc (.inductive ι)) .quot) l α r,
      ε₁ (.quot η l α r) = ε₂ (.quot η l α r))
    (hquotMk : ∀ (η : Head (ζ₀.snoc (.inductive ι)) .quot) l α r a,
      ε₁ (.quotMk η l α r a) = ε₂ (.quotMk η l α r a))
    (hquotLift : ∀ (η : Head (ζ₀.snoc (.inductive ι)) .quot) l₁ l₂ α r β f h a,
      ε₁ (.quotLift η l₁ l₂ α r β f h a) = ε₂ (.quotLift η l₁ l₂ α r β f h a))
    (hquotInd : ∀ (η : Head (ζ₀.snoc (.inductive ι)) .quot) l α r β f a,
      ε₁ (.quotInd η l α r β f a) = ε₂ (.quotInd η l α r β f a))
    {ℓ n : Nat} {e : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hno : e.NoSelfCtorRecr) (ls : Fin ℓ → Level 0) (γ : Slots.{u} n) :
    ε₁[γ]⟦e{ls}⟧ = ε₂[γ]⟦e{ls}⟧ := by
  induction e with
  | var _ => rfl
  | sort _ => rfl
  | const η ls' => exact hconst η _
  | ind η s ls' ps is ihp ihi =>
      obtain ⟨hps, his⟩ := hno
      simp only [Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
      rw [show (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ from
            funext fun p => ihp p (hps p) γ,
          show (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ from
            funext fun i => ihi i (his i) γ]
      exact hind η s _ _ _
  | ctor η s c ls' ps fds recFds ihp ihf ihr =>
      cases η with
      | here => exact hno.elim
      | there η₀ =>
        obtain ⟨hps, hfds, hrecs⟩ := hno
        simp only [Expr.inst_ctor, Expr.denote, InstLevel.inst_apply]
        rw [show (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ from
              funext fun p => ihp p (hps p) γ,
            show (fun f => ε₁[γ]⟦(fds f){ls}⟧) = fun f => ε₂[γ]⟦(fds f){ls}⟧ from
              funext fun f => ihf f (hfds f) γ,
            show (fun r => ε₁[γ]⟦(recFds r){ls}⟧) = fun r => ε₂[γ]⟦(recFds r){ls}⟧ from
              funext fun r => ihr r (hrecs r) γ]
        exact hctor η₀ s c _ _ _ _
  | recr η s ls' l ps ms mins is maj ihp ihm ihmin ihi ihmaj =>
      cases η with
      | here => exact hno.elim
      | there η₀ =>
        obtain ⟨hps, hms, hmins, his, hmaj⟩ := hno
        simp only [Expr.inst_recr, Expr.denote, InstLevel.inst_apply]
        rw [show (fun p => ε₁[γ]⟦(ps p){ls}⟧) = fun p => ε₂[γ]⟦(ps p){ls}⟧ from
              funext fun p => ihp p (hps p) γ,
            show (fun t => ε₁[γ]⟦InstLevel.inst ls ms t⟧) = fun t => ε₂[γ]⟦InstLevel.inst ls ms t⟧ from
              funext fun t => ihm t (hms t) γ,
            show (fun t c => ε₁[γ]⟦(mins t c){ls}⟧) = fun t c => ε₂[γ]⟦(mins t c){ls}⟧ from
              funext fun t => funext fun c => ihmin t c (hmins t c) γ,
            show (fun i => ε₁[γ]⟦(is i){ls}⟧) = fun i => ε₂[γ]⟦(is i){ls}⟧ from
              funext fun i => ihi i (his i) γ,
            ihmaj hmaj γ]
        exact hrecr η₀ s _ _ _ _ _ _ _
  | quot η l α r ihα ihr =>
      obtain ⟨hα, hr⟩ := hno
      simp only [Expr.inst_quot, Expr.denote, ihα hα γ, ihr hr γ]
      exact hquot η _ _ _
  | quotMk η l α r a ihα ihr iha =>
      obtain ⟨hα, hr, ha⟩ := hno
      simp only [Expr.inst_quotMk, Expr.denote, ihα hα γ, ihr hr γ, iha ha γ]
      exact hquotMk η _ _ _ _
  | quotLift η l₁ l₂ α r β f h' a ihα ihr ihβ ihf ihh iha =>
      obtain ⟨hα, hr, hβ, hf, hh, ha⟩ := hno
      simp only [Expr.inst_quotLift, Expr.denote,
        ihα hα γ, ihr hr γ, ihβ hβ γ, ihf hf γ, ihh hh γ, iha ha γ]
      exact hquotLift η _ _ _ _ _ _ _ _
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
      obtain ⟨hα, hr, hβ, hf, ha⟩ := hno
      simp only [Expr.inst_quotInd, Expr.denote,
        ihα hα γ, ihr hr γ, ihβ hβ γ, ihf hf γ, iha ha γ]
      exact hquotInd η _ _ _ _ _ _
  | app f a ihf iha =>
      obtain ⟨hf, ha⟩ := hno
      change Aczel.app ε₁[γ]⟦f{ls}⟧ ε₁[γ]⟦a{ls}⟧ = Aczel.app ε₂[γ]⟦f{ls}⟧ ε₂[γ]⟦a{ls}⟧
      rw [ihf hf γ, iha ha γ]
  | lam t b iht ihb =>
      obtain ⟨ht, hb⟩ := hno
      simp only [Expr.inst_lam, Expr.denote, iht ht γ]
      exact Aczel.lam_congr fun x _ => ihb hb (γ.snoc x)
  | forallE t b iht ihb =>
      obtain ⟨ht, hb⟩ := hno
      simp only [Expr.inst_forallE, Expr.denote, iht ht γ]
      exact Aczel.pi_congr fun x _ => ihb hb (γ.snoc x)
  | letE t v b iht ihv ihb =>
      obtain ⟨_, hv, hb⟩ := hno
      simp only [Expr.inst_letE, Expr.denote, ihv hv γ]
      exact ihb hb (γ.snoc _)

/-- Semantic constructor introduction directly from `Inductive.PublicSound`. -/
theorem Inductive.PublicSound.ctor_mem {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (hpub : Inductive.PublicSound E ε η ls)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vps : Slots.{u} ι.nparams) (vfds : Slots.{u} (ι.ctors s c).nfields)
    (vrecFds : Slots.{u} (ι.ctors s c).nrecFields)
    (hctx : ε[![]] ⊨ Fin.append vps vfds :
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls})
    (hrec : ∀ r, vrecFds r ∈ ε[Fin.append vps vfds]⟦(((E.get η).block.ctors s c).recursive r).instantiatedType
      (E.get η).block η ls (fun p => .var (p.castAdd _)) Subst.id⟧) :
    ε (.ctor η s c ls vps vfds vrecFds) ∈
      ε (.ind η s ls vps (fun i =>
        ε[Fin.append vps vfds]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧)) := by
  have hatoms : AtomsMap (𝟙 ζ) ε ε :=
    funext fun a => congrArg ε ((Atom.functor _).map_id_apply _ a)
  have hrules := hpub.rules .refl hatoms
  have hη : η.map (Env.Prefix.refl (E := E)).sigs = η := (Head.functor _).map_id_apply _ η
  rw [hη] at hrules
  rw [Ctx.instL_append, SemCtx.append_iff] at hctx
  obtain ⟨hvps, hord⟩ := hctx
  let nOrd := (ι.ctors s c).nfields
  let nRec := (ι.ctors s c).nrecFields
  let γ : Slots (ι.nparams + nOrd + nRec) := Fin.append (Fin.append vps vfds) vrecFds
  let ps : Fin ι.nparams → Expr ζ 0 (ι.nparams + nOrd + nRec) :=
    fun p => .var ((p.castAdd nOrd).castAdd nRec)
  let fds : Fin nOrd → Expr ζ 0 (ι.nparams + nOrd + nRec) :=
    fun f => .var ((Fin.natAdd ι.nparams f).castAdd nRec)
  let recFds : Fin nRec → Expr ζ 0 (ι.nparams + nOrd + nRec) :=
    fun r => .var (Fin.natAdd (ι.nparams + nOrd) r)
  have hps_val : (fun p => ε[γ]⟦ps p⟧) = vps := by
    funext p; simp [Expr.denote, ps, γ]
  have hfds_val : (fun f => ε[γ]⟦fds f⟧) = vfds := by
    funext f; simp [Expr.denote, fds, γ]
  have hrec_val : (fun r => ε[γ]⟦recFds r⟧) = vrecFds := by
    funext r; simp [Expr.denote, recFds, γ]
  have happ_val : (fun v => ε[γ]⟦Fin.append ps fds v⟧) = Fin.append vps vfds := by
    funext v
    cases v using Fin.addCases with
    | left p =>
      simp only [Fin.append_left, Expr.denote, ps, γ]
      exact (Fin.append_left vps vfds p).symm
    | right f =>
      simp only [Fin.append_right, Expr.denote, fds, γ, Fin.append_left]
  have hctor := hrules.ctor (n := ι.nparams + nOrd + nRec) (γ := γ) (s := s) (c := c)
    (ps₁ := ps) (ps₂ := ps) (fds₁ := fds) (fds₂ := fds) (recFds₁ := recFds) (recFds₂ := recFds)
    (fun p => ⟨rfl, by
      rw [← Inductive.paramType_eq_get_subst, Ctx.get_instL, Expr.denote_subst, hps_val]
      simpa only [ps, γ, Expr.denote, Fin.append_left] using hvps p⟩)
    (fun f => ⟨rfl, by
      rw [Expr.denote_subst]
      have hf := hord f
      rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTele, Ctor.ordinaryTeleAux_entry] at hf
      have hsub : (fun v : Fin (ι.nparams + f.val) =>
          ε[γ]⟦Fin.append ps (fun prev : Fin f.val => fds (prev.castLE f.isLt.le)) v⟧) =
          Fin.append vps (fun prev : Fin f.val => vfds (prev.castLE f.isLt.le)) := by
        funext v
        cases v using Fin.addCases with
        | left p => simp [Expr.denote, ps, γ]
        | right g => simp [Expr.denote, fds, γ]
      rw [hsub]
      simpa only [fds, γ, Expr.denote, Fin.append_left, Fin.append_right, Fin.castLE_refl] using hf⟩)
    (fun r => ⟨rfl, by
      have hr := hrec r
      have hsub := Expr.denote_subst (ε := ε) (ν := ![]) γ (Fin.append ps fds)
        ((((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls
          (fun p => .var (p.castAdd nOrd)) Subst.id)
      rw [happ_val] at hsub
      have hinst : ((((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls
          (fun p => .var (p.castAdd nOrd)) Subst.id).subst (Fin.append ps fds) =
          (((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls
            ps (Fin.append ps fds) := by
        rw [RecField.instantiatedType_subst]
        congr 1
        · funext p; simp
      rw [hinst] at hsub
      rw [hsub]
      simpa only [recFds, γ, Expr.denote, Fin.append_right] using hr⟩)
  have hmem := hctor.mem
  simp only [Expr.denote, hps_val] at hmem
  rw [hfds_val, hrec_val] at hmem
  have htgt : (fun i => ε[γ]⟦((E.get η).block.ctors s c).targetIndex ls ps fds i⟧) =
      (fun i => ε[Fin.append vps vfds]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧) := by
    funext i
    rw [Ctor.targetIndex, Expr.denote_subst, happ_val]
  rw [htgt] at hmem
  exact hmem

/-! ## Section 1: Semantic nested-inductive admission (`Inductive.NestedSupported`) -/

section NestedSupportedDefs

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}

/-- A container state in the closed positive presentation graph of a nested inductive block `I`. -/
structure NestedState (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) where
  sig : IndSig
  head : Head ζ₀ (.inductive sig)
  sort : Fin sig.nsorts
  levels : Fin sig.nlevels → Level ι.nlevels
  params : Fin sig.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams

/-- Container state corresponding to auxiliary sort `a` of `I`. -/
def NestedState.ofAux (I : Inductive ζ₀ ι) (a : Fin ι.nnested) : NestedState E₀ I where
  sig := (I.auxSorts a).containerSig
  head := (I.auxSorts a).head
  sort := (I.auxSorts a).sort
  levels := (I.auxSorts a).levels
  params := (I.auxSorts a).params

/-- Substitute `st`'s levels and parameters (lifted over `k` local variables) into an expression
from `E₀` in scope `st.sig.nparams + k`. -/
def NestedState.substParams (st : NestedState E₀ I) {k : Nat}
    (e : Expr ζ₀ st.sig.nlevels (st.sig.nparams + k)) :
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k) :=
  (e.map (.step .refl)){st.levels}.subst (Subst.liftN st.params k)

/-- Substitute `st`'s levels and parameters lifted over `k₁` then `k₂` local variables. -/
def NestedState.substParams₂ (st : NestedState E₀ I) {k₁ k₂ : Nat}
    (e : Expr ζ₀ st.sig.nlevels (st.sig.nparams + k₁ + k₂)) :
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k₁ + k₂) :=
  (e.map (.step .refl)){st.levels}.subst (Subst.liftN (Subst.liftN st.params k₁) k₂)

/-- Ordinary-field context of constructor `c` of state `st` at prefix length `k`,
in `E₀.snoc (.inductive I)`. -/
def NestedState.ctorOrdCtx (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort))
    (k : Nat) (hk : k ≤ (st.sig.ctors st.sort c).nfields) :
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + k) :=
  let I_st := (E₀.get st.head).block
  I.params.map (.step (sig := .inductive ι) .refl) ++
    Ctx.substN st.params k ((((I_st.ctors st.sort c).ordinaryTeleAux k hk).map (.step .refl)){st.levels})

/-- Variable-avoidance mask over `ι.nparams + k + extra` that forbids every earlier ordinary field
marked as a child by `isChild`. -/
def childAvoidMask {nOrd : Nat} (isChild : Fin nOrd → Bool)
    (k extra : Nat) (hk : k ≤ nOrd) : Fin (ι.nparams + k + extra) → Bool :=
  fun v =>
    if h1 : ι.nparams ≤ v.val then
      if h2 : v.val < ι.nparams + k then
        isChild ⟨v.val - ι.nparams, by omega⟩
      else false
    else false

/-- Every binder in telescope `Δ` avoids all child fields before `k`. -/
def TeleAvoidsChild {nOrd : Nat} (isChild : Fin nOrd → Bool)
    (k : Nat) (hk : k ≤ nOrd) {arity : Nat}
    (Δ : Ctx ζ₀ ι.nlevels (ι.nparams + k) (ι.nparams + k + arity)) : Prop :=
  ∀ j : Fin arity, (Δ.proj j).avoidsVar (childAvoidMask (ι := ι) isChild k j.val hk)

/-- Number of indices of a positive child target (either primary sort of `I` or state in `S`). -/
def NestedTarget.nindices {nStates : Nat} (S : Fin nStates → NestedState E₀ I) :
    Sum (Fin ι.nsorts) (Fin nStates) → Nat
  | .inl s' => ι.nindices s'
  | .inr k' => (S k').sig.nindices (S k').sort

/-- Whether a positive child target can have constructors (is live). -/
def NestedTarget.isLive {nStates : Nat} (S : Fin nStates → NestedState E₀ I) :
    Sum (Fin ι.nsorts) (Fin nStates) → Prop
  | .inl _ => True
  | .inr k' => 0 < (S k').sig.nctors (S k').sort

/-- Syntactic target sort expression of a positive child field in `E₀.snoc (.inductive I)`. -/
def NestedTarget.sortExpr {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (k arity : Nat) (tgt : Sum (Fin ι.nsorts) (Fin nStates))
    (is₀ : Fin (NestedTarget.nindices S tgt) → Expr ζ₀ ι.nlevels (ι.nparams + k + arity)) :
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k + arity) :=
  match tgt with
  | .inl s' =>
      .ind .here s' Level.param (fun p => .var ⟨p.val, by omega⟩) (fun i => (is₀ i).map (.step .refl))
  | .inr k' =>
      .ind (.there (S k').head) (S k').sort (S k').levels
        (fun q => ((S k').params q).wkN k |>.wkN arity)
        (fun i => (is₀ i).map (.step .refl))

/-- Positive child ordinary field specification for field `f` of constructor `(st, c)`. -/
structure NestedPosField {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort))
    (isChild : Fin (st.sig.ctors st.sort c).nfields → Bool)
    (f : Fin (st.sig.ctors st.sort c).nfields) where
  arity : Nat
  tele : Ctx ζ₀ ι.nlevels (ι.nparams + f.val) (ι.nparams + f.val + arity)
  teleAvoids : TeleAvoidsChild (ι := ι) isChild f.val (Nat.le_of_lt f.isLt) tele
  target : Sum (Fin ι.nsorts) (Fin nStates)
  indices : Fin (NestedTarget.nindices S target) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + arity)
  indicesAvoids : ∀ i, (indices i).avoidsVar (childAvoidMask (ι := ι) isChild f.val arity (Nat.le_of_lt f.isLt))
  conv : TypeEqNoRec E₀ I (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
    (st.substParams (((E₀.get st.head).block.ctors st.sort c).ordinary f).type)
    (Ctx.pi (NestedTarget.sortExpr S f.val arity target indices)
      (tele.map (.step .refl)))
  teleSmall : NestedTarget.isLive S target →
    TeleWFNoRec E₀ I I.LevelOK (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
      (tele.map (.step .refl))

/-- Target state matching a recursive field `r` of container constructor `(st, c)`. -/
def NestedRecTargetMatches {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort))
    (r : Fin (st.sig.ctors st.sort c).nrecFields) (k' : Fin nStates) : Prop :=
  let I_st := (E₀.get st.head).block
  match (st.sig.ctors st.sort c).recursiveTarget r with
  | .inl s₁ => S k' = ⟨st.sig, st.head, s₁, st.levels, st.params⟩
  | .inr a₁ =>
      let aux₁ := I_st.auxSorts a₁
      S k' = ⟨aux₁.containerSig, aux₁.head, aux₁.sort, I_st.auxLevels a₁ st.levels,
        fun q => (((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params⟩

/-- Positive-presentation certificate for one constructor `c` of container state `st`. -/
structure NestedCtorValid {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort)) where
  isChild : Fin (st.sig.ctors st.sort c).nfields → Bool
  ordNonChild : ∀ (f : Fin (st.sig.ctors st.sort c).nfields), isChild f = false →
    ∃ ty₀ : Expr ζ₀ ι.nlevels (ι.nparams + f.val),
      TypeEqNoRec E₀ I (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
        (st.substParams (((E₀.get st.head).block.ctors st.sort c).ordinary f).type)
        (ty₀.map (.step .refl)) ∧
      ty₀.avoidsVar (childAvoidMask (ι := ι) isChild f.val 0 (Nat.le_of_lt f.isLt))
  ordChild : ∀ (f : Fin (st.sig.ctors st.sort c).nfields), isChild f = true →
    NestedPosField (E₀ := E₀) (I := I) S st c isChild f
  targetNoHere : ∀ i : Fin (st.sig.nindices st.sort),
    ∃ ti₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields),
      st.substParams (((E₀.get st.head).block.ctors st.sort c).targetIndices i) = ti₀.map (.step .refl)
  recTeleNoHere : ∀ (r : Fin (st.sig.ctors st.sort c).nrecFields)
      (j : Fin ((st.sig.ctors st.sort c).recursiveArity r)),
    ∃ b₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields + j.val),
      st.substParams₂ ((((E₀.get st.head).block.ctors st.sort c).recursive r).tele.proj j) =
        b₀.map (.step .refl) ∧
      b₀.avoidsVar (childAvoidMask (ι := ι) isChild (st.sig.ctors st.sort c).nfields j.val le_rfl)
  recIdxNoHere : ∀ (r : Fin (st.sig.ctors st.sort c).nrecFields)
      (i : Fin (st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r))),
    ∃ r₀ : Expr ζ₀ ι.nlevels
        (ι.nparams + (st.sig.ctors st.sort c).nfields + (st.sig.ctors st.sort c).recursiveArity r),
      st.substParams₂ (((((E₀.get st.head).block.ctors st.sort c).recursive r).indices i).instSelf st.head) =
        r₀.map (.step .refl)
  recTarget : ∀ r : Fin (st.sig.ctors st.sort c).nrecFields,
    ∃ k' : Fin nStates, NestedRecTargetMatches S st c r k'

/-- Positive-presentation certificate for one container state `st` in `S`. -/
structure NestedStateValid {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) where
  paramsUniform : ∀ q, (st.params q).SelfUniform le_rfl
  paramsTyping : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl))
    (st.params q) (st.params q)
    (((E₀.snoc (.inductive I)).get (.there st.head)).block.paramType st.levels st.params q)
  levelPos : 0 < st.sig.nctors st.sort →
    Level.succ .zero ≤ (E₀.get st.head).block.level{st.levels}
  levelLe : 0 < st.sig.nctors st.sort →
    (E₀.get st.head).block.level{st.levels} ≤ I.level
  ctors : ∀ c : Fin (st.sig.nctors st.sort), NestedCtorValid (E₀ := E₀) (I := I) S st c

/-- Semantic admission certificate for a genuinely nested inductive block `I` over `E₀`,
sufficient to construct a set-theoretic model in `Env.Model.addNestedInductive`. -/
structure Inductive.NestedSupported (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) : Prop where
  levelPos : Level.succ .zero ≤ I.level
  ordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level
  recSmall : ∀ s c r,
    TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele
  recIdxNoHere : ∀ s c r i,
    ∃ e₀ : Expr ζ₀ ι.nlevels
        (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)
  graph : ∃ (nStates : Nat) (S : Fin nStates → NestedState E₀ I)
      (auxIdx : Fin ι.nnested → Fin nStates)
      (_ : ∀ k, NestedStateValid (E₀ := E₀) (I := I) S (S k)),
      ∀ a, S (auxIdx a) = NestedState.ofAux I a

end NestedSupportedDefs

/-! ## Section 2: Candidate family atoms, container fibres, and monotonicity -/

namespace NestedModel

section FixedParams

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
  (m : Env.Model.{u} E₀) (hE₀ : EnvWF E₀) (hB : InductiveBlockWF E₀ I)
  {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
  (hvalid : ∀ k, NestedStateValid (E₀ := E₀) (I := I) S (S k))
  (ls : Fin ι.nlevels → Level 0) (vps : Slots.{u} ι.nparams)
  (level : Nat) (hlevel : I.level{ls}.eval ![] = level + 1)

/-- Candidate atom assignment extending `m.atoms` with a single parameter-fixed table `X` for
`.ind .here _ ls vps _`, guarded so every fibre unconditionally lies in `U_ level = S_ (level + 1)`. -/
noncomputable def candAtoms (X : ZFSet.{u}) : Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u} :=
  open Classical in
  atomBelow m.atoms fun
    | .ind .here s ls' vps' vis' =>
        if ls' = ls ∧ vps' = vps ∧ fibreOp X (sortKey s.val (encode vis')) ∈ U_ level then
          fibreOp X (sortKey s.val (encode vis'))
        else ∅
    | _ => ∅

theorem candAtoms_map (X : ZFSet.{u}) :
    AtomsMap (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι)) m.atoms (candAtoms m ls vps level X) :=
  atomBelow.map m.atoms _

include hlevel in
theorem candAtoms_hself (X : ZFSet.{u}) :
    ∀ s ls' vps' vis',
      candAtoms m ls vps level X (.ind .here s ls' vps' vis') ∈ S_ (I.level{ls'}.eval ![]) := by
  classical
  intro s ls' vps' vis'
  change (if ls' = ls ∧ vps' = vps ∧ fibreOp X (sortKey s.val (encode vis')) ∈ U_ level then
    fibreOp X (sortKey s.val (encode vis')) else ∅) ∈ S_ (I.level{ls'}.eval ![])
  split
  · rename_i h
    obtain ⟨rfl, rfl, hmem⟩ := h
    rw [hlevel]
    exact hmem
  · cases I.level{ls'}.eval ![] with
    | zero => exact falsum_mem_truth
    | succ d => exact empty_mem_type

theorem candAtoms_here_of_mem {X : ZFSet.{u}} (s : Fin ι.nsorts) (vis : Slots (ι.nindices s))
    (hmem : fibreOp X (sortKey s.val (encode vis)) ∈ U_ level) :
    candAtoms m ls vps level X (.ind .here s ls vps vis) = fibreOp X (sortKey s.val (encode vis)) := by
  classical
  change (if ls = ls ∧ vps = vps ∧ fibreOp X (sortKey s.val (encode vis)) ∈ U_ level then
    fibreOp X (sortKey s.val (encode vis)) else ∅) = _
  exact ite_eq_left ⟨rfl, rfl, hmem⟩

/-- Parameter tuple of container state `S k` under candidate table `X`. -/
noncomputable def stateParams (k : Fin nStates) (X : ZFSet.{u}) : Slots.{u} (S k).sig.nparams :=
  fun q => (candAtoms m ls vps level X)[vps]⟦((S k).params q){ls}⟧

/-- Container fibre of state `S k` at indices `vis` under candidate table `X`. -/
noncomputable def stateFibre (k : Fin nStates) (X : ZFSet.{u})
    (vis : Slots.{u} ((S k).sig.nindices (S k).sort)) : ZFSet.{u} :=
  m.atoms (.ind (S k).head (S k).sort ((S k).levels{ls}) (stateParams m S ls vps level k X) vis)

/-- Denotation of `st.substParams e` at `Fin.append vps vfds` under `candAtoms X` reduces to
`m.atoms` at `Fin.append (stateParams k X) vfds`. -/
theorem denote_substParams (k : Fin nStates) (X : ZFSet.{u}) {n : Nat}
    (e : Expr ζ₀ (S k).sig.nlevels ((S k).sig.nparams + n)) (vfds : Slots.{u} n) :
    (candAtoms m ls vps level X)[Fin.append vps vfds]⟦((S k).substParams e){ls}⟧ =
      m.atoms[Fin.append (stateParams m S ls vps level k X) vfds]⟦e{(S k).levels{ls}}⟧ := by
  unfold NestedState.substParams
  rw [Expr.instL_subst, Subst.instL_liftN, Expr.denote_substLiftN_append,
    ← Expr.map_instL, ← Expr.map_instL,
    Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Expr.instL_instL]
  rfl

/-- Denotation of `st.substParams₂ e` at `Fin.append (Fin.append vps vfds) vd` under `candAtoms X`. -/
theorem denote_substParams₂ (k : Fin nStates) (X : ZFSet.{u}) {k₁ k₂ : Nat}
    (e : Expr ζ₀ (S k).sig.nlevels ((S k).sig.nparams + k₁ + k₂))
    (vfds : Slots.{u} k₁) (vd : Slots.{u} k₂) :
    (candAtoms m ls vps level X)[Fin.append (Fin.append vps vfds) vd]⟦((S k).substParams₂ e){ls}⟧ =
      m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) vd]⟦e{(S k).levels{ls}}⟧ := by
  unfold NestedState.substParams₂
  rw [Expr.instL_subst, Subst.instL_liftN, Subst.instL_liftN,
    Expr.denote_substLiftN_append,
    show (fun v => (candAtoms m ls vps level X)[Fin.append vps vfds]⟦Subst.liftN ((S k).params{ls}) k₁ v⟧) =
        Fin.append (stateParams m S ls vps level k X) vfds from by
      funext v
      have h := Expr.denote_substLiftN_append (ε := candAtoms m ls vps level X) (ν := ![])
        vps ((S k).params{ls}) vfds (.var v)
      simp only [Expr.subst, Expr.denote, InstLevel.inst_apply] at h
      exact h,
    ← Expr.map_instL, ← Expr.map_instL,
    Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Expr.instL_instL]

include hvalid hlevel in
/-- `stateParams k X` always satisfies `(S k)`'s parameter telescope in `m.atoms`, assuming `vps`
satisfies `I.params{ls}`. -/
theorem stateParams_semCtx (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (X : ZFSet.{u}) :
    m.atoms[![]] ⊨ stateParams m S ls vps level k X :
      ((E₀.get (S k).head).block.params){(S k).levels{ls}} := by
  have hvps' : (candAtoms m ls vps level X)[![]] ⊨ vps : (I.params.map (.step .refl)){ls} := by
    intro v
    rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL,
      Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)]
    simpa only [Ctx.get_instL] using hvps v
  intro q
  have hty := soundness_noRec m (candAtoms_map m ls vps level X)
    (candAtoms_hself m ls vps level hlevel X)
    (((hvalid k).paramsTyping q).instLevel ls) vps hvps'
  have hmem := hty.mem
  simp only [Inductive.paramType_instL] at hmem
  have hblk : ((E₀.snoc (.inductive I)).get (.there (S k).head)).block =
      (E₀.get (S k).head).block.map (.step .refl) := by
    rw [Env.get, Entry.block_map]
  rw [hblk, ← Inductive.paramType_eq_get_subst, Ctx.get_instL] at hmem
  simp only [Inductive.map] at hmem
  rw [← Ctx.map_instL, Ctx.get_map, Expr.denote_subst,
    Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)] at hmem
  simp only [InstLevel.inst_apply] at hmem
  exact hmem

/-- Lifting a `SemCtx` for `I_st.params ++ ordTeleAux k` in `m.atoms` to `ctorOrdCtx` in `candAtoms X`. -/
theorem ctorOrdCtx_semCtx (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    (k : Fin nStates) (X : ZFSet.{u})
    (c : Fin ((S k).sig.nctors (S k).sort))
    {len : Nat} (hlen : len ≤ ((S k).sig.ctors (S k).sort c).nfields)
    (vfds : Slots.{u} len)
    (hord : m.atoms[![]] ⊨ Fin.append (stateParams m S ls vps level k X) vfds :
      ((E₀.get (S k).head).block.params ++
        (((E₀.get (S k).head).block.ctors (S k).sort c).ordinaryTeleAux len hlen)){(S k).levels{ls}}) :
    (candAtoms m ls vps level X)[![]] ⊨ Fin.append vps vfds :
      ((S k).ctorOrdCtx c len hlen){ls} := by
  rw [Ctx.instL_append, SemCtx.append_iff] at hord
  rw [NestedState.ctorOrdCtx, Ctx.instL_append, SemCtx.append_iff]
  refine ⟨fun p => ?_, fun f => ?_⟩
  · rw [← Ctx.get_instL, Ctx.get_map, ← Expr.map_instL,
      Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Ctx.get_instL]
    exact hvps p
  · have hf := hord.2 f
    rw [← Ctx.proj_instL, Ctx.proj_substN, ← Ctx.proj_instL, ← Ctx.map_proj,
      Expr.instL_subst, Subst.instL_liftN, Expr.denote_substLiftN_append,
      ← Expr.map_instL, ← Expr.map_instL,
      Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X), Expr.instL_instL]
    simp only [Ctx.proj_instL, InstLevel.inst_apply]
    exact hf

/-- Evaluating `NestedTarget.sortExpr` under `candAtoms X`. -/
theorem denote_targetSortExpr (k₁ arity : Nat) (tgt : Sum (Fin ι.nsorts) (Fin nStates))
    (is₀ : Fin (NestedTarget.nindices S tgt) → Expr ζ₀ ι.nlevels (ι.nparams + k₁ + arity))
    (X : ZFSet.{u}) (vfds : Slots.{u} k₁) (vd : Slots.{u} arity) :
    (candAtoms m ls vps level X)[Fin.append (Fin.append vps vfds) vd]⟦
      (NestedTarget.sortExpr S k₁ arity tgt is₀){ls}⟧ =
    match tgt with
    | .inl s' =>
        candAtoms m ls vps level X (.ind .here s' ls vps
          (fun i => m.atoms[Fin.append (Fin.append vps vfds) vd]⟦(is₀ i){ls}⟧))
    | .inr k' =>
        stateFibre m S ls vps level k' X
          (fun i => m.atoms[Fin.append (Fin.append vps vfds) vd]⟦(is₀ i){ls}⟧) := by
  cases tgt with
  | inl s' =>
    simp only [NestedTarget.sortExpr, Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
    have hls : InstLevel.inst ls (Level.param (ℓ := ι.nlevels)) = ls := funext fun _ => rfl
    have hvps' : (fun p : Fin ι.nparams =>
        (candAtoms m ls vps level X)[Fin.append (Fin.append vps vfds) vd]⟦
          (Expr.var ⟨p.val, by omega⟩ : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k₁ + arity)){ls}⟧) = vps := by
      funext p
      have hidx : (⟨p.val, by omega⟩ : Fin (ι.nparams + k₁ + arity)) = (p.castAdd k₁).castAdd arity := rfl
      simp only [Expr.inst_var, Expr.denote, hidx, Fin.append_left]
    rw [hls, hvps']
    congr 2
    funext i
    rw [← Expr.map_instL, Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)]
  | inr k' =>
    simp only [NestedTarget.sortExpr, Expr.inst_ind, Expr.denote, InstLevel.inst_apply]
    have hps' : (fun q => (candAtoms m ls vps level X)[Fin.append (Fin.append vps vfds) vd]⟦
        ((((S k').params q).wkN k₁).wkN arity){ls}⟧) = stateParams m S ls vps level k' X := by
      funext q
      rw [Expr.wkN_instL, Expr.wkN_instL, Expr.denote_wkN, Expr.denote_wkN]
      have hbase : (fun v : Fin ι.nparams =>
          Fin.append (Fin.append vps vfds) vd ((v.castAdd k₁).castAdd arity)) = vps := by
        funext p; simp [Fin.append_left]
      rw [hbase]; rfl
    rw [hps']
    refine (congrFun (candAtoms_map m ls vps level X) (.ind (S k').head (S k').sort _ _ _)).trans ?_
    unfold stateFibre
    congr 2
    funext i
    rw [← Expr.map_instL, Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)]

/-- Evaluating container recursive-field target sort under `m.atoms` matches `stateFibre k' X`. -/
theorem denote_recTargetSort (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (k' : Fin nStates) (hk' : NestedRecTargetMatches S (S k) c r k')
    (X : ZFSet.{u}) (vfds : Slots.{u} ((S k).sig.ctors (S k).sort c).nfields)
    (vd : Slots.{u} (((S k).sig.ctors (S k).sort c).recursiveArity r)) :
    let st := S k
    let I_st := (E₀.get st.head).block
    let rf := (I_st.ctors st.sort c).recursive r
    let tgt := (st.sig.ctors st.sort c).recursiveTarget r
    let arity := (st.sig.ctors st.sort c).recursiveArity r
    let nOrd := (st.sig.ctors st.sort c).nfields
    ∃ vis : Slots.{u} ((S k').sig.nindices (S k').sort),
      (∀ (Y : ZFSet.{u}),
        (∀ i : Fin (st.sig.allNindices tgt),
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) vd]⟦
            ((rf.indices i).instSelf st.head){st.levels{ls}}⟧ =
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
            ((rf.indices i).instSelf st.head){st.levels{ls}}⟧) →
        m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
          I_st.sortType st.head tgt (st.levels{ls})
            (fun p => (Expr.var (p.castAdd nOrd)).wkN arity)
            (fun i => ((rf.indices i).instSelf st.head){st.levels{ls}})⟧ =
        stateFibre m S ls vps level k' Y vis) := by
  dsimp only
  unfold NestedRecTargetMatches at hk'
  let st := S k
  let I_st := (E₀.get st.head).block
  let nOrd := (st.sig.ctors st.sort c).nfields
  let arity := (st.sig.ctors st.sort c).recursiveArity r
  suffices ∀ (tgt : st.sig.SortIdx),
      (match tgt with
      | .inl s₁ => S k' = ⟨st.sig, st.head, s₁, st.levels, st.params⟩
      | .inr a₁ =>
        let aux₁ := I_st.auxSorts a₁
        S k' = ⟨aux₁.containerSig, aux₁.head, aux₁.sort, I_st.auxLevels a₁ st.levels,
          fun q => (((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params⟩) →
      ∀ (idxs : Fin (st.sig.allNindices tgt) → Expr (ζ₀.snoc (.inductive st.sig)) st.sig.nlevels (st.sig.nparams + nOrd + arity)),
      ∃ vis : Slots.{u} ((S k').sig.nindices (S k').sort),
        ∀ (Y : ZFSet.{u}),
          (∀ i : Fin (st.sig.allNindices tgt),
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) vd]⟦
              ((idxs i).instSelf st.head){st.levels{ls}}⟧ =
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
              ((idxs i).instSelf st.head){st.levels{ls}}⟧) →
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
            I_st.sortType st.head tgt (st.levels{ls})
              (fun p => (Expr.var (p.castAdd nOrd)).wkN arity)
              (fun i => ((idxs i).instSelf st.head){st.levels{ls}})⟧ =
          stateFibre m S ls vps level k' Y vis from
    this ((st.sig.ctors st.sort c).recursiveTarget r) hk' (((I_st.ctors st.sort c).recursive r).indices)
  intro tgt hmatch idxs
  cases tgt with
  | inl s₁ =>
    let vis₀ : Slots (st.sig.nindices s₁) := fun i =>
      m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) vd]⟦
        ((idxs i).instSelf st.head){st.levels{ls}}⟧
    have hidxEq : (S k').sig.nindices (S k').sort = st.sig.nindices s₁ := by rw [hmatch]
    refine ⟨fun i => vis₀ (i.cast hidxEq), fun Y hidx => ?_⟩
    have hpsEq : (fun p : Fin st.sig.nparams =>
        m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
          (Expr.var (p.castAdd nOrd)).wkN arity⟧) =
        stateParams m S ls vps level k Y := by
      funext p
      rw [Expr.denote_wkN]
      simp only [Expr.denote, Fin.append_left]
      exact Fin.append_left _ _ p
    have hvisEq : (fun i : Fin (st.sig.nindices s₁) =>
        m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
          ((idxs i).instSelf st.head){st.levels{ls}}⟧) = vis₀ := by
      funext i; exact (hidx i).symm
    have hst : m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
        I_st.sortType st.head (.inl s₁) (st.levels{ls})
          (fun p => (Expr.var (p.castAdd nOrd)).wkN arity)
          (fun i => ((idxs i).instSelf st.head){st.levels{ls}})⟧ =
        m.atoms (.ind st.head s₁ (st.levels{ls}) (stateParams m S ls vps level k Y) vis₀) := by
      simp only [Inductive.sortType_inl, Expr.denote, hpsEq, hvisEq]
    have hfin : m.atoms (.ind st.head s₁ (st.levels{ls}) (stateParams m S ls vps level k Y) vis₀) =
        stateFibre m S ls vps level k' Y (fun i => vis₀ (i.cast hidxEq)) := by
      unfold stateFibre stateParams
      generalize hstEq : S k' = st' at hmatch hidxEq ⊢
      subst hmatch
      rfl
    exact hst.trans hfin
  | inr a₁ =>
    let aux₁ := I_st.auxSorts a₁
    let vis₀ : Slots (aux₁.containerSig.nindices aux₁.sort) := fun i =>
      m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) vd]⟦
        ((idxs (i.cast aux₁.nindices_eq)).instSelf st.head){st.levels{ls}}⟧
    have hidxEq : (S k').sig.nindices (S k').sort = aux₁.containerSig.nindices aux₁.sort := by rw [hmatch]
    refine ⟨fun i => vis₀ (i.cast hidxEq), fun Y hidx => ?_⟩
    have hpsEq : (fun q : Fin aux₁.containerSig.nparams =>
        m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
          I_st.auxParams st.head a₁ (st.levels{ls})
            (fun p => (Expr.var (p.castAdd nOrd)).wkN arity) q⟧) =
        (fun q => (candAtoms m ls vps level Y)[vps]⟦
          ((((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params){ls}⟧) := by
      funext q
      rw [Inductive.auxParams, Expr.denote_subst, Expr.instL_subst, Expr.denote_subst,
        ← Expr.map_instL, ← Expr.map_instL,
        Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y), Expr.instL_instL]
      have hsub₁ : (fun p : Fin st.sig.nparams =>
          m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
            (Expr.var (p.castAdd nOrd)).wkN arity⟧) = stateParams m S ls vps level k Y := by
        funext p; rw [Expr.denote_wkN]; simp only [Expr.denote, Fin.append_left]; exact Fin.append_left _ _ p
      have hsub₂ : (fun p : Fin st.sig.nparams =>
          (candAtoms m ls vps level Y)[vps]⟦InstLevel.inst ls st.params p⟧) =
          stateParams m S ls vps level k Y := by
        funext p; rfl
      rw [hsub₁, hsub₂]
    have hvisEq : (fun i : Fin (aux₁.containerSig.nindices aux₁.sort) =>
        m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
          ((idxs (i.cast aux₁.nindices_eq)).instSelf st.head){st.levels{ls}}⟧) = vis₀ := by
      funext i; exact (hidx _).symm
    have hst : m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) vd]⟦
        I_st.sortType st.head (.inr a₁) (st.levels{ls})
          (fun p => (Expr.var (p.castAdd nOrd)).wkN arity)
          (fun i => ((idxs i).instSelf st.head){st.levels{ls}})⟧ =
        m.atoms (.ind aux₁.head aux₁.sort (I_st.auxLevels a₁ (st.levels{ls}))
          (fun q => (candAtoms m ls vps level Y)[vps]⟦
            ((((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params){ls}⟧)
          vis₀) := by
      simp only [Inductive.sortType_inr, Expr.denote]
      rw [hpsEq, hvisEq]
    have hfin : m.atoms (.ind aux₁.head aux₁.sort (I_st.auxLevels a₁ (st.levels{ls}))
          (fun q => (candAtoms m ls vps level Y)[vps]⟦
            ((((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params){ls}⟧)
          vis₀) =
        stateFibre m S ls vps level k' Y (fun i => vis₀ (i.cast hidxEq)) := by
      unfold stateFibre stateParams
      generalize hstEq : S k' = st' at hmatch hidxEq ⊢
      subst hmatch
      simp only [Inductive.auxLevels_instL]
      rfl
    exact hst.trans hfin

include hvalid hlevel in
/-- Monotonicity of every container fibre `stateFibre k X vis` in `X`, proved directly by
well-founded induction on `ZFSet.rank v`. -/
theorem stateFibre_mono (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {X Y : ZFSet.{u}} (hXY : X ⊆ Y)
    (hX : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)), fibreOp X (sortKey s.val (encode vis)) ∈ U_ level)
    (hY : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)), fibreOp Y (sortKey s.val (encode vis)) ∈ U_ level) :
    ∀ (v : ZFSet.{u}) (k : Fin nStates) (vis : Slots ((S k).sig.nindices (S k).sort)),
      v ∈ stateFibre m S ls vps level k X vis →
      v ∈ stateFibre m S ls vps level k Y vis := by
  intro v
  induction v using (InvImage.wf ZFSet.rank Ordinal.lt_wf).induction with
  | h v ih =>
    intro k vis hv
    let st := S k
    let I_st := (E₀.get st.head).block
    have hpub := m.sound.inductivePublic st.head (st.levels{ls})
    by_cases h0 : st.sig.nctors st.sort = 0
    · exact absurd (hpub.emptySort st.sort h0 _ vis ▸ hv) (notMem_empty v)
    · have hpos : 0 < st.sig.nctors st.sort := Nat.pos_of_ne_zero h0
      have hnz : I_st.level{st.levels{ls}}.eval ![] ≠ 0 := by
        have h1 : (Level.succ .zero).eval (fun p => (ls p).eval ![]) ≤
            (I_st.level{st.levels}).eval (fun p => (ls p).eval ![]) :=
          ((hvalid k).levelPos hpos) (fun p => (ls p).eval ![])
        rw [Level.eval_succ, Level.eval_zero] at h1
        have h2 : I_st.level{st.levels{ls}}.eval ![] = (I_st.level{st.levels}).eval (fun p => (ls p).eval ![]) := by
          simp only [Level.eval_inst, Function.comp_def, InstLevel.inst_apply]
        omega
      obtain ⟨c, vfds, vrecFds, hctxX, hrecX, htgtX, hvEq⟩ :=
        hpub.posDecode st.sort (stateParams m S ls vps level k X) vis v hnz
          (stateParams_semCtx m S hvalid ls vps level hlevel hvps k X) hv
      have hc := (hvalid k).ctors c
      let nOrd := (st.sig.ctors st.sort c).nfields
      have hctxX_split := (SemCtx.append_iff (Γ := I_st.params{st.levels{ls}})
        (Δ := ((I_st.ctors st.sort c).ordinaryTele){st.levels{ls}})).mp
        (by rwa [← Ctx.instL_append])
      -- Step A: transfer ordinary field typing from `stateParams k X` to `stateParams k Y`
      have hordY : ∀ (len : Nat) (hlen : len ≤ nOrd),
          m.atoms[![]] ⊨ Fin.append (stateParams m S ls vps level k Y) (fun f : Fin len => vfds (f.castLE hlen)) :
            (I_st.params ++ (I_st.ctors st.sort c).ordinaryTeleAux len hlen){st.levels{ls}} := by
        intro len
        induction len with
        | zero =>
          intro _
          rw [Ctx.instL_append, SemCtx.append_iff]
          exact ⟨stateParams_semCtx m S hvalid ls vps level hlevel hvps k Y, fun f => Fin.elim0 f⟩
        | succ len ihLen =>
          intro hlen
          have hprevY := ihLen (Nat.le_of_succ_le hlen)
          have hprevX : m.atoms[![]] ⊨ Fin.append (stateParams m S ls vps level k X)
              (fun f : Fin len => vfds (f.castLE (Nat.le_of_succ_le hlen))) :
              (I_st.params ++ (I_st.ctors st.sort c).ordinaryTeleAux len (Nat.le_of_succ_le hlen)){st.levels{ls}} := by
            rw [Ctx.instL_append, SemCtx.append_iff]
            refine ⟨hctxX_split.1, fun f => ?_⟩
            have hf := hctxX_split.2 (f.castLE (Nat.le_of_succ_le hlen))
            rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTele, Ctor.ordinaryTeleAux_entry] at hf
            rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTeleAux_entry]
            exact hf
          rw [Ctx.instL_append, SemCtx.append_iff]
          refine ⟨stateParams_semCtx m S hvalid ls vps level hlevel hvps k Y, fun f => ?_⟩
          cases f using Fin.lastCases with
          | cast f' =>
            rw [Ctx.instL_append] at hprevY
            have hf' := (SemCtx.append_iff.mp hprevY).2 f'
            rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTeleAux_entry] at hf' ⊢
            exact hf'
          | last =>
            let f0 : Fin nOrd := ⟨len, hlen⟩
            let vfds_pre : Slots len := fun g => vfds (g.castLE (Nat.le_of_succ_le hlen))
            have hmemX : vfds f0 ∈ m.atoms[Fin.append (stateParams m S ls vps level k X) vfds_pre]⟦
                ((I_st.ctors st.sort c).ordinary f0).type{st.levels{ls}}⟧ := by
              have hf := hctxX_split.2 f0
              rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTele, Ctor.ordinaryTeleAux_entry] at hf
              simpa only [Fin.castLE_refl] using hf
            rw [← Ctx.proj_instL, Ctx.proj_eq_entry, Ctor.ordinaryTeleAux_entry]
            change vfds f0 ∈ m.atoms[Fin.append (stateParams m S ls vps level k Y) vfds_pre]⟦
              ((I_st.ctors st.sort c).ordinary f0).type{st.levels{ls}}⟧
            have hctx_candX := ctorOrdCtx_semCtx m S ls vps level hvps k X c (Nat.le_of_succ_le hlen) vfds_pre hprevX
            have hctx_candY := ctorOrdCtx_semCtx m S ls vps level hvps k Y c (Nat.le_of_succ_le hlen) vfds_pre hprevY
            cases hch : hc.isChild f0 with
            | false =>
              obtain ⟨ty₀, hconv, _⟩ := hc.ordNonChild f0 hch
              have heqX := typeEq_noRec_denote m (candAtoms_map m ls vps level X)
                (candAtoms_hself m ls vps level hlevel X) (hconv.instLevel ls) _ hctx_candX
              have heqY := typeEq_noRec_denote m (candAtoms_map m ls vps level Y)
                (candAtoms_hself m ls vps level hlevel Y) (hconv.instLevel ls) _ hctx_candY
              rw [denote_substParams, ← Expr.map_instL,
                Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)] at heqX
              rw [denote_substParams, ← Expr.map_instL,
                Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)] at heqY
              rw [heqY, ← heqX]
              exact hmemX
            | true =>
              rcases hc.ordChild f0 hch with ⟨arity, tele, _, tgt, indices, _, hconv, _⟩
              have heqX := typeEq_noRec_denote m (candAtoms_map m ls vps level X)
                (candAtoms_hself m ls vps level hlevel X) (hconv.instLevel ls) _ hctx_candX
              have heqY := typeEq_noRec_denote m (candAtoms_map m ls vps level Y)
                (candAtoms_hself m ls vps level hlevel Y) (hconv.instLevel ls) _ hctx_candY
              rw [denote_substParams] at heqX heqY
              rw [heqX, Ctx.pi_instL, Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hmemX
              rw [heqY, Ctx.pi_instL, Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote]
              refine SemTele.mem_pi_of_proj_eq (fn := vfds f0)
                (fun j δ => by
                  rw [← Ctx.proj_instL, ← Ctx.map_proj, ← Expr.map_instL,
                    Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X),
                    Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)])
                (fun δ _ happ => ?_) hmemX
              rw [denote_targetSortExpr] at happ ⊢
              have hrank : ZFSet.rank (Aczel.apps (vfds f0) δ) < ZFSet.rank v := by
                rw [hvEq]
                exact lt_of_le_of_lt (rank_aczel_apps_le (vfds f0) δ)
                  (rank_lt_entryValue_ord (tagOf st.sort c) vfds vrecFds f0)
              cases tgt with
              | inl s' =>
                dsimp only at happ ⊢
                rw [candAtoms_here_of_mem m ls vps level s' _ (hX s' _)] at happ
                rw [candAtoms_here_of_mem m ls vps level s' _ (hY s' _)]
                exact mem_fibre.mpr (hXY (mem_fibre.mp happ))
              | inr k' =>
                dsimp only at happ ⊢
                exact ih (Aczel.apps (vfds f0) δ) hrank k' _ happ
      have hctxY : m.atoms[![]] ⊨ Fin.append (stateParams m S ls vps level k Y) vfds :
          (I_st.params ++ (I_st.ctors st.sort c).ordinaryTele){st.levels{ls}} := by
        simpa only [Fin.castLE_refl, Ctor.ordinaryTele] using hordY nOrd le_rfl
      -- Step B: transfer recursive fields from `stateParams k X` to `stateParams k Y`
      have hrecY : ∀ r, vrecFds r ∈ m.atoms[Fin.append (stateParams m S ls vps level k Y) vfds]⟦
          ((I_st.ctors st.sort c).recursive r).instantiatedType I_st st.head (st.levels{ls})
            (fun p => .var (p.castAdd nOrd)) Subst.id⟧ := by
        intro r
        have hrX := hrecX r
        simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id,
          RecField.instantiatedIndices_id] at hrX ⊢
        rw [Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hrX ⊢
        have hdom_rec (j : Fin ((st.sig.ctors st.sort c).recursiveArity r)) (δ : Slots j.val) :
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ]⟦
              Ctx.proj j (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}})⟧ =
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) δ]⟦
              Ctx.proj j (((I_st.ctors st.sort c).recursive r).tele{st.levels{ls}})⟧ := by
          obtain ⟨b₀, hb₀, _⟩ := hc.recTeleNoHere r j
          rw [← Ctx.proj_instL, ← denote_substParams₂ m S ls vps level k X _ vfds δ,
            ← denote_substParams₂ m S ls vps level k Y _ vfds δ, hb₀,
            ← Expr.map_instL,
            Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X),
            Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)]
        obtain ⟨k', hk'⟩ := hc.recTarget r
        refine SemTele.mem_pi_of_proj_eq hdom_rec (fun δ _ happ => ?_) hrX
        obtain ⟨vis_d, hvis_d⟩ := denote_recTargetSort m S ls vps level k c r k' hk' X vfds δ
        have hidxEq (i : Fin (st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r))) :
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ]⟦
              ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){st.levels{ls}}⟧ =
            m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) δ]⟦
              ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){st.levels{ls}}⟧ := by
          obtain ⟨r₀, hr₀⟩ := hc.recIdxNoHere r i
          rw [← denote_substParams₂ m S ls vps level k X _ vfds δ,
            ← denote_substParams₂ m S ls vps level k Y _ vfds δ, hr₀,
            ← Expr.map_instL,
            Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X),
            Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)]
        have hsimpX : m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k X) vfds) δ]⟦
            I_st.sortType st.head ((st.sig.ctors st.sort c).recursiveTarget r) (st.levels{ls})
              (fun p => (Expr.var (p.castAdd nOrd)).wkN ((st.sig.ctors st.sort c).recursiveArity r))
              (fun i => ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){st.levels{ls}})⟧ =
            stateFibre m S ls vps level k' X vis_d := hvis_d X (fun _ => rfl)
        have hsimpY : m.atoms[Fin.append (Fin.append (stateParams m S ls vps level k Y) vfds) δ]⟦
            I_st.sortType st.head ((st.sig.ctors st.sort c).recursiveTarget r) (st.levels{ls})
              (fun p => (Expr.var (p.castAdd nOrd)).wkN ((st.sig.ctors st.sort c).recursiveArity r))
              (fun i => ((((I_st.ctors st.sort c).recursive r).indices i).instSelf st.head){st.levels{ls}})⟧ =
            stateFibre m S ls vps level k' Y vis_d := hvis_d Y hidxEq
        rw [hsimpX] at happ
        rw [hsimpY]
        have hrank : ZFSet.rank (Aczel.apps (vrecFds r) δ) < ZFSet.rank v := by
          rw [hvEq]
          exact lt_of_le_of_lt (rank_aczel_apps_le (vrecFds r) δ)
            (rank_lt_entryValue_rec (tagOf st.sort c) vfds vrecFds r)
        exact ih (Aczel.apps (vrecFds r) δ) hrank k' vis_d happ
      -- Step C: target indices agree between X and Y
      have htgtY : (fun i => m.atoms[Fin.append (stateParams m S ls vps level k Y) vfds]⟦
          ((I_st.ctors st.sort c).targetIndices i){st.levels{ls}}⟧) = vis := by
        funext i
        obtain ⟨ti₀, hti₀⟩ := hc.targetNoHere i
        have heq := (denote_substParams m S ls vps level k Y ((I_st.ctors st.sort c).targetIndices i) vfds).symm
        rw [hti₀, ← Expr.map_instL, Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)] at heq
        have heqX := (denote_substParams m S ls vps level k X ((I_st.ctors st.sort c).targetIndices i) vfds).symm
        rw [hti₀, ← Expr.map_instL, Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X)] at heqX
        exact heq.trans (heqX.symm.trans (htgtX i))
      -- Step D: apply `ctor_mem` + `ctorPack` at `stateParams k Y`
      have hctor := hpub.ctor_mem st.sort c (stateParams m S ls vps level k Y) vfds vrecFds hctxY hrecY
      rw [hpub.ctorPack st.sort c (stateParams m S ls vps level k Y) vfds vrecFds hnz hctxY hrecY,
        htgtY, ← hvEq] at hctor
      exact hctor

/-- Argument set for primary constructor `(s, c)` under candidate table `X`. -/
noncomputable def primArgSet (I : Inductive ζ₀ ι) (X : ZFSet.{u})
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : ZFSet.{u} :=
  SemTele.sigma
    (fun γ => tupleSet fun r : Fin (ι.ctors s c).nrecFields =>
      (candAtoms m ls vps level X)[γ]⟦
        (((I.map (.step .refl)).ctors s c).recursive r).instantiatedType
          (I.map (.step .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧)
    (Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})) vps

/-- Target index key of packed argument `vargs` for primary constructor `(s, c)`. -/
noncomputable def primTargetKey (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vargs : ZFSet.{u}) : ZFSet.{u} :=
  sortKey s.val (encode fun i : Fin (ι.nindices s) =>
    m.atoms[(Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})).values vps vargs]⟦
      ((I.ctors s c).targetIndices i){ls}⟧)

/-- One step of the primary inductive fixed-point operator `Φ`. -/
noncomputable def primaryStep (I : Inductive ζ₀ ι) (X : ZFSet.{u}) : ZFSet.{u} :=
  ⋃₀ range fun s : Fin ι.nsorts =>
    ⋃₀ range fun c : Fin (ι.nctors s) =>
      image (fun vargs => pair (primTargetKey m ls vps I s c vargs) (entryValue (tagOf s c) vargs))
        (primArgSet m ls vps level I X s c)

theorem mem_primArgSet {X : ZFSet.{u}} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {vargs : ZFSet.{u}}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    vargs ∈ primArgSet m ls vps level I X s c ↔
      ∃ (vfds : Slots.{u} (ι.ctors s c).nfields) (vrecFds : Slots.{u} (ι.ctors s c).nrecFields),
        (m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
        (∀ r, vrecFds r ∈ (candAtoms m ls vps level X)[Fin.append vps vfds]⟦
          (((I.map (.step .refl)).ctors s c).recursive r).instantiatedType
            (I.map (.step .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) ∧
        vargs = packFin vfds (tuple vrecFds) := by
  unfold primArgSet
  rw [SemTele.mem_sigma]
  constructor
  · rintro ⟨hreach, htail, hpack⟩
    obtain ⟨hrecs, htup⟩ := mem_tupleSet.mp htail
    let Δ := Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})
    let vfds : Slots (ι.ctors s c).nfields := fun f => Δ.values vps vargs (Fin.natAdd ι.nparams f)
    let vrecFds : Slots (ι.ctors s c).nrecFields := tupleValues _ (Δ.tail vargs)
    have hvals : Δ.values vps vargs = Fin.append vps vfds := Δ.values_eq_append vps vargs
    refine ⟨vfds, vrecFds, ?_, ?_, ?_⟩
    · rw [Ctx.instL_append]
      have h' : Reachable (· = vps) Δ (Fin.append vps vfds) := hvals ▸ hreach
      rw [SemCtx.append_iff]
      refine ⟨hvps, fun f => ?_⟩
      have hm := (Realizes.denote.reachable_iff _).mp h' |>.2 (Fin.natAdd ι.nparams f) (Nat.le_add_right _ _)
      rw [Fin.append_right] at hm
      change vfds f ∈ m.atoms[fun x : Fin (ι.nparams + f.val) =>
          Fin.append vps vfds (x.castLE (by omega))]⟦
            ((I.ctors s c).ordinaryTele{ls}).entry (Nat.le_add_right _ _) (by omega)⟧ at hm
      rw [← Ctx.proj_eq_entry] at hm
      have hcast : (fun x : Fin (ι.nparams + f.val) => Fin.append vps vfds (x.castLE (by omega))) =
          Fin.append vps (fun g : Fin f.val => vfds (g.castLE f.isLt.le)) := by
        funext x
        cases x using Fin.addCases with
        | left p =>
          change Fin.append vps vfds (p.castAdd _) = _
          rw [Fin.append_left, Fin.append_left]
        | right g =>
          have h : ((Fin.natAdd ι.nparams g).castLE (by omega) : Fin (ι.nparams + (ι.ctors s c).nfields)) =
              Fin.natAdd ι.nparams (g.castLE f.isLt.le) := by ext; simp
          rw [h, Fin.append_right, Fin.append_right]
      rwa [hcast] at hm
    · intro r
      have hr := hrecs r
      rw [hvals] at hr
      exact hr
    · rw [← hpack, ← htup, hvals, SemTele.pack_eq_packFin]
  · rintro ⟨vfds, vrecFds, hctx, hrecs, rfl⟩
    let Δ := Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})
    have hpackEq : packFin vfds (tuple vrecFds) = Δ.pack (Fin.append vps vfds) (tuple vrecFds) :=
      (SemTele.pack_eq_packFin Δ vps vfds (tuple vrecFds)).symm
    have hbase : (fun p : Fin ι.nparams => Fin.append vps vfds (p.castLE Δ.le)) = vps := by
      funext p; exact Fin.append_left vps vfds p
    have hvals : Δ.values vps (packFin vfds (tuple vrecFds)) = Fin.append vps vfds := by
      have hvp := SemTele.values_pack Δ (Fin.append vps vfds) (tuple vrecFds)
      rwa [hbase, ← hpackEq] at hvp
    have htailEq : Δ.tail (packFin vfds (tuple vrecFds)) = tuple vrecFds := by
      rw [hpackEq, SemTele.tail_pack]
    refine ⟨?_, ?_, ?_⟩
    · rw [hvals]
      exact SemCtx.reachable_denote (Ctx.instL_append .. ▸ hctx)
    · rw [hvals, htailEq]
      exact tuple_mem_tupleSet hrecs
    · rw [hvals, htailEq, SemTele.pack_eq_packFin]

theorem mem_primaryStep {X : ZFSet.{u}} {z : ZFSet.{u}}
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls}) :
    z ∈ primaryStep m ls vps level I X ↔
      ∃ (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
        (vfds : Slots.{u} (ι.ctors s c).nfields) (vrecFds : Slots.{u} (ι.ctors s c).nrecFields),
        (m.atoms[![]] ⊨ Fin.append vps vfds : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
        (∀ r, vrecFds r ∈ (candAtoms m ls vps level X)[Fin.append vps vfds]⟦
          (((I.map (.step .refl)).ctors s c).recursive r).instantiatedType
            (I.map (.step .refl)) .here ls (fun p => .var (p.castAdd _)) Subst.id⟧) ∧
        z = pair
          (sortKey s.val (encode fun i => m.atoms[Fin.append vps vfds]⟦((I.ctors s c).targetIndices i){ls}⟧))
          (entryValue (tagOf s c) (packFin vfds (tuple vrecFds))) := by
  unfold primaryStep
  constructor
  · intro hz
    obtain ⟨A, hA, hzA⟩ := mem_sUnion.mp hz
    obtain ⟨s, rfl⟩ := mem_range.mp hA
    obtain ⟨B, hB, hzB⟩ := mem_sUnion.mp hzA
    obtain ⟨c, rfl⟩ := mem_range.mp hB
    obtain ⟨vargs, hvargs, rfl⟩ := mem_image.mp hzB
    obtain ⟨vfds, vrecFds, hctx, hrecs, rfl⟩ := (mem_primArgSet m ls vps level hvps).mp hvargs
    let Δ := Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})
    have hbase : (fun p : Fin ι.nparams => Fin.append vps vfds (p.castLE Δ.le)) = vps := by
      funext p; exact Fin.append_left vps vfds p
    have hvals : Δ.values vps (packFin vfds (tuple vrecFds)) = Fin.append vps vfds := by
      have hvp := SemTele.values_pack Δ (Fin.append vps vfds) (tuple vrecFds)
      rwa [hbase, SemTele.pack_eq_packFin] at hvp
    refine ⟨s, c, vfds, vrecFds, hctx, hrecs, ?_⟩
    unfold primTargetKey
    rw [show (Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})).values vps (packFin vfds (tuple vrecFds)) =
        Fin.append vps vfds from hvals]
  · rintro ⟨s, c, vfds, vrecFds, hctx, hrecs, rfl⟩
    let Δ := Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})
    have hbase : (fun p : Fin ι.nparams => Fin.append vps vfds (p.castLE Δ.le)) = vps := by
      funext p; exact Fin.append_left vps vfds p
    have hvals : Δ.values vps (packFin vfds (tuple vrecFds)) = Fin.append vps vfds := by
      have hvp := SemTele.values_pack Δ (Fin.append vps vfds) (tuple vrecFds)
      rwa [hbase, SemTele.pack_eq_packFin] at hvp
    refine mem_sUnion.mpr ⟨_, mem_range.mpr ⟨s, rfl⟩,
      mem_sUnion.mpr ⟨_, mem_range.mpr ⟨c, rfl⟩, mem_image.mpr ?_⟩⟩
    refine ⟨packFin vfds (tuple vrecFds), (mem_primArgSet m ls vps level hvps).mpr ⟨vfds, vrecFds, hctx, hrecs, rfl⟩, ?_⟩
    unfold primTargetKey
    rw [show (Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls})).values vps (packFin vfds (tuple vrecFds)) =
        Fin.append vps vfds from hvals]

include hvalid hlevel in
/-- Monotonicity of `primaryStep` on `U_ level`-fibred tables. -/
theorem primaryStep_mono
    (auxIdx : Fin ι.nnested → Fin nStates)
    (haux : ∀ a, S (auxIdx a) = NestedState.ofAux I a)
    (hrecIdx : ∀ s c r i, ∃ e₀ : Expr ζ₀ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl))
    (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {X Y : ZFSet.{u}} (hXY : X ⊆ Y)
    (hX : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)), fibreOp X (sortKey s.val (encode vis)) ∈ U_ level)
    (hY : ∀ (s : Fin ι.nsorts) (vis : Slots.{u} (ι.nindices s)), fibreOp Y (sortKey s.val (encode vis)) ∈ U_ level) :
    primaryStep m ls vps level I X ⊆ primaryStep m ls vps level I Y := by
  intro z hz
  obtain ⟨s, c, vfds, vrecFds, hctx, hrecs, rfl⟩ := (mem_primaryStep m ls vps level hvps).mp hz
  refine (mem_primaryStep m ls vps level hvps).mpr ⟨s, c, vfds, vrecFds, hctx, fun r => ?_, rfl⟩
  have hrX := hrecs r
  simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id,
    RecField.instantiatedIndices_id] at hrX ⊢
  rw [Realizes.denotes_pi rfl (fun _ _ => rfl) Realizes.denote] at hrX ⊢
  refine SemTele.mem_pi_of_proj_eq (fn := vrecFds r)
    (fun j δ => by
      simp only [Inductive.map, Ctor.map, RecField.map]
      rw [← Ctx.proj_instL, ← Ctx.map_proj, ← Expr.map_instL,
        Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X),
        Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)])
    (fun δ _ happ => ?_) hrX
  let γ := Fin.append (Fin.append vps vfds) δ
  have hidxEq (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget r))) :
      (candAtoms m ls vps level X)[γ]⟦
        ((((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here)){ls}⟧ =
      (candAtoms m ls vps level Y)[γ]⟦
        ((((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here)){ls}⟧ := by
    obtain ⟨e₀, he₀⟩ := hrecIdx s c r i
    have hmap : (((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here) =
        e₀.map (.step .refl) := by
      change ((((I.ctors s c).recursive r).indices i).mapHead
        ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here = _
      rw [Expr.instSelf_liftSelf_step, he₀]
    rw [hmap, ← Expr.map_instL,
      Expr.denote_map (.step .refl) (candAtoms_map m ls vps level X),
      Expr.denote_map (.step .refl) (candAtoms_map m ls vps level Y)]
  suffices ∀ (tgt : ι.SortIdx)
      (idxs : Fin (ι.allNindices tgt) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels
        (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r)),
      (∀ i, (candAtoms m ls vps level X)[γ]⟦(idxs i){ls}⟧ = (candAtoms m ls vps level Y)[γ]⟦(idxs i){ls}⟧) →
      Aczel.apps (vrecFds r) δ ∈ (candAtoms m ls vps level X)[γ]⟦
        (I.map (.step .refl)).sortType .here tgt ls
          (fun p => (Expr.var (p.castAdd _)).wkN _) (fun i => (idxs i){ls})⟧ →
      Aczel.apps (vrecFds r) δ ∈ (candAtoms m ls vps level Y)[γ]⟦
        (I.map (.step .refl)).sortType .here tgt ls
          (fun p => (Expr.var (p.castAdd _)).wkN _) (fun i => (idxs i){ls})⟧ from
    this ((ι.ctors s c).recursiveTarget r)
      (fun i => ((((I.map (.step .refl)).ctors s c).recursive r).indices i).instSelf .here) hidxEq happ
  intro tgt idxs hidxEq' happ'
  cases tgt with
  | inl s' =>
    have hpsX : (fun p : Fin ι.nparams =>
        (candAtoms m ls vps level X)[γ]⟦(Expr.var (p.castAdd _)).wkN _⟧) = vps := by
      funext p; rw [Expr.denote_wkN]; simp only [Expr.denote, γ, Fin.append_left]
    have hpsY : (fun p : Fin ι.nparams =>
        (candAtoms m ls vps level Y)[γ]⟦(Expr.var (p.castAdd _)).wkN _⟧) = vps := by
      funext p; rw [Expr.denote_wkN]; simp only [Expr.denote, γ, Fin.append_left]
    simp only [Inductive.sortType_inl, Expr.denote, hpsX, hpsY] at happ' ⊢
    have hvis : (fun i => (candAtoms m ls vps level X)[γ]⟦(idxs i){ls}⟧) =
        (fun i => (candAtoms m ls vps level Y)[γ]⟦(idxs i){ls}⟧) :=
      funext fun i => hidxEq' i
    rw [hvis] at happ'
    rw [candAtoms_here_of_mem m ls vps level s' _ (hX s' _)] at happ'
    rw [candAtoms_here_of_mem m ls vps level s' _ (hY s' _)]
    exact mem_fibre.mpr (hXY (mem_fibre.mp happ'))
  | inr a =>
    have hpsEq (Z : ZFSet.{u}) : (fun q : Fin (I.auxSorts a).containerSig.nparams =>
        (candAtoms m ls vps level Z)[γ]⟦
          (I.map (.step .refl)).auxParams .here a ls
            (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) q⟧) =
        (fun q => (candAtoms m ls vps level Z)[vps]⟦((I.auxSorts a).params q){ls}⟧) := by
      funext q
      have h1 : (I.map (.step .refl)).auxParams .here a ls
          (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) q =
          (((I.auxSorts a).params q){ls}).subst
            (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) := by
        change (((((I.auxSorts a).params q).mapHead
          ((Sigs.Prefix.step .refl).toHeadRen.liftSelf (.inductive ι))).instSelf .here){ls}).subst _ = _
        rw [Expr.instSelf_liftSelf_step]
      rw [h1, Expr.denote_subst]
      have hsub : (fun p : Fin ι.nparams => (candAtoms m ls vps level Z)[γ]⟦
          (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)⟧) = vps := by
        funext p; rw [Expr.denote_wkN]; simp only [Expr.denote, γ, Fin.append_left]
      rw [hsub]
    have hvis : (fun i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort) =>
        (candAtoms m ls vps level X)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧) =
        (fun i => (candAtoms m ls vps level Y)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧) :=
      funext fun i => hidxEq' _
    simp only [Inductive.sortType_inr, Expr.denote] at happ' ⊢
    change Aczel.apps (vrecFds r) δ ∈ candAtoms m ls vps level X
        (.ind ((I.auxSorts a).head.map (.step .refl)) (I.auxSorts a).sort ((I.auxSorts a).levels{ls})
          (fun q : Fin (I.auxSorts a).containerSig.nparams =>
            (candAtoms m ls vps level X)[γ]⟦(I.map (.step .refl)).auxParams .here a ls
              (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) q⟧)
          (fun i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort) =>
            (candAtoms m ls vps level X)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧)) at happ'
    change Aczel.apps (vrecFds r) δ ∈ candAtoms m ls vps level Y
        (.ind ((I.auxSorts a).head.map (.step .refl)) (I.auxSorts a).sort ((I.auxSorts a).levels{ls})
          (fun q : Fin (I.auxSorts a).containerSig.nparams =>
            (candAtoms m ls vps level Y)[γ]⟦(I.map (.step .refl)).auxParams .here a ls
              (fun p => (Expr.var (p.castAdd ((ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity r)) q⟧)
          (fun i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort) =>
            (candAtoms m ls vps level Y)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧))
    rw [hpsEq X, hvis] at happ'
    rw [hpsEq Y]
    have hidxA : (S (auxIdx a)).sig.nindices (S (auxIdx a)).sort =
        (I.auxSorts a).containerSig.nindices (I.auxSorts a).sort := by rw [haux a]; rfl
    let visA : Slots ((S (auxIdx a)).sig.nindices (S (auxIdx a)).sort) :=
      fun i => (candAtoms m ls vps level Y)[γ]⟦(idxs ((i.cast hidxA).cast (I.auxSorts a).nindices_eq)){ls}⟧
    have hmapZ (Z : ZFSet.{u}) : candAtoms m ls vps level Z
        (.ind ((I.auxSorts a).head.map (.step .refl)) (I.auxSorts a).sort ((I.auxSorts a).levels{ls})
          (fun q => (candAtoms m ls vps level Z)[vps]⟦((I.auxSorts a).params q){ls}⟧)
          (fun i => (candAtoms m ls vps level Y)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧)) =
        stateFibre m S ls vps level (auxIdx a) Z visA := by
      have haEq := haux a
      unfold stateFibre stateParams visA
      have hstep := congrFun (candAtoms_map m ls vps level Z)
        (.ind (I.auxSorts a).head (I.auxSorts a).sort ((I.auxSorts a).levels{ls})
          (fun q => (candAtoms m ls vps level Z)[vps]⟦((I.auxSorts a).params q){ls}⟧)
          (fun i => (candAtoms m ls vps level Y)[γ]⟦(idxs (i.cast (I.auxSorts a).nindices_eq)){ls}⟧))
      generalize hstEq : S (auxIdx a) = st' at haEq hidxA ⊢
      subst haEq
      exact hstep
    rw [hmapZ X] at happ'
    rw [hmapZ Y]
    exact stateFibre_mono m S hvalid ls vps level hlevel hvps hXY hX hY _ (auxIdx a) visA happ'

/-! ## Section 3: Closed universe set `W ∈ U_ level` via `WType` -/

/-- Guard every domain of a semantic telescope into `U_ level`. -/
noncomputable def guardTele (level : Nat) {a : Nat} : {b : Nat} → SemTele.{u} a b → SemTele.{u} a b
  | _, .nil => .nil
  | _, .snoc Δ d => (guardTele level Δ).snoc (fun γ => guardU level (d γ))

theorem guardTele_domsIn (level : Nat) {a b : Nat} (Δ : SemTele.{u} a b) :
    (guardTele level Δ).DomsIn level := by
  induction Δ with
  | nil => exact .nil
  | snoc Δ d ih => exact .snoc ih (fun γ => guardU_mem_type level (d γ))

/-- Every reachable domain of `Δ` lies in `U_ level`. -/
def SemTele.DomsMemAt (level : Nat) {a : Nat} (reach : Slots.{u} a → Prop) :
    {b : Nat} → SemTele.{u} a b → Prop
  | _, .nil => True
  | _, .snoc Δ d => SemTele.DomsMemAt level reach Δ ∧ ∀ γ, Reachable reach Δ γ → d γ ∈ U_ level

theorem guardTele_reachable_iff {level a b : Nat} {Δ : SemTele.{u} a b}
    {reach : Slots.{u} a → Prop} (hmem : SemTele.DomsMemAt level reach Δ) (s : Slots.{u} b) :
    Reachable reach (guardTele level Δ) s ↔ Reachable reach Δ s := by
  induction Δ with
  | nil => exact Iff.rfl
  | snoc Δ d ih =>
    obtain ⟨hmemΔ, hd⟩ := hmem
    constructor
    · intro h
      have hinit := (ih hmemΔ (Fin.init s)).mp (Reachable.init h)
      have hlast := Reachable.last h
      rw [guardU_eq_of_mem (hd _ hinit)] at hlast
      exact .snoc hinit hlast
    · intro h
      have hinit := Reachable.init h
      have hlast := Reachable.last h
      refine .snoc ((ih hmemΔ (Fin.init s)).mpr hinit) ?_
      change s (Fin.last _) ∈ guardU level (d (Fin.init s))
      rwa [guardU_eq_of_mem (hd _ hinit)]

theorem guardTele_lam_eq {level a b : Nat} {Δ : SemTele.{u} a b}
    {base : Slots.{u} a} (hmem : SemTele.DomsMemAt level (· = base) Δ) (f : Dom.{u} b) :
    (guardTele level Δ).lam f base = Δ.lam f base := by
  induction Δ with
  | nil => rfl
  | snoc Δ d ih =>
    obtain ⟨hmemΔ, hd⟩ := hmem
    change (guardTele level Δ).lam
        (fun γ => Aczel.lam (guardU level (d γ)) fun x => f (γ.snoc x)) base =
      Δ.lam (fun γ => Aczel.lam (d γ) fun x => f (γ.snoc x)) base
    rw [ih hmemΔ]
    exact SemTele.fold_congr Δ Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) base fun γ hγ => by
      rw [guardU_eq_of_mem (hd γ hγ)]

/-- Strip child-field slots to `∅` for parameter- and child-independent `WType` branching. -/
def stripChildren {nOrd : Nat} (isChild : Fin nOrd → Bool) (vfds : Slots.{u} nOrd) : Slots.{u} nOrd :=
  fun f => if isChild f then ∅ else vfds f

theorem stripChildren_agree {nOrd : Nat} (isChild : Fin nOrd → Bool)
    (vfds : Slots.{u} nOrd) (k extra : Nat) (hk : k ≤ nOrd)
    (vd : Slots.{u} extra) (v : Fin (ι.nparams + k + extra))
    (havoid : childAvoidMask (ι := ι) isChild k extra hk v = false) :
    Fin.append (Fin.append vps (fun g : Fin k => vfds (g.castLE hk))) vd v =
    Fin.append (Fin.append vps (fun g : Fin k => stripChildren isChild vfds (g.castLE hk))) vd v := by
  cases v using Fin.addCases with
  | left u =>
    rw [Fin.append_left, Fin.append_left]
    cases u using Fin.addCases with
    | left p => rw [Fin.append_left, Fin.append_left]
    | right g =>
      rw [Fin.append_right, Fin.append_right]
      unfold childAvoidMask at havoid
      simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.le_add_right, dite_true,
        Nat.add_lt_add_iff_left, g.isLt, Nat.add_sub_cancel_left] at havoid
      have hcl : (⟨g.val, by omega⟩ : Fin nOrd) = g.castLE hk := rfl
      rw [hcl] at havoid
      unfold stripChildren
      simp [havoid]
  | right j => rw [Fin.append_right, Fin.append_right]

/-- Guarded primary ordinary field telescope. -/
noncomputable def primOrdGuard (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    SemTele.{u} ι.nparams (ι.nparams + (ι.ctors s c).nfields) :=
  guardTele level (Ctx.denote m.atoms ![] ((I.ctors s c).ordinaryTele{ls}))

/-- Guarded primary recursive-field binder telescope. -/
noncomputable def primRecGuard (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (r : Fin (ι.ctors s c).nrecFields) :
    SemTele.{u} (ι.nparams + (ι.ctors s c).nfields)
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) :=
  guardTele level (Ctx.denote m.atoms ![] (((I.ctors s c).recursive r).tele{ls}))

/-- Guarded stripped-ordinary telescope for container state `(k, c)`. -/
noncomputable def stateOrdGuardAux (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort)) :
    (len : Nat) → (hlen : len ≤ ((S k).sig.ctors (S k).sort c).nfields) →
    SemTele.{u} ι.nparams (ι.nparams + len)
  | 0, _ => .nil
  | len + 1, hlen =>
    let hc := (hvalid k).ctors c
    let f : Fin ((S k).sig.ctors (S k).sort c).nfields := ⟨len, hlen⟩
    let prev := stateOrdGuardAux k c len (Nat.le_of_succ_le hlen)
    if hch : hc.isChild f = false then
      let ty₀ := (hc.ordNonChild f hch).choose
      prev.snoc (fun γ => guardU level m.atoms[γ]⟦ty₀{ls}⟧)
    else
      prev.snoc (fun _ => {∅})

noncomputable def stateOrdGuard (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort)) :
    SemTele.{u} ι.nparams (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields) :=
  stateOrdGuardAux m S hvalid ls level k c _ le_rfl

theorem stateOrdGuardAux_domsIn (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (len : Nat) (hlen : len ≤ ((S k).sig.ctors (S k).sort c).nfields) :
    (stateOrdGuardAux m S hvalid ls level k c len hlen).DomsIn level := by
  induction len with
  | zero => exact .nil
  | succ len ih =>
    unfold stateOrdGuardAux
    dsimp only
    split
    · exact .snoc (ih _) (fun γ => guardU_mem_type level _)
    · exact .snoc (ih _) (fun _ => singleton_mem_type empty_mem_type)

/-- Guarded binder telescope for a live child field `f` of `(k, c)`. -/
noncomputable def childGuard (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (f : Fin ((S k).sig.ctors (S k).sort c).nfields)
    (hch : ((hvalid k).ctors c).isChild f = true) :
    SemTele.{u} (ι.nparams + f.val)
      (ι.nparams + f.val + (((hvalid k).ctors c).ordChild f hch).arity) :=
  guardTele level (Ctx.denote m.atoms ![] ((((hvalid k).ctors c).ordChild f hch).tele{ls}))

/-- Guarded binder telescope for a recursive field `r` of container constructor `(k, c)`. -/
noncomputable def stateRecGuardAux (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields) :
    (len : Nat) → (hlen : len ≤ ((S k).sig.ctors (S k).sort c).recursiveArity r) →
    SemTele.{u} (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields)
      (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields + len)
  | 0, _ => .nil
  | len + 1, hlen =>
    let hc := (hvalid k).ctors c
    let j : Fin (((S k).sig.ctors (S k).sort c).recursiveArity r) := ⟨len, hlen⟩
    let b₀ := (hc.recTeleNoHere r j).choose
    (stateRecGuardAux k c r len (Nat.le_of_succ_le hlen)).snoc (fun γ => guardU level m.atoms[γ]⟦b₀{ls}⟧)

noncomputable def stateRecGuard (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields) :
    SemTele.{u} (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields)
      (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields +
        ((S k).sig.ctors (S k).sort c).recursiveArity r) :=
  stateRecGuardAux m S hvalid ls level k c r _ le_rfl

theorem stateRecGuardAux_domsIn (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
    (r : Fin ((S k).sig.ctors (S k).sort c).nrecFields)
    (len : Nat) (hlen : len ≤ ((S k).sig.ctors (S k).sort c).recursiveArity r) :
    (stateRecGuardAux m S hvalid ls level k c r len hlen).DomsIn level := by
  induction len with
  | zero => exact .nil
  | succ len ih => exact .snoc (ih _) (fun γ => guardU_mem_type level _)

/-- Shapes of constructor nodes generating the closed `U_ level` set `W`. -/
inductive NodeShape (I : Inductive ζ₀ ι) : Type (u + 1)
  | prim (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (ord : { γ : Slots.{u} (ι.nparams + (ι.ctors s c).nfields) //
        Reachable (· = vps) (primOrdGuard m ls level I s c) γ })
  | state (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
      (ord : { γ : Slots.{u} (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields) //
        Reachable (· = vps) (stateOrdGuard m S hvalid ls level k c) γ })

/-- Recursive child branches of a constructor node shape. -/
def NodeBranch (I : Inductive ζ₀ ι) : NodeShape m S hvalid ls vps level I → Type (u + 1)
  | .prim s c ord =>
      (r : Fin (ι.ctors s c).nrecFields) ×
        { d : Slots.{u} (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r) //
          Reachable (· = ord.1) (primRecGuard m ls level I s c r) d }
  | .state k c ord =>
      let hc := (hvalid k).ctors c
      Sum
        ((f : { f : Fin ((S k).sig.ctors (S k).sort c).nfields //
            ∃ hch : hc.isChild f = true, NestedTarget.isLive S (hc.ordChild f hch).target }) ×
          { d : Slots.{u} (ι.nparams + f.1.val + (hc.ordChild f.1 f.2.1).arity) //
            Reachable (· = fun v => ord.1 (v.castLE (by omega)))
              (childGuard m S hvalid ls level k c f.1 f.2.1) d })
        ((r : Fin ((S k).sig.ctors (S k).sort c).nrecFields) ×
          { d : Slots.{u} (ι.nparams + ((S k).sig.ctors (S k).sort c).nfields +
              ((S k).sig.ctors (S k).sort c).recursiveArity r) //
            Reachable (· = ord.1) (stateRecGuard m S hvalid ls level k c r) d })

theorem nodeShape_small_and_card (I : Inductive ζ₀ ι) :
    Small.{u} (NodeShape m S hvalid ls vps level I) ∧
    Cardinal.mk (NodeShape m S hvalid ls vps level I) <
      Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
  have hκ := Cardinal.inaccessible_isInaccessible.{u} level
  have hreg : (Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level)).IsRegular := hκ.isRegular.lift
  have hsmallBase {a : Nat} (δ : Slots.{u} a) : Small.{u} { x : Slots.{u} a // x = δ } :=
    small_of_injective (f := fun _ => PUnit.unit) fun x y _ => Subtype.ext (x.2.trans y.2.symm)
  have hbase {a : Nat} (δ : Slots.{u} a) :
      Cardinal.mk { x : Slots.{u} a // x = δ } < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    rw [Cardinal.mk_eq_one]
    exact Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le
  let e : NodeShape m S hvalid ls vps level I ≃
      Sum
        ((s : Fin ι.nsorts) × (c : Fin (ι.nctors s)) ×
          { γ // Reachable (· = vps) (primOrdGuard m ls level I s c) γ })
        ((k : Fin nStates) × (c : Fin ((S k).sig.nctors (S k).sort)) ×
          { γ // Reachable (· = vps) (stateOrdGuard m S hvalid ls level k c) γ }) :=
    { toFun := fun
        | .prim s c ord => .inl ⟨s, c, ord⟩
        | .state k c ord => .inr ⟨k, c, ord⟩
      invFun := fun
        | .inl ⟨s, c, ord⟩ => .prim s c ord
        | .inr ⟨k, c, ord⟩ => .state k c ord
      left_inv := fun | .prim _ _ _ => rfl | .state _ _ _ => rfl
      right_inv := fun | .inl ⟨_, _, _⟩ => rfl | .inr ⟨_, _, _⟩ => rfl }
  have hsmallReach {a b : Nat} (Δ : SemTele.{u} a b) (δ : Slots.{u} a) :
      Small.{u} { γ // Reachable (· = δ) Δ γ } :=
    @Reachable.small a b (· = δ) Δ (hsmallBase δ)
  have hcard : Cardinal.mk (NodeShape m S hvalid ls vps level I) <
      Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    rw [Cardinal.mk_congr e, Cardinal.mk_sum]
    apply Cardinal.add_lt_of_lt hreg.aleph0_le
    · simp only [Cardinal.mk_sigma]
      refine Cardinal.sum_lt_lift_of_isRegular.{u + 1, 0} hreg
        (lt_of_lt_of_le (by simp) hreg.aleph0_le) fun s => ?_
      refine Cardinal.sum_lt_lift_of_isRegular.{u + 1, 0} hreg
        (lt_of_lt_of_le (by simp) hreg.aleph0_le) fun c => ?_
      exact Reachable.card_lt hκ (guardTele_domsIn level _) (hbase vps)
    · simp only [Cardinal.mk_sigma]
      refine Cardinal.sum_lt_lift_of_isRegular.{u + 1, 0} hreg
        (lt_of_lt_of_le (by simp) hreg.aleph0_le) fun k => ?_
      refine Cardinal.sum_lt_lift_of_isRegular.{u + 1, 0} hreg
        (lt_of_lt_of_le (by simp) hreg.aleph0_le) fun c => ?_
      exact Reachable.card_lt hκ (stateOrdGuardAux_domsIn m S hvalid ls level k c _ le_rfl) (hbase vps)
  have hsmall : Small.{u} (NodeShape m S hvalid ls vps level I) := by
    have h1 : Small.{u} ((s : Fin ι.nsorts) × (c : Fin (ι.nctors s)) ×
        { γ // Reachable (· = vps) (primOrdGuard m ls level I s c) γ }) :=
      @small_sigma _ _ _ (fun s => @small_sigma _ _ _ (fun c => hsmallReach _ vps))
    have h2 : Small.{u} ((k : Fin nStates) × (c : Fin ((S k).sig.nctors (S k).sort)) ×
        { γ // Reachable (· = vps) (stateOrdGuard m S hvalid ls level k c) γ }) :=
      @small_sigma _ _ _ (fun k => @small_sigma _ _ _ (fun c => hsmallReach _ vps))
    exact @small_of_injective _ _ e e.injective (@small_sum _ _ h1 h2)
  exact ⟨hsmall, hcard⟩

theorem nodeBranch_small_and_card (I : Inductive ζ₀ ι) (sh : NodeShape m S hvalid ls vps level I) :
    Small.{u} (NodeBranch m S hvalid ls vps level I sh) ∧
    Cardinal.mk (NodeBranch m S hvalid ls vps level I sh) <
      Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
  have hκ := Cardinal.inaccessible_isInaccessible.{u} level
  have hreg : (Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level)).IsRegular := hκ.isRegular.lift
  have hsmallBase {a : Nat} (δ : Slots.{u} a) : Small.{u} { x : Slots.{u} a // x = δ } :=
    small_of_injective (f := fun _ => PUnit.unit) fun x y _ => Subtype.ext (x.2.trans y.2.symm)
  have hsmallReach {a b : Nat} (Δ : SemTele.{u} a b) (δ : Slots.{u} a) :
      Small.{u} { γ // Reachable (· = δ) Δ γ } :=
    @Reachable.small a b (· = δ) Δ (hsmallBase δ)
  have hbase {a : Nat} (δ : Slots.{u} a) :
      Cardinal.mk { x : Slots.{u} a // x = δ } < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    rw [Cardinal.mk_eq_one]
    exact Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le
  cases sh with
  | prim s c ord =>
    dsimp only [NodeBranch]
    refine ⟨@small_sigma _ _ _ (fun r => hsmallReach _ ord.1), ?_⟩
    simp only [Cardinal.mk_sigma]
    refine Cardinal.sum_lt_lift_of_isRegular.{u + 1, 0} hreg
      (lt_of_lt_of_le (by simp) hreg.aleph0_le) fun r => ?_
    exact Reachable.card_lt hκ (guardTele_domsIn level _) (hbase ord.1)
  | state k c ord =>
    dsimp only [NodeBranch]
    have h1 : Small.{u} ((f : { f : Fin ((S k).sig.ctors (S k).sort c).nfields //
        ∃ hch : ((hvalid k).ctors c).isChild f = true,
          NestedTarget.isLive S (((hvalid k).ctors c).ordChild f hch).target }) ×
        { d // Reachable (· = fun v => ord.1 (v.castLE (by omega)))
          (childGuard m S hvalid ls level k c f.1 f.2.1) d }) :=
      @small_sigma _ _ _ (fun _ => hsmallReach _ _)
    have h2 : Small.{u} ((r : Fin ((S k).sig.ctors (S k).sort c).nrecFields) ×
        { d // Reachable (· = ord.1) (stateRecGuard m S hvalid ls level k c r) d }) :=
      @small_sigma _ _ _ (fun _ => hsmallReach _ ord.1)
    refine ⟨@small_sum _ _ h1 h2, ?_⟩
    simp only [Cardinal.mk_sum]
    apply Cardinal.add_lt_of_lt hreg.aleph0_le
    · simp only [Cardinal.mk_sigma]
      have hfin : Cardinal.mk { f : Fin ((S k).sig.ctors (S k).sort c).nfields //
          ∃ hch : ((hvalid k).ctors c).isChild f = true,
            NestedTarget.isLive S (((hvalid k).ctors c).ordChild f hch).target } < Cardinal.aleph0 :=
        Cardinal.lt_aleph0_of_finite _
      refine Cardinal.sum_lt_lift_of_isRegular.{u + 1, 0} hreg
        (lt_of_lt_of_le (by simpa using (Cardinal.lift_lt.{u + 1, 0}).mpr hfin) hreg.aleph0_le) fun f => ?_
      exact Reachable.card_lt hκ (guardTele_domsIn level _) (hbase _)
    · simp only [Cardinal.mk_sigma]
      refine Cardinal.sum_lt_lift_of_isRegular.{u + 1, 0} hreg
        (lt_of_lt_of_le (by simp) hreg.aleph0_le) fun r => ?_
      exact Reachable.card_lt hκ (stateRecGuardAux_domsIn m S hvalid ls level k c r _ le_rfl) (hbase ord.1)

/-- Shrunk `WType` alpha/beta family living in `Type u` for `hκ.wType_lt`. -/
noncomputable abbrev WAlpha (I : Inductive ζ₀ ι) : Type u :=
  letI := (nodeShape_small_and_card m S hvalid ls vps level I).1
  Shrink.{u} (NodeShape m S hvalid ls vps level I)

noncomputable abbrev WBeta (I : Inductive ζ₀ ι) (a : WAlpha m S hvalid ls vps level I) : Type u :=
  letI := (nodeShape_small_and_card m S hvalid ls vps level I).1
  let sh := (equivShrink (NodeShape m S hvalid ls vps level I)).symm a
  letI := (nodeBranch_small_and_card m S hvalid ls vps level I sh).1
  Shrink.{u} (NodeBranch m S hvalid ls vps level I sh)

/-- Evaluate a `WType` node directly into a packed constructor value. -/
noncomputable def evalNode (I : Inductive ζ₀ ι) (sh : NodeShape m S hvalid ls vps level I)
    (ch : NodeBranch m S hvalid ls vps level I sh → ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  match sh with
  | .prim s c ord =>
      let vfds : Slots (ι.ctors s c).nfields := fun f => ord.1 (Fin.natAdd ι.nparams f)
      let vrecFds : Slots (ι.ctors s c).nrecFields := fun r =>
        (primRecGuard m ls level I s c r).lam
          (fun d => if h : Reachable (· = ord.1) (primRecGuard m ls level I s c r) d then
            ch ⟨r, ⟨d, h⟩⟩ else ∅) ord.1
      entryValue (tagOf s c) (packFin vfds (tuple vrecFds))
  | .state k c ord =>
      let hc := (hvalid k).ctors c
      let vfds : Slots ((S k).sig.ctors (S k).sort c).nfields := fun f =>
        if hch : hc.isChild f = true then
          if hlive : NestedTarget.isLive S (hc.ordChild f hch).target then
            (childGuard m S hvalid ls level k c f hch).lam
              (fun d => if hd : Reachable (· = fun v => ord.1 (v.castLE (by omega)))
                  (childGuard m S hvalid ls level k c f hch) d then
                ch (.inl ⟨⟨f, hch, hlive⟩, ⟨d, hd⟩⟩) else ∅)
              (fun v => ord.1 (v.castLE (by omega)))
          else ∅
        else ord.1 (Fin.natAdd ι.nparams f)
      let vrecFds : Slots ((S k).sig.ctors (S k).sort c).nrecFields := fun r =>
        (stateRecGuard m S hvalid ls level k c r).lam
          (fun d => if hd : Reachable (· = ord.1) (stateRecGuard m S hvalid ls level k c r) d then
            ch (.inr ⟨r, ⟨d, hd⟩⟩) else ∅) ord.1
      entryValue (tagOf (S k).sort c) (packFin vfds (tuple vrecFds))

/-- Evaluate a `WType` tree into `ZFSet.{u}`. -/
noncomputable def evalTree (I : Inductive ζ₀ ι) :
    WType (WBeta m S hvalid ls vps level I) → ZFSet.{u} :=
  letI := (nodeShape_small_and_card m S hvalid ls vps level I).1
  WType.elim _ fun ⟨a, sub⟩ =>
    let sh := (equivShrink (NodeShape m S hvalid ls vps level I)).symm a
    letI := (nodeBranch_small_and_card m S hvalid ls vps level I sh).1
    evalNode m S hvalid ls vps level I sh fun b =>
      sub (equivShrink (NodeBranch m S hvalid ls vps level I sh) b)

theorem evalNode_mem_type (I : Inductive ζ₀ ι) (sh : NodeShape m S hvalid ls vps level I)
    (ch : NodeBranch m S hvalid ls vps level I sh → ZFSet.{u})
    (hch : ∀ b, ch b ∈ U_ level) :
    evalNode m S hvalid ls vps level I sh ch ∈ U_ level := by
  classical
  have hord_mem {a k : Nat} {Δ : SemTele.{u} a (a + k)} (hdoms : Δ.DomsIn level)
      {base : Slots.{u} a} {γ : Slots.{u} (a + k)} (hreach : Reachable (· = base) Δ γ)
      (f : Fin k) : γ (Fin.natAdd a f) ∈ U_ level := by
    induction k with
    | zero => exact Fin.elim0 f
    | succ k ih =>
      cases Δ with
      | snoc Δ d =>
        have .snoc hdomsΔ hd := hdoms
        cases f using Fin.lastCases with
        | last =>
          exact mem_type_of_mem (hd (Fin.init γ)) (Reachable.last hreach)
        | cast f' =>
          have h := ih hdomsΔ (Reachable.init hreach) f'
          simpa [Fin.init] using h
  cases sh with
  | prim s c ord =>
    unfold evalNode
    refine pair_mem_type (numeral_mem_type level _)
      (packFin_mem_type (fun f => hord_mem (guardTele_domsIn level _) ord.2 f)
        (tuple_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit fun r => ?_))
    refine SemTele.lam_mem_type (guardTele_domsIn level _) fun d hd => ?_
    have hd' : Reachable (· = ord.1) (primRecGuard m ls level I s c r) d := hd
    rw [dite_eq_left hd']
    exact hch _
  | state k c ord =>
    unfold evalNode
    refine pair_mem_type (numeral_mem_type level _)
      (packFin_mem_type (fun f => ?_)
        (tuple_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit fun r => ?_))
    · split
      · split
        · refine SemTele.lam_mem_type (guardTele_domsIn level _) fun d hd => ?_
          have hd' : Reachable (· = fun v => ord.1 (v.castLE (by omega)))
              (childGuard m S hvalid ls level k c f _) d := hd
          rw [dite_eq_left hd']
          exact hch _
        · exact empty_mem_type
      · exact hord_mem (stateOrdGuardAux_domsIn m S hvalid ls level k c _ le_rfl) ord.2 f
    · refine SemTele.lam_mem_type (stateRecGuardAux_domsIn m S hvalid ls level k c r _ le_rfl) fun d hd => ?_
      have hd' : Reachable (· = ord.1) (stateRecGuard m S hvalid ls level k c r) d := hd
      rw [dite_eq_left hd']
      exact hch _

theorem evalTree_mem_type (I : Inductive ζ₀ ι) (t : WType (WBeta m S hvalid ls vps level I)) :
    evalTree m S hvalid ls vps level I t ∈ U_ level := by
  induction t with
  | mk a sub ih =>
    exact evalNode_mem_type m S hvalid ls vps level I _ _ fun b => ih _

/-- The single `WType`-generated closed set `W ∈ U_ level` containing all container and primary values. -/
noncomputable def closedSet (I : Inductive ζ₀ ι) : ZFSet.{u} :=
  range (evalTree m S hvalid ls vps level I)

theorem closedSet_mem_type (I : Inductive ζ₀ ι) :
    closedSet m S hvalid ls vps level I ∈ U_ level := by
  have hκ := Cardinal.inaccessible_isInaccessible.{u} level
  have := (nodeShape_small_and_card m S hvalid ls vps level I).1
  have hαLift : Cardinal.lift.{u + 1} (Cardinal.mk (WAlpha m S hvalid ls vps level I)) <
      Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    have h := (nodeShape_small_and_card m S hvalid ls vps level I).2
    rwa [Cardinal.lift_mk_shrink'' (NodeShape m S hvalid ls vps level I)]
  have hα : Cardinal.mk (WAlpha m S hvalid ls vps level I) < Cardinal.inaccessible.{u} level :=
    Cardinal.lift_lt.mp hαLift
  have hβ (a : WAlpha m S hvalid ls vps level I) :
      Cardinal.mk (WBeta m S hvalid ls vps level I a) < Cardinal.inaccessible.{u} level := by
    let sh := (equivShrink (NodeShape m S hvalid ls vps level I)).symm a
    have := (nodeBranch_small_and_card m S hvalid ls vps level I sh).1
    have hLift : Cardinal.lift.{u + 1} (Cardinal.mk (WBeta m S hvalid ls vps level I a)) <
        Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
      have h := (nodeBranch_small_and_card m S hvalid ls vps level I sh).2
      rwa [Cardinal.lift_mk_shrink'' (NodeBranch m S hvalid ls vps level I sh)]
    exact Cardinal.lift_lt.mp hLift
  have hw : Cardinal.mk (WType (WBeta m S hvalid ls vps level I)) < Cardinal.inaccessible.{u} level :=
    hκ.wType_lt hα hβ
  have hwShrink : Cardinal.mk (Shrink.{u} (WType (WBeta m S hvalid ls vps level I))) <
      Cardinal.inaccessible.{u} level := by
    rwa [Cardinal.mk_congr (equivShrink _).symm]
  exact range_mem_type hwShrink (evalTree_mem_type m S hvalid ls vps level I)

/-- Every value `v` built by `evalNode` from children in `closedSet` lies in `closedSet`. -/
theorem evalNode_mem_closedSet (I : Inductive ζ₀ ι) (sh : NodeShape m S hvalid ls vps level I)
    (ch : NodeBranch m S hvalid ls vps level I sh → ZFSet.{u})
    (hch : ∀ b, ch b ∈ closedSet m S hvalid ls vps level I) :
    evalNode m S hvalid ls vps level I sh ch ∈ closedSet m S hvalid ls vps level I := by
  have := (nodeShape_small_and_card m S hvalid ls vps level I).1
  have := (nodeBranch_small_and_card m S hvalid ls vps level I sh).1
  let a : WAlpha m S hvalid ls vps level I := equivShrink _ sh
  have hsh : (equivShrink (NodeShape m S hvalid ls vps level I)).symm a = sh :=
    (equivShrink _).symm_apply_apply sh
  have htree (b : NodeBranch m S hvalid ls vps level I sh) :
      ∃ t, evalTree m S hvalid ls vps level I t = ch b := mem_range.mp (hch b)
  let sub : WBeta m S hvalid ls vps level I a → WType (WBeta m S hvalid ls vps level I) := fun b =>
    letI := (nodeBranch_small_and_card m S hvalid ls vps level I
      ((equivShrink (NodeShape m S hvalid ls vps level I)).symm a)).1
    (htree (hsh ▸ (equivShrink _).symm b)).choose
  refine mem_range.mpr ⟨WType.mk a sub, ?_⟩
  have heq : ∀ (sh' : NodeShape m S hvalid ls vps level I) (h : sh' = sh)
      (sub' : letI := (nodeBranch_small_and_card m S hvalid ls vps level I sh').1
        Shrink.{u} (NodeBranch m S hvalid ls vps level I sh') →
          WType (WBeta m S hvalid ls vps level I)),
      (∀ (b : NodeBranch m S hvalid ls vps level I sh'),
        letI := (nodeBranch_small_and_card m S hvalid ls vps level I sh').1
        evalTree m S hvalid ls vps level I (sub' (equivShrink _ b)) = ch (h ▸ b)) →
      evalNode m S hvalid ls vps level I sh' (fun b =>
        letI := (nodeBranch_small_and_card m S hvalid ls vps level I sh').1
        evalTree m S hvalid ls vps level I (sub' (equivShrink _ b))) =
      evalNode m S hvalid ls vps level I sh ch := by
    intro sh' h sub' hsub
    subst h
    congr 1
    funext b
    exact hsub b
  exact heq _ hsh sub fun b => by
    simp only [sub, Equiv.symm_apply_apply]
    exact (htree (hsh ▸ b)).choose_spec

end FixedParams

end NestedModel

end Metalean
