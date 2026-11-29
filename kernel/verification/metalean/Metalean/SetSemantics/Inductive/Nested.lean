/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive.Universe
public import Metalean.SetTheory.ZFC.Coding
import Metalean.SetTheory.ZFC.VonNeumann
import Metalean.SetTheory.ZFC.Aczel.Universe

/-! # Rank, packing, and helper lemmas for nested inductive set models -/

@[expose] public section

universe u

namespace Metalean

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

/-! ## Von Neumann rank lemmas for pairs, Aczel application, tuples, and `packFin` -/

theorem rank_fst_lt_pair (a b : ZFSet.{u}) :
    ZFSet.rank a < ZFSet.rank (pair a b) := by
  have h1 : a ∈ ({a} : ZFSet.{u}) := mem_singleton.mpr rfl
  have h2 : ({a} : ZFSet.{u}) ∈ pair a b := by simp [pair]
  exact (ZFSet.rank_lt_of_mem h1).trans (ZFSet.rank_lt_of_mem h2)

theorem rank_snd_lt_pair (a b : ZFSet.{u}) :
    ZFSet.rank b < ZFSet.rank (pair a b) := by
  have h1 : b ∈ ({a, b} : ZFSet.{u}) := by simp
  have h2 : ({a, b} : ZFSet.{u}) ∈ pair a b := by simp [pair]
  exact (ZFSet.rank_lt_of_mem h1).trans (ZFSet.rank_lt_of_mem h2)

theorem rank_snd_le (p : ZFSet.{u}) :
    ZFSet.rank (snd p) ≤ ZFSet.rank p := by
  by_cases h : ∃ a b, p = pair a b
  · obtain ⟨a, b, rfl⟩ := h
    rw [snd_pair]
    exact (rank_snd_lt_pair a b).le
  · rw [snd, dite_eq_right h, rank_empty]
    exact bot_le

theorem rank_aczel_app_le (fn x : ZFSet.{u}) :
    ZFSet.rank (Aczel.app fn x) ≤ ZFSet.rank fn := by
  rw [ZFSet.rank_le_iff]
  intro z hz
  obtain ⟨p, hp, _, rfl⟩ := Aczel.mem_app.mp hz
  exact lt_of_le_of_lt (rank_snd_le p) (ZFSet.rank_lt_of_mem hp)

theorem rank_aczel_apps_le {k : Nat} (fn : ZFSet.{u}) (xs : Fin k → ZFSet.{u}) :
    ZFSet.rank (Aczel.apps fn xs) ≤ ZFSet.rank fn := by
  induction k generalizing fn with
  | zero => simp [Aczel.apps]
  | succ k ih =>
    rw [Aczel.apps_succ]
    exact (ih (Aczel.app fn (xs 0)) (fun i => xs i.succ)).trans (rank_aczel_app_le fn (xs 0))

/-! ## Parameter-independent constructor packing (`packFin`) -/

noncomputable def packFin : {k : Nat} → Slots.{u} k → ZFSet.{u} → ZFSet.{u}
  | 0, _, tail => tail
  | k + 1, vfds, tail => packFin (Fin.init vfds) (pair (vfds (Fin.last k)) tail)

theorem SemTele.pack_eq_packFin {a k : Nat} (Δ : SemTele.{u} a (a + k))
    (vps : Slots.{u} a) (vfds : Slots.{u} k) (tail : ZFSet.{u}) :
    SemTele.pack Δ (Fin.append vps vfds) tail = packFin vfds tail := by
  induction k generalizing tail with
  | zero =>
    cases Δ with
    | nil => rfl
    | snoc Δ' _ => exact absurd Δ'.le (Nat.not_succ_le_self _)
  | succ k ih =>
    cases Δ with
    | snoc Δ' domain =>
      have happ : Fin.append vps vfds = Fin.snoc (Fin.append vps (Fin.init vfds)) (vfds (Fin.last k)) := by
        rw [← Fin.append_snoc, Fin.snoc_init_self]
      rw [happ]
      simpa only [SemTele.pack, Fin.init_snoc, Fin.snoc_last, packFin] using
        ih Δ' (Fin.init vfds) (pair (vfds (Fin.last k)) tail)

theorem packFin_inj {k : Nat} {vfds₁ vfds₂ : Slots.{u} k} {tail₁ tail₂ : ZFSet.{u}}
    (h : packFin vfds₁ tail₁ = packFin vfds₂ tail₂) :
    vfds₁ = vfds₂ ∧ tail₁ = tail₂ := by
  induction k generalizing tail₁ tail₂ with
  | zero => exact ⟨Subsingleton.elim _ _, h⟩
  | succ k ih =>
    have ⟨hinit, hpair⟩ := ih h
    have ⟨hlast, htail⟩ := pair_inj.mp hpair
    refine ⟨?_, htail⟩
    rw [← Fin.snoc_init_self vfds₁, ← Fin.snoc_init_self vfds₂, hinit, hlast]

theorem tuple_inj {k : Nat} {v₁ v₂ : Fin k → ZFSet.{u}}
    (h : tuple v₁ = tuple v₂) : v₁ = v₂ := by
  have h1 := congrArg (tupleValues k) h
  simpa only [tupleValues_tuple] using h1

theorem rank_le_packFin_tail {k : Nat} (vfds : Slots.{u} k) (tail : ZFSet.{u}) :
    ZFSet.rank tail ≤ ZFSet.rank (packFin vfds tail) := by
  induction k generalizing tail with
  | zero => exact le_rfl
  | succ k ih =>
    exact (rank_snd_lt_pair (vfds (Fin.last k)) tail).le.trans (ih _ _)

theorem rank_lt_packFin {k : Nat} (vfds : Slots.{u} k) (tail : ZFSet.{u}) (f : Fin k) :
    ZFSet.rank (vfds f) < ZFSet.rank (packFin vfds tail) := by
  induction k generalizing tail with
  | zero => exact Fin.elim0 f
  | succ k ih =>
    cases f using Fin.lastCases with
    | last =>
      exact lt_of_lt_of_le (rank_fst_lt_pair (vfds (Fin.last k)) tail)
        (rank_le_packFin_tail (Fin.init vfds) _)
    | cast f =>
      exact ih (Fin.init vfds) (pair (vfds (Fin.last k)) tail) f

theorem rank_lt_tuple {k : Nat} (v : Fin k → ZFSet.{u}) (r : Fin k) :
    ZFSet.rank (v r) < ZFSet.rank (tuple v) := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ k ih =>
    cases r using Fin.cases with
    | zero => exact rank_fst_lt_pair (v 0) _
    | succ r => exact (ih (fun i => v i.succ) r).trans (rank_snd_lt_pair (v 0) _)

theorem rank_lt_entryValue_ord {k r : Nat} (tag : Nat)
    (vfds : Slots.{u} k) (vrecFds : Slots.{u} r) (f : Fin k) :
    ZFSet.rank (vfds f) < ZFSet.rank (entryValue tag (packFin vfds (tuple vrecFds))) :=
  (rank_lt_packFin vfds (tuple vrecFds) f).trans (rank_snd_lt_pair (numeral tag) _)

theorem rank_lt_entryValue_rec {k r : Nat} (tag : Nat)
    (vfds : Slots.{u} k) (vrecFds : Slots.{u} r) (j : Fin r) :
    ZFSet.rank (vrecFds j) < ZFSet.rank (entryValue tag (packFin vfds (tuple vrecFds))) :=
  (lt_of_lt_of_le (rank_lt_tuple vrecFds j) (rank_le_packFin_tail vfds (tuple vrecFds))).trans
    (rank_snd_lt_pair (numeral tag) _)

theorem packFin_mem_type {k level : Nat} {vfds : Slots.{u} k} {tail : ZFSet.{u}}
    (hfds : ∀ f, vfds f ∈ U_ level) (htail : tail ∈ U_ level) :
    packFin vfds tail ∈ U_ level := by
  induction k generalizing tail with
  | zero => exact htail
  | succ k ih =>
    exact ih (fun f => hfds f.castSucc) (pair_mem_type (hfds (Fin.last k)) htail)

theorem entryValue_packFin_inj {m : Nat} {nctors : Fin m → Nat}
    {s : Fin m} {c₁ c₂ : Fin (nctors s)}
    {k₁ k₂ r₁ r₂ : Nat}
    {vfds₁ : Slots.{u} k₁} {vfds₂ : Slots.{u} k₂}
    {vrecFds₁ : Slots.{u} r₁} {vrecFds₂ : Slots.{u} r₂}
    (h : entryValue (tagOf s c₁) (packFin vfds₁ (tuple vrecFds₁)) =
      entryValue (tagOf s c₂) (packFin vfds₂ (tuple vrecFds₂))) :
    c₁ = c₂ := by
  have ⟨htag, _⟩ := pair_inj.mp h
  have heq := tagOf_injective (numeral_injective htag)
  exact eq_of_heq (Sigma.ext_iff.mp heq).2

theorem entryValue_packFin_eq_fields {tag k r : Nat}
    {vfds₁ vfds₂ : Slots.{u} k} {vrecFds₁ vrecFds₂ : Slots.{u} r}
    (h : entryValue tag (packFin vfds₁ (tuple vrecFds₁)) =
      entryValue tag (packFin vfds₂ (tuple vrecFds₂))) :
    vfds₁ = vfds₂ ∧ vrecFds₁ = vrecFds₂ := by
  have ⟨_, hpack⟩ := pair_inj.mp h
  have ⟨hfds, htup⟩ := packFin_inj hpack
  exact ⟨hfds, tuple_inj htup⟩

/-! ## `SemTele` helper lemmas for empty codomains and `U_ level` membership -/

theorem SemTele.pi_empty_eq_empty {a b : Nat} (Δ : SemTele.{u} a b)
    (γ : Slots.{u} a) {fn : ZFSet.{u}} (h : fn ∈ SemTele.pi (fun _ => ∅) Δ γ) :
    fn = ∅ := by
  induction Δ generalizing fn with
  | nil => exact (notMem_empty fn h).elim
  | snoc Δ domain ih =>
    have h1 : fn ∈ SemTele.pi (fun current => Aczel.pi (domain current) (fun _ => ∅)) Δ γ := h
    rw [← SemTele.lamAt_id Δ _ γ fn h1]
    have hstep (current : Slots.{u} _) (g : ZFSet.{u})
        (hg : g ∈ Aczel.pi (domain current) (fun _ => ∅)) : g = ∅ := by
      rw [← Aczel.lam_app hg]
      exact Aczel.lam_eq_empty fun x hx => by
        have hmx := Aczel.app_mem hg hx
        rw [app_map hx] at hmx
        exact (notMem_empty _ hmx).elim
    have hcongr := SemTele.lamAt_congr Δ (leaf := fun _ v => v) (leaf' := fun _ _ => ∅)
      hstep γ fn h1
    rw [hcongr]
    dsimp only [SemTele.lamAt, SemTele.foldAt]
    clear hcongr hstep h1 h fn domain ih
    induction Δ with
    | nil => rfl
    | snoc Δ dom ih' =>
      change SemTele.lam (fun current => Aczel.lam (dom current) (fun _ => ∅)) Δ γ = ∅
      have hlam : ∀ current, Aczel.lam (dom current) (fun _ => ∅) = ∅ :=
        fun current => Aczel.lam_eq_empty fun _ _ => rfl
      simp only [hlam]
      exact ih'

theorem SemTele.lam_mem_type {a b level : Nat} {Δ : SemTele.{u} a b}
    (hdoms : Δ.DomsIn level) {base : Slots.{u} a} {leaf : Dom.{u} b}
    (hleaf : ∀ γ, Reachable (· = base) Δ γ → leaf γ ∈ U_ level) :
    SemTele.lam leaf Δ base ∈ U_ level := by
  induction hdoms generalizing base with
  | nil => exact hleaf base (.nil rfl)
  | @snoc _ Δ domain _ hdomain ih =>
    refine ih (fun current hcurrent => ?_)
    have hdom := hdomain current
    refine mem_type_of_mem (piMap_mem_type hdom (a := _)
      (b := map (fun x => {leaf (current.snoc x)}) (domain current))
      (fun x hx => by
        rw [app_map hx]
        exact singleton_mem_type (hleaf (current.snoc x)
          (.snoc (by simpa using hcurrent) (by simpa using hx))))) ?_
    refine Aczel.lam_mem_piMap fun x hx => ?_
    rw [app_map hx]
    exact mem_singleton.mpr rfl

end Metalean
