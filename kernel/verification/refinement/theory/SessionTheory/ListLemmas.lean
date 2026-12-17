/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.Forall2

/-!
# List lemmas shared by the model and layered proofs
-/

@[expose] public section

universe u v

/-- Corresponding entries of `Forall₂`-related lists are related. -/
theorem List.Forall₂.getElem {α : Type u} {β : Type v} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (i : Nat) (h₁ : i < l₁.length) (h₂ : i < l₂.length) : R l₁[i] l₂[i] :=
  h.get h₁ h₂
