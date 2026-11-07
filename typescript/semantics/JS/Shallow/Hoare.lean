import JS.Shallow.Model

/-!
# Loop invariants of models

The obligations of a loop's `@invariant` tags are stated over the loop's pieces: its test `c`, its
body `b`, its measure `μ` and, for a `for` loop, its update `u`. `LoopStep` says that from a state
of the invariant the test is defined, and when it holds the body runs without getting stuck,
either to a state of the invariant with a smaller measure or out of the loop. `whileLoop_inv`
and `forLoop_inv` give the loop's outcome from these facts: it is not stuck, and a normal
completion ends in a state of the invariant whose test is false, or comes from a `break`.
-/

namespace JS.Shallow

namespace SM

variable {σ ρ : Type}

/-- An iteration of `while (c) b` from a state of the invariant `I`. -/
def LoopStep (c : σ → Option Bool) (b : SM σ ρ Unit) (μ : σ → Nat) (I : σ → Prop) (s : σ) : Prop :=
  match c s with
  | some true =>
    match b s with
    | .ok () s' | .cont none s' => I s' ∧ μ s' < μ s
    | .stuck => False
    | _ => True
  | some false => True
  | none => False

/-- An iteration of `for (; c; u) b` from a state of the invariant `I`. -/
def ForStep (c : σ → Option Bool) (u b : SM σ ρ Unit) (μ : σ → Nat) (I : σ → Prop) (s : σ) : Prop :=
  match c s with
  | some true =>
    match b s with
    | .ok () s' | .cont none s' =>
      match u s' with
      | .ok () s'' => I s'' ∧ μ s'' < μ s
      | .stuck => False
      | _ => True
    | .stuck => False
    | _ => True
  | some false => True
  | none => False

/-- The outcome of a loop from a state of the invariant: not stuck, and a normal completion is
the exit at a false test or a `break` of the body. -/
def LoopExit (c : σ → Option Bool) (b : SM σ ρ Unit) (I : σ → Prop) (r : Res σ ρ Unit) : Prop :=
  r ≠ .stuck ∧ ∀ s', r = .ok () s' → (I s' ∧ c s' = some false) ∨ ∃ s₀, I s₀ ∧ c s₀ = some true ∧ b s₀ = .brk none s'

theorem whileLoop_inv {c : σ → Option Bool} {b : SM σ ρ Unit} {μ : σ → Nat} {I : σ → Prop}
    (h : ∀ s, I s → LoopStep c b μ I s) : ∀ s, I s → LoopExit c b I (whileLoop [] μ (lift c) b s) := by
  intro s
  induction hn : μ s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro hI
    have hs := h s hI
    rw [whileLoop_eq]
    unfold LoopStep at hs
    cases hc : c s with
    | none => rw [hc] at hs; exact hs.elim
    | some v =>
      rw [hc] at hs
      cases v with
      | false =>
        simp only [lift, hc]
        exact ⟨by simp, fun s' h' => .inl (by cases h'; exact ⟨hI, hc⟩)⟩
      | true =>
        simp only [lift, hc]
        cases hb : b s with
        | stuck => rw [hb] at hs; exact hs.elim
        | ok u s' =>
          rw [hb] at hs
          obtain ⟨hI', hlt⟩ := hs
          simp only [afterBody, hlt, ↓reduceIte]
          exact ih _ (hn ▸ hlt) s' rfl hI'
        | cont l s' =>
          cases l with
          | none =>
            rw [hb] at hs
            obtain ⟨hI', hlt⟩ := hs
            simp only [afterBody, continues, hlt, ↓reduceIte]
            exact ih _ (hn ▸ hlt) s' rfl hI'
          | some l =>
            simp only [afterBody, continues, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by simp, fun s' h' => by cases h'⟩
        | brk l s' =>
          cases l with
          | none =>
            simp only [afterBody]
            exact ⟨by simp, fun s'' h' => .inr ⟨s, hI, hc, by cases h'; exact hb⟩⟩
          | some l =>
            simp only [afterBody]
            exact ⟨by simp, fun s' h' => by cases h'⟩
        | ret r s' =>
          simp only [afterBody]
          exact ⟨by simp, fun s' h' => by cases h'⟩

/-- The outcome of a `for` loop from a state of the invariant. -/
def ForExit (c : σ → Option Bool) (b : SM σ ρ Unit) (I : σ → Prop) (r : Res σ ρ Unit) : Prop :=
  r ≠ .stuck ∧ ∀ s', r = .ok () s' → (I s' ∧ c s' = some false) ∨ ∃ s₀, I s₀ ∧ c s₀ = some true ∧ b s₀ = .brk none s'

theorem forLoop_inv {c : σ → Option Bool} {u b : SM σ ρ Unit} {μ : σ → Nat} {I : σ → Prop}
    (h : ∀ s, I s → ForStep c u b μ I s) : ∀ s, I s → ForExit c b I (forLoop [] μ (lift c) u b s) := by
  intro s
  induction hn : μ s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro hI
    have hs := h s hI
    rw [forLoop_eq]
    unfold ForStep at hs
    cases hc : c s with
    | none => simp only [hc] at hs
    | some v =>
      simp only [hc] at hs
      cases v with
      | false =>
        simp only [lift, hc]
        exact ⟨by simp, fun s' h' => .inl (by cases h'; exact ⟨hI, hc⟩)⟩
      | true =>
        simp only [lift, hc]
        have next : ∀ s', I s' → μ s' < μ s → ForExit c b I (forLoop [] μ (lift c) u b s') :=
          fun s' hI' hlt => ih _ (hn ▸ hlt) s' rfl hI'
        cases hb : b s with
        | stuck => simp only [hb] at hs
        | ok x s' =>
          simp only [hb] at hs
          simp only [afterBody]
          cases hu : u s' with
          | ok y s'' => simp only [hu] at hs; obtain ⟨hI', hlt⟩ := hs; simp only [hlt, ↓reduceIte]; exact next s'' hI' hlt
          | stuck => simp only [hu] at hs
          | brk l s'' => exact ⟨by simp, fun _ h' => by cases h'⟩
          | cont l s'' => exact ⟨by simp, fun _ h' => by cases h'⟩
          | ret r s'' => exact ⟨by simp, fun _ h' => by cases h'⟩
        | cont l s' =>
          cases l with
          | none =>
            simp only [hb] at hs
            simp only [afterBody, continues, ↓reduceIte]
            cases hu : u s' with
            | ok y s'' => simp only [hu] at hs; obtain ⟨hI', hlt⟩ := hs; simp only [hlt, ↓reduceIte]; exact next s'' hI' hlt
            | stuck => simp only [hu] at hs
            | brk l s'' => exact ⟨by simp, fun _ h' => by cases h'⟩
            | cont l s'' => exact ⟨by simp, fun _ h' => by cases h'⟩
            | ret r s'' => exact ⟨by simp, fun _ h' => by cases h'⟩
          | some l =>
            simp only [afterBody, continues, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by simp, fun s' h' => by cases h'⟩
        | brk l s' =>
          cases l with
          | none =>
            simp only [afterBody]
            exact ⟨by simp, fun s'' h' => .inr ⟨s, hI, hc, by cases h'; exact hb⟩⟩
          | some l =>
            simp only [afterBody]
            exact ⟨by simp, fun s' h' => by cases h'⟩
        | ret r s' =>
          simp only [afterBody]
          exact ⟨by simp, fun s' h' => by cases h'⟩

end SM

end JS.Shallow
