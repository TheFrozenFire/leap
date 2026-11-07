import JS.Shallow.Model

/-!
# Loop invariants of models

The obligations of a loop's `@invariant` tags are stated over the loop's pieces: its test `c`, its
body `b`, its measure `μ` and, for a `for` loop, its update `u`. `LoopStep` says that from a state
of the invariant the test is defined, and when it holds the body runs without getting stuck or
leaving by a labelled `break` or `continue`, either to a state of the invariant with a smaller
measure or out of the loop. `whileLoop_inv` and `forLoop_inv` give the loop's outcome from these
facts: `LoopExit`.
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
    | .brk none _ | .ret _ _ => True
    | _ => False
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
      | _ => False
    | .brk none _ | .ret _ _ => True
    | _ => False
  | some false => True
  | none => False

/-- The outcome `r` of a loop from a state of the invariant: a normal completion at a state of
the invariant whose test is false or by a `break` of the body, or a `return` of the body, each
from a state of the invariant whose test holds. -/
def LoopExit (c : σ → Option Bool) (b : SM σ ρ Unit) (I : σ → Prop) : Res σ ρ Unit → Prop
  | .ok () s' => (I s' ∧ c s' = some false) ∨ ∃ s₀, I s₀ ∧ c s₀ = some true ∧ b s₀ = .brk none s'
  | .ret v s' => ∃ s₀, I s₀ ∧ c s₀ = some true ∧ b s₀ = .ret v s'
  | _ => False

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
        exact .inl ⟨hI, hc⟩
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
          | some l => rw [hb] at hs; exact hs.elim
        | brk l s' =>
          cases l with
          | none =>
            simp only [afterBody]
            exact .inr ⟨s, hI, hc, hb⟩
          | some l => rw [hb] at hs; exact hs.elim
        | ret r s' =>
          simp only [afterBody]
          exact ⟨s, hI, hc, hb⟩

theorem forLoop_inv {c : σ → Option Bool} {u b : SM σ ρ Unit} {μ : σ → Nat} {I : σ → Prop}
    (h : ∀ s, I s → ForStep c u b μ I s) : ∀ s, I s → LoopExit c b I (forLoop [] μ (lift c) u b s) := by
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
        exact .inl ⟨hI, hc⟩
      | true =>
        simp only [lift, hc]
        have next : ∀ s', I s' → μ s' < μ s → LoopExit c b I (forLoop [] μ (lift c) u b s') :=
          fun s' hI' hlt => ih _ (hn ▸ hlt) s' rfl hI'
        have step : ∀ s', (match u s' with | .ok () s'' => I s'' ∧ μ s'' < μ s | _ => False) →
            LoopExit c b I (match u s' with
              | .ok () s₃ => if μ s₃ < μ s then forLoop [] μ (lift c) u b s₃ else .stuck
              | .brk l s₃ => .brk l s₃
              | .cont l s₃ => .cont l s₃
              | .ret r s₃ => .ret r s₃
              | .stuck => .stuck) := by
          intro s' hu
          cases hu' : u s' with
          | ok y s'' => rw [hu'] at hu; obtain ⟨hI', hlt⟩ := hu; simp only [hlt, ↓reduceIte]; exact next s'' hI' hlt
          | _ => rw [hu'] at hu; exact hu.elim
        cases hb : b s with
        | stuck => simp only [hb] at hs
        | ok x s' =>
          simp only [hb] at hs
          exact step s' hs
        | cont l s' =>
          cases l with
          | none =>
            simp only [hb] at hs
            simp only [afterBody, continues, ↓reduceIte]
            exact step s' hs
          | some l => simp only [hb] at hs
        | brk l s' =>
          cases l with
          | none =>
            simp only [afterBody]
            exact .inr ⟨s, hI, hc, hb⟩
          | some l => simp only [hb] at hs
        | ret r s' =>
          simp only [afterBody]
          exact ⟨s, hI, hc, hb⟩

end SM

end JS.Shallow
