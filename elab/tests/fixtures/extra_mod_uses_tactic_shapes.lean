/-! The tactic shapes of the kernel proof's modules that stock records `Init.Meta` and `Lean.Meta.Tactic.SplitIf`
uses for (`Proof.Nbe.QuoteSort`, `Proof.Nbe.QuotFootprint`): a macro of `repeat'`, `first`, `dsimp!` with a
configuration and `simp only` with a simproc; `obtain`, `cases` and `split`. -/

macro "fixture_reduce " h:ident : tactic => `(tactic|
  (repeat' first
   | dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident ⊢
   | simp only [Bool.false_eq_true, ↓reduceIte] at $h:ident ⊢))

theorem fixtureReduce (n : Nat) (h : (if false = true then 0 else n + 0) = 1) : n = 1 := by
  fixture_reduce h
  exact h

theorem fixtureObtain (p : ∃ n : Nat, n = 1 ∧ True) : ∃ n : Nat, n = 1 := by
  obtain ⟨n, hn, _⟩ := p
  cases hn
  exact ⟨1, rfl⟩

theorem fixtureSplit (b : Bool) (n : Nat) : (if b then n else n) = n := by
  split <;> rfl
