/-! A tactic macro another module uses, as the kernel proof's `quote_reduce` (`Proof.Nbe.QuoteBinder`). -/

macro "fixture_reduce " h:ident : tactic => `(tactic|
  (repeat' first
   | dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident ⊢
   | simp only [Bool.false_eq_true, ↓reduceIte] at $h:ident ⊢))
