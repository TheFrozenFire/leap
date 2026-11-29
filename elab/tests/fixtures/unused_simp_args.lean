module

/-! `simp`'s unused arguments as stock's linter finds them. A `let` the simprocs' discrimination tree unfolds while it
matches a term is used, also in a branch `reduceIte` then drops; what a discharger's `simp` records belongs to the
discharger goal's info hole, which no tree has. The one unused argument is the `let` of `untouched`. -/

public theorem let_in_dropped_branch (n : Nat) (hodd : ¬ n % 2 = 1) : True := by
  let s : Nat → Nat := fun k => k + 1
  have : (if n % 2 = 1 then s n else n) = n := by simp [s, hodd]
  trivial

public theorem let_under_false (n : Nat) : True := by
  let s : Nat → Nat := fun k => k + 1
  have : (if False then s n else n) = n := by simp [s]
  trivial

public theorem let_with_reduce_ite (n : Nat) (hodd : ¬ n % 2 = 1) : True := by
  let s : Nat → Nat := fun k => k + 1
  have : (if n % 2 = 1 then s n else n) = n := by simp only [s, hodd, ↓reduceIte]
  trivial

public def f (n : Nat) : Nat := n

public theorem f_eq (n : Nat) (_ : 0 < n) : f n = n := by unfold f; rfl

public theorem discharger_simp (n : Nat) (h : 0 < n) : f n = n := by
  simp (disch := (first | (simp -failIfUnchanged only [Nat.add_zero] <;> omega) | fail)) only [f_eq]

public theorem untouched (n : Nat) : True := by
  let s : Nat → Nat := fun k => k + 1
  have : n = n := by simp [s]
  trivial
