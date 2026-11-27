module
public section

/-! A function whose congruence theorem casts its proof argument: simp realizes `siblingBound.congr_simp` wherever it
rewrites the bound. -/

def siblingBound (n : Nat) (_h : n < 10) : Nat := n
