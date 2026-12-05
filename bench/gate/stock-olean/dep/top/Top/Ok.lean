import Base

/-! Taken over the leap-built `Base` of the dependency set: its compiled code calls `scaleB`. -/

def useScaleB (n : Nat) : Nat := scaleB 2 n + 1
