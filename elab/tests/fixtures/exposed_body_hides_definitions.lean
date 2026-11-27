module

public section

set_option pp.mvars false

def hiddenBound : Nat := 5

-- An exposed instance's body is elaborated in the public scope, where `hiddenBound` does not unfold.
/--
error: Type mismatch
  rfl
has type
  ?_ = ?_
but is expected to have type
  hiddenBound = 5

Note: The following definitions were not unfolded because their definition is not exposed:
  hiddenBound ↦ 1
-/
#guard_msgs in
instance eqInst : Inhabited (PLift (hiddenBound = 5)) := ⟨⟨(rfl : hiddenBound = 5)⟩⟩

-- A definition's body is elaborated outside the public scope.
def privateUse : PLift (hiddenBound = 5) := ⟨(rfl : hiddenBound = 5)⟩

structure Defaults where
  n : Nat := hiddenBound
  m : Nat := 1

-- A private term inside an exposed body leaves the public scope: the default values' auxiliary definitions unfold.
instance : Inhabited Defaults where
  default := private {}
