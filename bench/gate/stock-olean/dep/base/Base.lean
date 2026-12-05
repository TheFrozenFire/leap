/-! A dependency package the gate builds with leap alone; `top`'s modules are converted over it. -/

@[noinline] def scaleB (k n : Nat) : Nat := k * n + 1

/-- Polymorphic and recursive: compiled as `lenB._redArg`. -/
def lenB {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => lenB xs + 1
