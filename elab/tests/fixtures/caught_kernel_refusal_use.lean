module
public import CompPoly.Bivariate.Bytes
public section

/-! The theorem the kernel checked after refusing the one of the same name is the imported module's constant. -/

/-- info: 'flippedRetried' does not depend on any axioms -/
#guard_msgs in
#print axioms flippedRetried

/-! A refused theorem whose refusal Lean code caught, in an environment it kept: the module's constant is the axiom
the kernel checked in its place, never the refused proof. -/

/-- info: 'flippedIteThm' depends on axioms: [flippedIteThm] -/
#guard_msgs in
#print axioms flippedIteThm
