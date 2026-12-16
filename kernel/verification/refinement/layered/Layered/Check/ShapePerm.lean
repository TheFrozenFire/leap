import Metalean.Checker.Value.PartialHead

/-!
# The Ordinary-Before-Recursive Field Permutation

A constructor's fields in source order are split by whether their positivity shape is recursive. The canonical
permutation lists the ordinary positions in order, then the recursive ones in order: canonical slot `o` sits at
source position `toLean o`, and the first slots are exactly the ordinary positions.
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value

namespace Layered.Check

/-- The source positions `0 … k-1`, the non-recursive ones first, each class in order. -/
def partitionOrder (k : Nat) (rec : Fin k → Bool) : List (Fin k) :=
  (List.finRange k).filter (fun j => !rec j) ++ (List.finRange k).filter rec








end Layered.Check
