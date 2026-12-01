import CompPoly.Data.Bytes.Bias
import CompPoly.Bivariate.Bytes

-- Two imports register a `cases` eliminator for `Nat`: `cases` takes the one later in this module's import order,
-- `CompPoly.Bivariate.Bytes`'s, whatever order the build loaded the two modules in.

#guard_msgs in
example (n : Nat) : True := by
  cases n with
  | zeroB => trivial
  | succB m => trivial
