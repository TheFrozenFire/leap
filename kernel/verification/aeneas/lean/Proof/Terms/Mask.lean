import Proof.Spec.Read

open Aeneas Aeneas.Std

namespace Kernel.Proof.Terms

/-- The saturated union used for loose-variable masks. -/
def joinMask (a b : BitVec 64) : BitVec 64 :=
  if a = -1 ∨ b = -1 then -1 else a ||| b

/-- Moving a mask out of one binder retains the saturated sentinel. -/
def underMask (a : BitVec 64) : BitVec 64 := if a = -1 then a else a >>> 1

/-- The exact conservative mask of the stored syntax; free-local annotations are opaque. -/
def storedMask : ConLeche.Expr → BitVec 64
  | .bvar i => if i < 64 then 1#64 <<< i else -1
  | .app a b => joinMask (storedMask a) (storedMask b)
  | .lam a b | .forallE a b => joinMask (storedMask a) (underMask (storedMask b))
  | .letE a v b => joinMask (joinMask (storedMask a) (storedMask v)) (underMask (storedMask b))
  | .proj _ _ a => storedMask a
  | _ => 0

end Kernel.Proof.Terms
