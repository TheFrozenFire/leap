import LeapRefinement.Host.Twin.Bodies.L022_0
import LeapRefinement.Host.DeriveBodies

/-! # Quotient expected-type branches

The reader checks the lift and induction branches on their own subruns.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Host

namespace Layered.Stateful

noncomputable def quotientLiftExpected (ck : check.Checker) (alpha rel a b q v eq : U32) : Result (check.Checker × U32) := do
  let (sv, terms) ← ck.en.t.node (.Sort v)
  let (beta, ck) ← check.Checker.local { ck with en := { ck.en with t := terms } } sv none none
  let args ← lift (Array.to_slice (Array.make 1#usize [a]))
  let (ft, ck) ← ck.bind args beta false
  let (f, ck) ← ck.local ft none none
  let args ← lift (Array.to_slice (Array.make 2#usize [a, b]))
  let (rab, terms) ← ck.en.t.apps rel args
  let (h, ck) ← check.Checker.local { ck with en := { ck.en with t := terms } } rab none none
  let (fa, terms) ← ck.en.t.app f a
  let (fb, terms) ← terms.app f b
  let levels ← lift (Array.to_slice (Array.make 1#usize [v]))
  let (eqHead, terms) ← terms.constant eq levels
  let args ← lift (Array.to_slice (Array.make 3#usize [beta, fa, fb]))
  let (eqType, terms) ← terms.apps eqHead args
  let args ← lift (Array.to_slice (Array.make 3#usize [a, b, h]))
  let (ht, ck) ← check.Checker.bind { ck with en := { ck.en with t := terms } } args eqType false
  let (h1, ck) ← ck.local ht none none
  let (x, ck) ← ck.local q none none
  let args ← lift (Array.to_slice (Array.make 6#usize [alpha, rel, beta, f, h1, x]))
  let (expected, ck) ← ck.bind args beta false
  .ok (ck, expected)

noncomputable def quotientIndExpected (ck : check.Checker) (kind : Str) (alpha rel a q prop u mk : U32) :
    Result (check.Checker × U32) := do
  let ind ← Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "ind")
  massert ind
  let (x, ck) ← ck.local q none none
  let args ← lift (Array.to_slice (Array.make 1#usize [x]))
  let (bt, ck) ← ck.bind args prop false
  let (beta, ck) ← ck.local bt none none
  let levels ← lift (Array.to_slice (Array.make 1#usize [u]))
  let (ctor, terms) ← ck.en.t.constant mk levels
  let args ← lift (Array.to_slice (Array.make 3#usize [alpha, rel, a]))
  let (ctorApplied, terms) ← terms.apps ctor args
  let (ba, terms) ← terms.app beta ctorApplied
  let args ← lift (Array.to_slice (Array.make 1#usize [a]))
  let (ht, ck) ← check.Checker.bind { ck with en := { ck.en with t := terms } } args ba false
  let (h, ck) ← ck.local ht none none
  let (x1, ck) ← ck.local q none none
  let (bx, terms) ← ck.en.t.app beta x1
  let args ← lift (Array.to_slice (Array.make 5#usize [alpha, rel, beta, h, x1]))
  let (expected, ck) ← check.Checker.bind { ck with en := { ck.en with t := terms } } args bx false
  .ok (ck, expected)

derive_host_bodies Twin [] Layered.Stateful.quotientLiftExpected Layered.Stateful.quotientIndExpected

end Layered.Stateful

