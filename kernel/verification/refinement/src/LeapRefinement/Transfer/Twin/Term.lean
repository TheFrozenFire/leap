module

public import LeapRefinement.Transfer.Twin.VerifiedUniverse

/-! Transfer lemmas for the `term` sources: a twin run on a cursor of legal replies is the source equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `term.Universes.positive` is the arena normalizer's positivity test; the twin is that test's twin. -/
theorem term.Universes.positive_src {self : term.Universes} {a : U32} (hw : ArenaWF self.levels)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.term.Universes.positive self a).eval
      (Leap.Host.Twin.Body.Kernel.term.Universes.positive self a).entry q = ok (r, rest)) :
    term.Universes.positive self a = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.term.Universes.positive.eq_body] at h
  exact verified_universe.definitely_positive_src hw hq h

end Leap.Host.Transfer
