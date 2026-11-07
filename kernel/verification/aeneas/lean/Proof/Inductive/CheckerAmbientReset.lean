import Proof.Inductive.AmbientLocals
import Proof.Inductive.Needs
import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive

/-- Total arena assignments may be rebound between checking phases while active-input readings remain separate. Forgetting either phase's telescope reduces the change to rebinding outside the empty telescope. -/
theorem ambient_store_rebind (rebind : Needs.StoreInvariantRebind)
    {source target terms environment}
    (before : AmbientLocals source) (after : AmbientLocals target)
    (invariant : Terms.StoreInvariant terms environment before.assignment) :
    Terms.StoreInvariant terms environment after.assignment :=
  rebind [] terms environment before.empty after.empty invariant

/-- Fresh checker creation preserves the full term-store invariant under a total ambient assignment. Its empty active telescope reads independently of all retained stale free nodes. -/
theorem checker_new_ambient {terms environment store params checker context}
    (ambient : AmbientLocals context)
    (invariant : Terms.StoreInvariant terms environment ambient.assignment)
    (created : check.Checker.new terms environment store params = ok checker) :
    Terms.StoreInvariant checker.en.t checker.en.env ambient.empty.assignment ∧
    LocalContextReads checker.en.t checker.en.env checker.en.locals.val [] := by
  obtain ⟨termFrame, envFrame, _, empty, _, _⟩ := checker_new_shape created
  constructor
  · have assignment : ambient.empty.assignment = ambient.assignment := rfl
    rw [assignment, termFrame, envFrame]
    exact invariant
  · simp [LocalContextReads, empty]

/-- A fresh phase can choose the active local types needed by its telescope while retaining every arena invariant. -/
theorem checker_new_ambient_rebind (rebind : Needs.StoreInvariantRebind)
    {terms environment store params checker source}
    (before : AmbientLocals source) (after : AmbientLocals [])
    (invariant : Terms.StoreInvariant terms environment before.assignment)
    (created : check.Checker.new terms environment store params = ok checker) :
    Terms.StoreInvariant checker.en.t checker.en.env after.assignment ∧
    LocalContextReads checker.en.t checker.en.env checker.en.locals.val [] :=
  checker_new_ambient after (ambient_store_rebind rebind before after invariant) created

end Kernel.Proof.Inductive
