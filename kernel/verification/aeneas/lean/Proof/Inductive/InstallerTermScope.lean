import Proof.Inductive.InputScoping
import Proof.Nbe.TermMetadataBE

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Active telescope readings establish the evaluator input's presence and scope directly from the checker invariant. -/
theorem checker_input_scoping_of_inv {W G Δ names engine context handle expr}
    (invariant : Inv W G Δ names engine)
    (telescope : LocalContextReads engine.t engine.env engine.locals.val context)
    (reading : ExprReads engine.t engine.env (localTypes context) handle expr) :
    Needs.TermScoping W Δ handle :=
  checker_input_scoping invariant.frame (fun _ _ stored => invariant.worldNode stored)
    telescope reading

/-- Every input read in the checker's active telescope satisfies the installer term-scoping contract; total ambient assignments for stale arena locals do not enter this claim. -/
theorem installer_terms_scoped {W G Δ names engine context built}
    (invariant : Inv W G Δ names engine)
    (telescope : LocalContextReads engine.t engine.env engine.locals.val context)
    (readings : ∀ handle ∈ built,
      ∃ expr, ExprReads engine.t engine.env (localTypes context) handle expr) :
    NeedsBE.InstallerTermsScoped W engine.locals.val built := by
  intro handle member
  obtain ⟨expr, reading⟩ := readings handle member
  have inputScope := checker_input_scoping_of_inv invariant telescope reading
  simpa only [invariant.frame.termLocals] using inputScope.bound

/-- Closed installed syntax satisfies the checker input bound for every active telescope. -/
theorem installer_closed_terms_scoped {W G Δ names engine built}
    (invariant : Inv W G Δ names engine)
    (readings : ∀ handle ∈ built, ∃ expr, ExprReads engine.t engine.env noLocals handle expr) :
    NeedsBE.InstallerTermsScoped W engine.locals.val built := by
  intro handle member
  obtain ⟨expr, reading⟩ := readings handle member
  exact TermScoped.of_no_free (invariant.noFree_of_noLocals reading)

end Kernel.Proof.Inductive
