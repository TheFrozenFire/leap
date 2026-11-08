import Proof.Inductive.InputScoping
import Proof.Nbe.Reduction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- The origin of a term-level evaluation is usable in its current frame. -/
theorem checker_term_origin {W names G Δ} {before : nbe.Engine}
    (inv : Inv W G Δ names before) (e : U32) :
    (G.termOrigin W Δ nbe.ROOT e).Allows Δ := by
  exact LocalOrigin.join_allows (inv.handles.root_usable G rfl Δ) (termOrigin_allows W Δ e)

end Kernel.Proof.Inductive
