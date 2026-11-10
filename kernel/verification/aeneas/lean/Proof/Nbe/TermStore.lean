import Proof.Nbe.Judgments
import Proof.Terms.Invariant

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- The engine reads prefixes of its term store's nodes and metadata; its
 store satisfies `TermsWF`, including the metadata clause, and contains every
 term of the frozen world, with at most `U32.max` occupied nodes. Term-store operations preserve `TermsWF` through
 `TermsWF.transport`, `TermsWF.append`, `TermsWF.fork`, `TermsWF.freeze`, and
 the construction and traversal specifications in `Proof/Terms`. -/
def TermViewWF (W : World) (en : nbe.Engine) : Prop :=
  ∃ locals, Terms.TermsWF en.t en.env locals ∧
    en.nodes.val <+: Spec.arenaData en.t.scope.nodes ∧
    en.meta.val <+: Spec.arenaData en.t.scope.meta ∧
    (∀ e n, W.node e = some n → (Spec.arenaData en.t.scope.nodes)[e.val]? = some n) ∧
    (Spec.arenaData en.t.scope.nodes).length ≤ U32.max

end Kernel.Proof.Nbe
