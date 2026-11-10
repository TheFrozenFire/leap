import Proof.Nbe.Issuance
import Proof.Inductive.CheckerPhaseBounds
import Proof.Inductive.ConstructorState

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe


/-- The evaluator's operational issuance evidence carries all three installer bounds through a phase, for its actual output ghost. -/
theorem CheckerPhaseBounds.evaluator {source target before after}
    (bounds : CheckerPhaseBounds source before)
    (issued : Nbe.EvaluatorIssuance source target before after) : CheckerPhaseBounds target after := by
  have contexts : StoreContextBounds target after := by
    constructor
    · intro context index declaration present
      rw [issued.context]
      rcases issued.locals context index declaration present with old | active
      · exact bounds.contexts.locals context index declaration old
      · exact Nat.le_of_eq active
    · intro handle value context present origin
      rw [issued.context]
      rcases issued.values handle value context present origin with ⟨original, old, origin⟩ | active
      · exact bounds.contexts.values handle original context old origin
      · exact Nat.le_of_eq active
    · intro context index ty value handle present
      rw [issued.context]
      rcases issued.localIds context index ty value handle present with old | active
      · exact bounds.contexts.localIds context index ty value handle old
      · exact Nat.le_of_eq (congrArg UScalar.val active)
  refine ⟨contexts, ?_, ?_⟩
  · intro stamp parameters present
    rw [issued.scopes]
    exact bounds.catalog stamp parameters (by simpa only [issued.catalog] using present)
  · simpa only [StoreScopeBoundsBT, issued.scopes] using bounds.scopes

/-- Every constructor-state extension retains issuance bounds for its exact
output ghost and store, including telescope callbacks and pure syntax steps. -/
theorem ConstructorStateExtension.bounds {names before after source target}
    (extension : @ConstructorStateExtension names before after source target)
    (bounds : CheckerPhaseBounds source.ghost before.en.s) :
    CheckerPhaseBounds target.ghost after.en.s :=
  bounds.evaluator extension.issuance

namespace Needs

/-- The checker postcondition retains operational issuance for its actual output ghost together with its semantic result. -/
def IssuedCheckerPost {α : Type} (W : World) (names : verified_arena.Arena env.NameKey)
    (ghost : Ghost) (frame : Ctx) (before : nbe.Engine)
    (out : core.result.Result α error_ast.Error × nbe.Engine)
    (assignment : U32 → Option ConLeche.Expr)
    (Q : World → Ctx → Ghost → Rd → α → Prop) : Prop :=
  CheckerPost W names ghost frame before out assignment
    (fun world frame target reader result =>
      EvaluatorIssuance ghost target before.s reader.s ∧ Q world frame target reader result)

end Needs

/-- A checker phase carrying output-ghost issuance re-establishes the readable telescope and every bound needed for the next reused-store initialization. -/
theorem constructorState_post_issued {α names before after result Q}
    (state : ConstructorState names before)
    (bounds : CheckerPhaseBounds state.ghost before.en.s)
    (post : @Needs.IssuedCheckerPost α state.world names state.ghost state.frame before.en
      (.Ok result, after.en) state.ambient.assignment Q) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      target.context = state.context ∧ CheckerPhaseBounds target.ghost after.en.s ∧
      Q target.world target.frame target.ghost (Rd.ofEngine names after.en) result := by
  obtain ⟨target, extension, context, issued, checked⟩ := constructorState_post state post
  exact ⟨target, extension, context, bounds.evaluator issued, checked⟩

end Kernel.Proof.Inductive
