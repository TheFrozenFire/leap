import Proof.Inductive.CheckerPhaseBounds
import Proof.Inductive.ConstructorState

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

namespace Needs

/-- Issuance evidence for the same output ghost as an evaluator postcondition. Evaluation retains the issued scope table and catalog, and creates local declarations, dependent values and local-id keys only in its current context. -/
structure EvaluatorIssuance (source target : Ghost) (before after : nbe.Store) : Prop where
  context : after.context = before.context
  scopes : after.scopes = before.scopes
  catalog : target.scopes = source.scopes
  locals : ∀ context index declaration, target.locals context index = some declaration →
    source.locals context index = some declaration ∨ context = before.context.val
  values : ∀ (handle : nbe.V) value context,
    (after.vals.val[handle.val]?).map nbe.Slot.val = some value →
    target.handles.val handle = .dependent context →
    (∃ original, (before.vals.val[handle.val]?).map nbe.Slot.val = some original ∧
      source.handles.val handle = .dependent context) ∨ context = before.context.val
  localIds : ∀ context index ty value handle,
    Kernel.Model.FiniteMap.lookup after.local_ids.contents (context, index, ty, value) = some handle →
    Kernel.Model.FiniteMap.lookup before.local_ids.contents (context, index, ty, value) = some handle ∨
      context = before.context

/-- A phase that retains its store and ghost retains all issuance evidence. -/
theorem EvaluatorIssuance.refl (ghost : Ghost) (store : nbe.Store) :
    EvaluatorIssuance ghost ghost store store :=
  ⟨rfl, rfl, rfl, fun _ _ _ present => .inl present,
    fun _ value _ present origin => .inl ⟨value, present, origin⟩,
    fun _ _ _ _ _ present => .inl present⟩

/-- Issuance evidence composes along the actual evaluator stores and output ghosts. -/
theorem EvaluatorIssuance.trans {first middle last before current after}
    (left : EvaluatorIssuance first middle before current)
    (right : EvaluatorIssuance middle last current after) :
    EvaluatorIssuance first last before after := by
  refine ⟨right.context.trans left.context, right.scopes.trans left.scopes,
    right.catalog.trans left.catalog, ?_, ?_, ?_⟩
  · intro context index declaration present
    rcases right.locals context index declaration present with old | active
    · exact left.locals context index declaration old
    · exact .inr (by simpa only [left.context] using active)
  · intro handle value context present origin
    rcases right.values handle value context present origin with ⟨original, old, origin⟩ | active
    · exact left.values handle original context old origin
    · exact .inr (by simpa only [left.context] using active)
  · intro context index ty value handle present
    rcases right.localIds context index ty value handle present with old | active
    · exact left.localIds context index ty value handle old
    · exact .inr (active.trans left.context)

end Needs

/-- The evaluator's operational issuance evidence carries all three installer bounds through a phase, for its actual output ghost. -/
theorem CheckerPhaseBounds.evaluator {source target before after}
    (bounds : CheckerPhaseBounds source before)
    (issued : Needs.EvaluatorIssuance source target before after) : CheckerPhaseBounds target after := by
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
