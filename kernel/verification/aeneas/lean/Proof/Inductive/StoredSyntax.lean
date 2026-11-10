import Proof.Nbe.TermMetadataBE
import Proof.Nbe.CheckedDeclarations
import Proof.Inductive.WorldClosure

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- The evaluator invariant identifies the world's syntax with every occupied arena node and excludes world nodes outside that arena. -/
theorem Inv.syntaxStored {W G Δ names engine} (invariant : Inv W G Δ names engine) : W.SyntaxStored := by
  intro handle
  rw [← invariant.world.storage]
  cases present : W.node handle with
  | some node => exact (invariant.termStore.choose_spec.2.2.2.1 handle node present).symm
  | none =>
    cases stored : (arenaData engine.t.scope.nodes)[handle.val]? with
    | none => rfl
    | some node =>
      have worldNode := invariant.worldNode stored
      rw [present] at worldNode
      cases worldNode

/-- An actual invariant, installed syntax reading and full root check establish a body certificate in that checking world. -/
def checkedBody_of_inv {W G Δ names engine parameters handle expression}
    (invariant : Inv W G Δ names engine)
    (reading : ExprReads engine.t engine.env noLocals handle expression)
    (checked : FullCheckTemplate W parameters handle) : CheckedBody W parameters handle := by
  have stored : ExprReads W.terms W.environment noLocals handle expression := by
    simpa only [invariant.world.storage, invariant.world.environment] using reading
  exact ⟨W, ⟨names, engine, invariant.world⟩, invariant.syntaxStored, parameters, handle,
    SourceBody.refl stored, checked⟩

/-- An exact constructor-signature check starts its source-extension certificate in its actual checking world. -/
def checkedConstructorType_of_inv {W G Δ names engine parameters handle expression}
    (invariant : Inv W G Δ names engine)
    (reading : ExprReads engine.t engine.env noLocals handle expression)
    (checked : FullCheckTemplate W parameters handle) : CheckedConstructorType W parameters handle :=
  { checkedBody_of_inv invariant reading checked with
    sourceClosed := Inductive.inv_closed invariant
    sourceExtends := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, fun _ _ => rfl, fun _ h => h⟩
    parametersEq := rfl
    representativeEq := rfl }

/-- An actual definition inference and accepted declared-type comparison start a persistent certificate in their checking world. -/
def checkedDefinitionValue_of_inv {W G Δ names engine parameters handle declaredType expression}
    (invariant : Inv W G Δ names engine)
    (reading : ExprReads engine.t engine.env noLocals handle expression)
    (checked : DefinitionValueCheck W parameters handle declaredType) : CheckedDefinitionValue W parameters handle declaredType :=
  { checkedBody_of_inv invariant reading checked.template with
    sourceClosed := Inductive.inv_closed invariant
    sourceExtends := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, fun _ _ => rfl, fun _ h => h⟩
    parametersEq := rfl
    representativeEq := rfl
    typing := checked }

/-- Final source certificates and the actual evaluator invariant establish a fully matching declaration world. -/
theorem WorldMatches.of_inv {W G Δ names engine} (invariant : Inv W G Δ names engine)
    (checked : CheckedDeclarations W) (levels : ConstructorFieldLevels W) : WorldMatches W names engine :=
  ⟨invariant.world, checked, invariant.syntaxStored, levels⟩

end Kernel.Proof.Nbe
