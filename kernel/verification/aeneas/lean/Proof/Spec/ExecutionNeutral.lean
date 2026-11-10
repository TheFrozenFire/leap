import Proof.Spec.ExecutionCodes
import Proof.Nbe.CoreSpec

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {R : Reading V} {allowed : Name → Prop}

/-- An actual neutral application retains its ordinary postcondition and
adds scoped replay on the same result code and output ghost. A replay frame
must support its own local annotations and stored local values. -/
theorem apply_neutral_execution_support {W names fs G Δ self function argument out head spine value}
    (semantics : Contract.apply W names fs) (matching : ReadingMatches W R)
    (invariant : Inv W G Δ names self)
    (functionRead : ReadsVal (Rd.ofEngine names self) function (.neutral head spine))
    (argumentRead : ReadsVal (Rd.ofEngine names self) argument value)
    (functionBound : (CVal.neutral head spine).Below Δ.depth) (argumentBound : value.Below Δ.depth)
    (functionUsable : G.UsableVal Δ function) (argumentUsable : G.UsableVal Δ argument)
    (functionSupport : Supported R allowed (.value (.neutral head spine)))
    (argumentSupport : Supported R allowed (.value value))
    (called : Proof.Core.apply fs self function argument = ok out) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut (fun k => (CVal.neutral head spine).Below k ∧ value.Below k)
        (G.pairOrigin function argument)
        (fun frame result => Derives W frame (.apply (.neutral head spine) value result) ∧
          (Supported R allowed (.frame frame) →
            ScopedDerives W R allowed frame (.apply (.neutral head spine) value result))) Δ' G') := by
  obtain ⟨G', Δ', ghosts, frames, valid, growth, post⟩ :=
    semantics self function argument out called G Δ (.neutral head spine) value
      invariant functionRead argumentRead functionBound argumentBound functionUsable argumentUsable
  refine ⟨G', Δ', ghosts, frames, valid, growth, fun handle success => ?_⟩
  obtain ⟨result, represented, bounded, origin, replay⟩ := post handle success
  refine ⟨result, represented, bounded, origin, ?_⟩
  intro frame current active parameters scope
  have applied := replay frame current active parameters scope
  exact ⟨applied, fun support => scoped_neutral_apply matching applied support functionSupport argumentSupport⟩

/-- An actual projection of a neutral preserves every original invariant and
records dependency-scoped replay for both constructor and stuck projections. -/
theorem project_neutral_execution_support {W names fs G Δ self value owner index out head spine}
    (semantics : Contract.project W names fs)
    (invariant : Inv W G Δ names self)
    (source : ReadsVal (Rd.ofEngine names self) value (.neutral head spine))
    (below : (CVal.neutral head spine).Below Δ.depth) (usable : G.UsableVal Δ value)
    (named : ∃ nm, Spec.CNameReads self.env owner nm)
    (sourceSupport : Supported R allowed (.value (.neutral head spine)))
    (ownerSupport : Supported R allowed (.name owner))
    (called : Proof.Core.project fs self value owner index = ok out) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut (CVal.neutral head spine).Below (G.handles.val value)
        (fun frame result => Derives W frame (.project (.neutral head spine) owner index.val result) ∧
          (Supported R allowed (.frame frame) →
            ScopedDerives W R allowed frame (.project (.neutral head spine) owner index.val result))) Δ' G') := by
  obtain ⟨G', Δ', ghosts, frames, valid, growth, post⟩ :=
    semantics self value owner index out called G Δ (.neutral head spine) invariant source below usable named
  refine ⟨G', Δ', ghosts, frames, valid, growth, fun handle success => ?_⟩
  obtain ⟨result, represented, bounded, origin, replay⟩ := post handle success
  refine ⟨result, represented, bounded, origin, ?_⟩
  intro frame current active parameters scope
  have projected := replay frame current active parameters scope
  exact ⟨projected, fun support => scoped_neutral_project projected support sourceSupport ownerSupport⟩

end Kernel.Proof.ModelConstruction
