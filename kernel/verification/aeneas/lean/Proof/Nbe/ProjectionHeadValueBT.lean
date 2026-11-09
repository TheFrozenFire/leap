import Proof.Nbe.HeadMaterializationBT
import Proof.Nbe.Fresh

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Canonical runtime head certificates give the exact prefix used by projection traversal. -/
theorem projectionHeadValue_of_constantBT (W : World) (names : verified_arena.Arena env.NameKey)
    (constant : ProjectionConstantHeadValueBT W names) :
    ProjectionHeadValueBT W names := by
  intro self h t en G Δ v ch sp g T call hi raw head parts below usable projections typed
  cases head with
  | @rigid k ty τ read =>
    obtain ⟨G', Δ', ghost, frame, inv, grow, result⟩ := fresh_spec W names self k ty t en call G Δ τ hi read (parts.2 _ usable)
    refine ⟨G', Δ', ghost, frame, inv, grow, fun r hr => ?_⟩
    obtain ⟨reading, origin⟩ := result r hr
    refine ⟨_, reading, fun _ h => h, origin.trans parts.2, fun _ _ _ _ _ => rfl⟩
  | @loc i info τ hinfo htype =>
    unfold nbe.Engine.head_value at call
    obtain ⟨idx, cast, call⟩ := bind_eq_ok call
    simp only [lift] at cast
    cases Result.ok_injective cast
    obtain ⟨info', indexed, call⟩ := bind_eq_ok call
    have same := vec_index indexed
    rw [U32.cast_Usize_val_eq, hinfo] at same
    cases same
    cases Result.ok_injective call
    obtain ⟨info0, stored, _, _, back, origin⟩ := parts
    cases hinfo.symm.trans stored
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun r hr => by
      cases hr
      exact ⟨_, .neutral back (.loc hinfo htype) .nil, fun _ h => h, origin,
        fun _ _ _ _ _ => rfl⟩⟩
  | @const n l c us hname levels =>
    exact constant self n l c t en G Δ v us sp g T call hi raw hname levels below usable projections typed

end Kernel.Proof.Nbe
