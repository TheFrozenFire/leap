import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Issued checking scopes exclude the unchecked and scope-independent stamps. -/
def IssuedScopeBoundsBT (G : Ghost) : Prop :=
  ∀ s ps, G.scopes s = some ps → 0 < s ∧ s < anyScope

/-- Successful id allocation leaves room below both reserved upper ids. -/
theorem id_lt_stuckBT {n : Std.Usize} {i : Std.U32} (h : nbe.id n = ok i) :
    i.val < U32.max - 1 := by
  unfold nbe.id at h
  obtain ⟨r, _, h⟩ := bind_eq_ok h
  cases r with
  | Err => simp at h
  | Ok j =>
    obtain ⟨stuck, hstuck, h⟩ := bind_eq_ok h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hsub := UScalar.sub_equiv core.num.U32.MAX 1#u32
    unfold nbe.STUCK at hstuck
    rw [hstuck] at hsub
    have hst : stuck.val = U32.max - 1 := by
      simpa [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits] using hsub.2.1
    simp only [massert] at hu
    split at hu
    · rename_i hlt
      change i.val < stuck.val at hlt
      rwa [hst] at hlt
    · simp at hu

/-- The fresh scope allocated by `Engine::new` is positive and below `ANY_SCOPE`. -/
theorem fresh_scope_boundsBT {n : Std.Usize} {i scope : Std.U32}
    (hi : nbe.id n = ok i) (hs : i + 1#u32 = ok scope) :
    0 < scope.val ∧ scope.val < anyScope := by
  have hb := id_lt_stuckBT hi
  have hadd := U32.add_spec (x := i) (y := 1#u32) (by scalar_tac)
  rw [hs, WP.spec_ok] at hadd
  have hany : anyScope = U32.max := by
    simp [anyScope, nbe.ANY_SCOPE, core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  rw [hany]
  change scope.val = i.val + 1 at hadd
  omega

/-- A full check at an issued ordinary scope supplies the evidence stored with
that scope's stamp. Scope bounds are an explicit hypothesis. -/
theorem inferEvidence_checkedBT {W : World} {G : Ghost} {o : LocalOrigin} {Δ : Ctx}
    {σ : CEnv} {e : Std.U32} {τ : CVal}
    (hissued : IssuedScopeBoundsBT G) (hs : G.scopes Δ.scope = some Δ.params)
    (h : AtOrigin G o Δ fun Δ' => InferD W Δ' .full σ e τ) :
    InferEvidence W G o Δ.scope σ e τ := by
  obtain ⟨hpos, hlt⟩ := hissued _ _ hs
  refine ⟨fun hz => by omega, fun ha => by omega, fun _ _ => ?_⟩
  exact ⟨Δ.params, hs, fun Δ' hc hp hsc ho => h Δ' hc ho hp hsc⟩

/-- The unchecked cache stamp supplies exactly infer-only evidence. -/
theorem inferEvidence_zero_iffBT {W : World} {G : Ghost} {o : LocalOrigin}
    {σ : CEnv} {e : Std.U32} {τ : CVal} :
    InferEvidence W G o 0 σ e τ ↔ Evidence W G.locals o (.infer .io σ e τ) := by
  have hany : anyScope ≠ 0 := by
    simp [anyScope, nbe.ANY_SCOPE, core.num.U32.MAX, U32.rMax]
  constructor
  · exact fun h => h.1 rfl
  · intro h
    exact ⟨fun _ => h, fun hz => False.elim (hany hz.symm),
      fun hz => False.elim (hz rfl)⟩

end Kernel.Proof.Nbe
