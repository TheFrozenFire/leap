import Proof.Nbe.ElimsBE
import Proof.Nbe.NeedsBR
import Proof.Nbe.Under

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- The block's elimination contract supplies the reduction callers' common-key contract. -/
theorem applyElims_of_core {W names fs} (ih : CoreSpec W names fs) :
    NeedsBR.ApplyElimsSpec W names fs := by
  intro self v els out call G Δ a es key o inv read reads hscoped bounds usable origins depth allowed
  apply (ih.apply_elims self v els out call G Δ a es o inv read reads
    (hscoped _ depth) (bounds _ depth) allowed usable origins).map
  intro d g R result evidence
  obtain ⟨b, readb, boundb, useb, related⟩ := evidence
  exact ⟨b, readb, fun k hk => boundb k ⟨hscoped k hk, bounds k hk⟩, useb, related⟩

/-- The block's batched-application contract supplies the reduction callers' common-key contract. -/
theorem applyMany_of_core {W names fs} (ih : CoreSpec W names fs) :
    NeedsBR.ApplyManySpec W names fs := by
  intro self v args out call G Δ a codes key o inv read hscoped usable inputs depth allowed
  have readings : List.Forall₂ (ReadsVal (Rd.ofEngine names self)) args.val codes :=
    inputs.imp (fun _ _ h => h.1)
  have scopes : ∀ b ∈ codes, ScopedBy key b := by
    intro b hb
    obtain ⟨v, _, h⟩ := Spec.forall₂_mem_left inputs.flip hb
    exact h.2.1
  have origins : ∀ v ∈ args.val, (G.handles.val v).Refines o := by
    intro v hv
    obtain ⟨b, _, h⟩ := Spec.forall₂_mem_left inputs hv
    exact h.2.2
  apply (ih.apply_many self v args out call G Δ a codes o inv read readings
    (hscoped _ depth) (fun b hb => scopes b hb _ depth) allowed usable origins).map
  intro d g R result evidence
  obtain ⟨b, readb, boundb, useb, related⟩ := evidence
  exact ⟨b, readb, fun k hk => boundb k ⟨hscoped k hk, fun b hb => scopes b hb k hk⟩,
    useb, related⟩

end Kernel.Proof.Nbe
