module

public import ImageTheory.ImageBase

/-!
# The ledger of a file placement (B1, B2)

The ledger correspondence of a file placement has two parts. The read pairing of the source cut's
safe axioms with the file base's, each pair read at its own introducing capture as placed, is an
input (`LedgerReads`), together with each source axiom's entry in the presentation. The axiom
images, the heads and types, follow at every morphism from the presentation's world: the
presentation's ledger binds each axiom occurrence to an axiom head, the morphism carries the binding
to the placed occurrence, and its entry map carries the type (`ledgerImageEq_of_reads`).
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- The read pairing of the safe axioms of a source cut `hS` and a file base `h` under a placement and
relocation, both ways, each pair's type read at its two introducing captures as placed; and every
safe axiom of the source cut has an entry of the presentation `σ` at its occurrence. -/
structure LedgerReads (C : CaptureData Nat) (place : Placement → Placement) (reloc : Reloc)
    (hS σ h : ModuleCut Nat) : Prop where
  fwd : ∀ a ∈ hS.safeAxioms C, ∃ a' ∈ h.safeAxioms C, a'.occ = place a.occ ∧
    AxiomReadsPlaced C place reloc a a'
  bwd : ∀ a' ∈ h.safeAxioms C, ∃ a ∈ hS.safeAxioms C, a'.occ = place a.occ ∧
    AxiomReadsPlaced C place reloc a a'
  presented : ∀ a ∈ hS.safeAxioms C, ∃ ap ∈ σ.safeAxioms C, ap.occ = a.occ

/-- An axiom of a cut's ledger, carried by a morphism out of the cut's world: the image occurrence
holds the mapped head, with the mapped type. -/
theorem axiomImage_of_ledger {C : CaptureData Nat} {D : TDiagramM} {σ : ModuleCut Nat}
    {hσ : D.inDom σ} (led : LedgerM C D σ hσ) {W : TWorld} {φ : Placement → Placement}
    (m : WMor (D.world σ hσ) W φ) {ap : ModuleAxiom} (hap : ap ∈ σ.safeAxioms C) :
    AxiomImage m.ρ ap.occ (φ ap.occ) := by
  obtain ⟨-, -, η, -, -, hco, -, -⟩ := led.1 ap hap
  exact ⟨_, η, hco, m.coord _ _ hco, EnvMap.get_constType m.env η⟩

/-- The ledger correspondence of a file placement at any morphism from the presentation's world,
from the read pairing and the presentation's ledger. -/
theorem ledgerImageEq_of_reads {C : CaptureData Nat} {D : TDiagramM} {σ : ModuleCut Nat}
    {hσ : D.inDom σ} (led : LedgerM C D σ hσ) {W : TWorld} {place : Placement → Placement}
    (m : WMor (D.world σ hσ) W place) {reloc : Reloc} {hS h : ModuleCut Nat}
    (reads : LedgerReads C place reloc hS σ h) : LedgerImageEq C place reloc m.ρ hS h := by
  have image : ∀ a ∈ hS.safeAxioms C, AxiomImage m.ρ a.occ (place a.occ) := by
    intro a ha
    obtain ⟨ap, hap, hocc⟩ := reads.presented a ha
    have := axiomImage_of_ledger led m hap
    rw [hocc] at this
    exact this
  refine ⟨fun a ha => ?_, fun a' ha' => ?_⟩
  · obtain ⟨a', ha', hocc, rd⟩ := reads.fwd a ha
    exact ⟨a', ha', hocc, by rw [hocc]; exact image a ha, rd⟩
  · obtain ⟨a, ha, hocc, rd⟩ := reads.bwd a' ha'
    exact ⟨a, ha, hocc, by rw [hocc]; exact image a ha, rd⟩

end Leap.ImageTheory
