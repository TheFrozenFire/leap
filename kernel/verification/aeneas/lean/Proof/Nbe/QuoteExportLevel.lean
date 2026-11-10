import Proof.Nbe.QuoteNode

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Exporting an evaluator universe preserves the read-back invariant and returns its value at every valuation. -/
theorem export_level_quote {W names G Δ self l j after u}
    (gate : Inductive.Needs.NativeTermsFrame) (inv : Inv W G Δ names self)
    (reading : (Rd.ofEngine names self).LvlReads l u)
    (call : nbe.Engine.export_level self l = ok (j, after)) :
    QuotePost W names G Δ self (.Ok j, after) (fun _ _ _ _ result => ∃ level,
      LevelReads after.env.name_keys after.t.u.levels result level ∧
        ∀ φ, ConLeche.Level.eval φ level = u φ) := by
  obtain ⟨level, read, rfl⟩ := reading
  rw [inv.world.nameKeys] at read
  obtain ⟨assignment, valid, _⟩ := inv.termStore
  obtain ⟨frame, wf, growth, exported⟩ :=
    Inductive.export_level_terms_spec assignment _ _ _ _ _ valid inv.store.universes.storage read call
  have scope := Inductive.export_level_scope assignment _ _ _ _ _ valid inv.store.universes.storage read call
  have levels := Inductive.prefix_of_arenaExtends growth.levels
  obtain ⟨extension, invariant⟩ := Inductive.inv_withLevels gate inv scope levels wf
  have environment : after.env = self.env := by rw [frame]
  refine ⟨Inductive.worldWithLevels W self after.t, extension,
    ⟨by rw [frame], by rw [scope], levels, by rw [frame]⟩, ?_, ?_,
    G, Δ, .refl _ _, .refl _, ?_, ?_, ?_⟩
  · intro locals _ hw
    have result := (Inductive.export_level_terms_spec locals _ _ _ _ _ hw inv.store.universes.storage read call).2.1
    simpa only [environment] using result
  · intro locals _ hw
    have result := (Inductive.export_level_spec locals _ _ _ _ _ hw inv.store.universes.storage read call).2.1
    simpa only [environment] using result
  · rw [frame]
    exact invariant
  · rw [frame]
    exact .refl _
  · intro result returned
    cases returned
    exact ⟨level, by simpa only [environment] using exported, fun _ => rfl⟩

end Kernel.Proof.Nbe
