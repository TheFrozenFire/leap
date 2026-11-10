import Proof.Terms.StoreInvariant
import Proof.Reader.NameRecords

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Terms

/-- Extending structural names preserves every occupied syntax reading and its
metadata, without changing term storage. -/
theorem TermsWF.names_mono {t before after locals}
    (wellformed : TermsWF t before locals)
    (growth : ArenaExtends before.name_keys after.name_keys) : TermsWF t after locals := by
  have readings : ReadingExtends t t before after := ⟨.refl _, .refl _, growth⟩
  refine ⟨Reader.universes_wf_names_mono wellformed.levels growth,
    wellformed.lengths, wellformed.earlier, ?_, ?_, wellformed.nodes, wellformed.metas⟩
  · intro handle node stored
    obtain ⟨expression, reading⟩ := wellformed.reads handle node stored
    exact ⟨expression, reading.mono readings⟩
  · intro handle expression metadata reading stored
    obtain ⟨node, occupied, _⟩ := exprReads_node reading
    obtain ⟨source, original⟩ := wellformed.reads handle node occupied
    rw [reading.functional (original.mono readings)]
    exact wellformed.metadata handle source metadata original stored

/-- Appending structural names preserves persistent scope and universe caches
alongside all arena metadata. Declaration and display tables are irrelevant to
term-store readings. -/
theorem StoreInvariant.names_mono {t before after locals}
    (invariant : StoreInvariant t before locals)
    (growth : ArenaExtends before.name_keys after.name_keys) : StoreInvariant t after locals := by
  have readings : ReadingExtends t t before after := ⟨.refl _, .refl _, growth⟩
  refine ⟨invariant.terms.names_mono growth, ?_, invariant.frees, ?_⟩
  · obtain ⟨arguments, argumentReadings, memo⟩ := invariant.scopes.block
    refine ⟨?_, ?_, arguments, argumentReadings.imp (fun _ _ h => h.mono readings), ?_⟩
    · exact invariant.scopes.subst.imp fun _ _ ⟨body, value, bodyRead, valueRead, resultRead⟩ =>
        ⟨body, value, bodyRead.mono readings, valueRead.mono readings, resultRead.mono readings⟩
    · exact invariant.scopes.abstract.imp fun _ _ ⟨body, localId, type, bodyRead, localRead, resultRead⟩ =>
        ⟨body, localId, type, bodyRead.mono readings, localRead.mono readings, resultRead.mono readings⟩
    · exact memo.imp fun _ _ ⟨zero, body, bodyRead, resultRead⟩ =>
        ⟨zero, body, bodyRead.mono readings, resultRead.mono readings⟩
  · obtain ⟨parameters, levels, parameterReadings, levelReadings, memo⟩ := invariant.instances
    refine ⟨parameters, levels, parameterReadings.imp (fun _ _ h => ?_),
      levelReadings.imp (fun _ _ h => h.mono growth (.refl _)), ?_⟩
    · obtain ⟨structuralName, reading, equal⟩ := h
      exact ⟨structuralName, reading.mono growth, equal⟩
    · intro handle result present
      obtain ⟨body, bodyRead, closed, resultRead⟩ := memo handle result present
      exact ⟨body, bodyRead.mono readings, closed, resultRead.mono readings⟩

end Kernel.Proof.Terms
