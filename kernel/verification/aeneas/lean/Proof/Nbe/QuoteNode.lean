import Proof.Inductive.AppendTermInvariant
import Proof.Nbe.QuoteComposition
import Proof.Terms.NodePrefix
import Proof.Terms.LocalAssignment

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- The installer's canonical structural names supply the constructor's name-arena invariant. -/
theorem StructuralWorldMatches.namesInjective {W names self} (world : StructuralWorldMatches W names self) :
    Levels.NamesInjective self.env.name_keys := by
  intro p q n m hp hq eq
  exact world.installer.choose_spec.lookup.names p q _ ⟨n, hp, rfl⟩ ⟨m, hq, eq⟩

/-- Retained environment and appended arenas preserve every existing syntax reading. -/
theorem ReadbackStorage.reading {before after : nbe.Engine} (storage : ReadbackStorage before after) :
    ReadingExtends before.t after.t before.env after.env :=
  ⟨arenaExtends_of_prefix storage.nodes, arenaExtends_of_prefix storage.levels,
    by rw [storage.environment]; exact .refl _⟩

/-- A returned failure has no successful-result obligation. -/
theorem QuotePost.failure {W names G Δ self after α β failure}
    {Q : World → Ctx → Ghost → Rd → α → Prop}
    (post : QuotePost W names G Δ self (.Err failure, after) Q)
    (Q' : World → Ctx → Ghost → Rd → β → Prop) :
    QuotePost W names G Δ self (.Err failure, after) Q' := by
  obtain ⟨W', wx, storage, wf, si, G', Δ', hg, hf, inv, hs, _⟩ := post
  exact ⟨W', wx, storage, wf, si, G', Δ', hg, hf, inv, hs, fun _ returned => by cases returned⟩

/-- A node with readable immediate references preserves read-back storage and every term-store assignment. -/
theorem quote_node {W G Δ names self node e t'}
    (gate : Inductive.Needs.NativeTermsFrame) (inv : Inv W G Δ names self)
    (ready : ∀ locals, CoversLocals self locals → Terms.TermsWF self.t self.env locals →
      ∃ expr, Terms.NodeReads self.t self.env locals node expr)
    (call : term.Terms.node self.t node = ok (e, t')) :
    QuotePost W names G Δ self (.Ok e, {self with t := t'})
      (fun _ _ _ _ result => ∀ locals expr, Terms.NodeReads self.t self.env locals node expr →
        Spec.ExprReads t' self.env locals result expr) := by
  have namesValid := inv.world.namesInjective
  obtain ⟨locals, wf, _⟩ := inv.termStore
  obtain ⟨assignment, total, valid⟩ := wf.total_locals
  obtain ⟨expr, read⟩ := ready assignment (fun i _ => total i) valid
  have wellFormed := Terms.node_wf namesValid valid read call
  obtain ⟨nodes, metas, universes⟩ := Terms.node_prefix call
  have levels : arenaData self.t.u.levels <+: arenaData t'.u.levels := by rw [universes]
  obtain ⟨growth, invariant⟩ := Inductive.inv_withTerms gate inv nodes metas levels wellFormed
    (Terms.node_count_bound (inv.termStore.choose_spec.1.nodes) inv.termStore.choose_spec.2.2.2.2 call)
  refine ⟨Inductive.worldWithTerms W self t', growth, ⟨rfl, nodes, levels, rfl⟩,
    ?_, ?_, G, Δ, .refl _ _, .refl _, invariant, .refl _, ?_⟩
  · intro assignment covers valid
    obtain ⟨expr, read⟩ := ready assignment covers valid
    exact Terms.node_wf namesValid valid read call
  · intro assignment covers valid
    obtain ⟨expr, read⟩ := ready assignment covers valid.terms
    exact valid.node namesValid read call
  · intro result returned
    cases returned
    intro assignment expr read
    exact (Terms.node_spec wf.nodes read call).2

end Kernel.Proof.Nbe
