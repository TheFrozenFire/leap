import Proof.Nbe.QuoteUnder
import Proof.Inductive.TermsExtension

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A read-back postcondition composes with evaluator calls in the same world. -/
theorem QuotePost.prepend {W names G Δ self en G1 Δ1 α out}
    {Q : World → Ctx → Ghost → Rd → α → Prop}
    (inv : Inv W G Δ names self) (inv1 : Inv W G1 Δ1 names en)
    (ghost : GhostExtends G G1 (Rd.ofEngine names self)) (frame : FrameGrows Δ Δ1)
    (store : EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en))
    (post : QuotePost W names G1 Δ1 en out Q) : QuotePost W names G Δ self out Q := by
  obtain ⟨terms, environment, locals⟩ := Inductive.inv_same_storage inv inv1 frame
  obtain ⟨W', growth, storage, wf, invariant, G2, Δ2, hg, hf, hi, hs, hq⟩ := post
  refine ⟨W', ?_, ?_, ?_, ?_, G2, Δ2, ghost.trans hg store, frame.trans hf, hi, store.trans hs, hq⟩
  · simpa only [terms, environment] using growth
  · exact ⟨storage.environment.trans environment, by simpa only [terms] using storage.nodes,
      by simpa only [terms] using storage.levels, storage.locals.trans locals⟩
  · intro assignment covers hw
    exact wf assignment (by simpa only [CoversLocals, locals] using covers)
      (by simpa only [terms, environment] using hw)
  · intro assignment covers hw
    exact invariant assignment (by simpa only [CoversLocals, locals] using covers)
      (by simpa only [terms, environment] using hw)

/-- A world-preserving evaluator postcondition is a read-back postcondition with no appended syntax. -/
theorem EnginePost.toQuote {W names G Δ self α out}
    {Q : Ctx → Ghost → Rd → α → Prop}
    (inv : Inv W G Δ names self) (post : EnginePost W names G Δ self out Q) :
    QuotePost W names G Δ self out (fun _ => Q) := by
  obtain ⟨G', Δ', hg, hf, hi, hs, hq⟩ := post
  obtain ⟨terms, environment, locals⟩ := Inductive.inv_same_storage inv hi hf
  exact ⟨W, by rw [terms]; exact .refl W self.t self.env,
    ⟨environment, by rw [terms], by rw [terms], locals⟩,
    fun _ _ hw => by simpa only [terms, environment] using hw,
    fun _ _ hw => by simpa only [terms, environment] using hw,
    G', Δ', hg, hf, hi, hs, hq⟩

/-- Read-back postconditions support implication on successful returned terms. -/
theorem QuotePost.mono {W names G Δ self α out}
    {Q Q' : World → Ctx → Ghost → Rd → α → Prop}
    (post : QuotePost W names G Δ self out Q)
    (imp : ∀ W' Δ' G' R value, Q W' Δ' G' R value → Q' W' Δ' G' R value) :
    QuotePost W names G Δ self out Q' := by
  obtain ⟨W', hx, storage, wf, invariant, G', Δ', hg, hf, hi, hs, hq⟩ := post
  exact ⟨W', hx, storage, wf, invariant, G', Δ', hg, hf, hi, hs,
    fun value returned => imp W' Δ' G' _ value (hq value returned)⟩

/-- Consecutive read-back phases compose their syntax growth, invariants and store evidence. -/
theorem QuotePost.trans {W W1 names G G1 Δ Δ1 self en α out}
    {Q : World → Ctx → Ghost → Rd → α → Prop}
    (world : TermsWorldExtends W W1 self.t en.t self.env)
    (storage : ReadbackStorage self en)
    (wf : ∀ locals, CoversLocals self locals → Terms.TermsWF self.t self.env locals →
      Terms.TermsWF en.t en.env locals)
    (invariant : ∀ locals, CoversLocals self locals → Terms.StoreInvariant self.t self.env locals →
      Terms.StoreInvariant en.t en.env locals)
    (ghost : GhostExtends G G1 (Rd.ofEngine names self)) (frame : FrameGrows Δ Δ1)
    (store : EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en))
    (post : QuotePost W1 names G1 Δ1 en out Q) : QuotePost W names G Δ self out Q := by
  obtain ⟨W2, world2, storage2, wf2, invariant2, G2, Δ2, hg2, hf2, hi2, hs2, result⟩ := post
  have reading : Spec.ReadingExtends en.t out.2.t self.env self.env :=
    ⟨Spec.arenaExtends_of_prefix storage2.nodes, Spec.arenaExtends_of_prefix storage2.levels, .refl _⟩
  have total : TermsWorldExtends W W2 self.t out.2.t self.env :=
    world.trans (by simpa only [storage.environment] using world2) storage.nodes storage.levels reading
  refine ⟨W2, total,
    ⟨storage2.environment.trans storage.environment, storage.nodes.trans storage2.nodes,
      storage.levels.trans storage2.levels, storage2.locals.trans storage.locals⟩,
    ?_, ?_, G2, Δ2, ghost.trans hg2 store, frame.trans hf2, hi2, store.trans hs2, result⟩
  · intro locals covers valid
    exact wf2 locals (by simpa only [CoversLocals, storage.locals] using covers) (wf locals covers valid)
  · intro locals covers valid
    exact invariant2 locals (by simpa only [CoversLocals, storage.locals] using covers)
      (invariant locals covers valid)

end Kernel.Proof.Nbe
