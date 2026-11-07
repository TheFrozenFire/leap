import Proof.Nbe.Phases

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe.NeedsBE

/-- Every readable universe level of the engine's term storage has its exact
interpretation in the declaration world. -/
def LevelsComplete (W : World) (en : nbe.Engine) : Prop :=
  ∀ j u, Spec.LevelReads en.env.name_keys en.t.u.levels j u →
    W.level j = some (fun φ => ConLeche.Level.eval φ u)

/-- A world retaining its terms and declarations but containing no universe levels. -/
def eraseLevels (W : World) : World := { W with level := fun _ => none }

/-- World matching permits erasing every universe level. Its level field
validates existing world entries but imposes no coverage of the term storage. -/
theorem worldMatches_eraseLevels {W names en} (h : WorldMatches W names en) :
    WorldMatches (eraseLevels W) names en := by
  refine ⟨h.nameKeys, h.terms, ?_, h.decls, h.installer, h.known, h.natOp, h.authorized⟩
  intro j u hu
  cases hu

/-- Erasing universe levels preserves the occurrence of term-level locals. -/
theorem hasFree_of_eraseLevels {W e} (h : HasFree (eraseLevels W) e) : HasFree W e := by
  induction h with
  | free hn => exact .free hn
  | sub hn hc _ ih => exact .sub hn hc ih

/-- An engine with an empty checking frame and empty caches can keep its
full invariant after all world levels are erased. -/
theorem inv_eraseLevels_of_empty {W G Δ names en} (h : Inv W G Δ names en)
    (he : CachesEmpty (Rd.ofEngine names en))
    (hsig : ∀ n, Kernel.Model.FiniteMap.lookup en.s.signatures.contents n = none)
    (hloc : Δ.locals = fun _ => none) : Inv (eraseLevels W) G Δ names en := by
  refine ⟨?_, h.current, h.scope, worldMatches_eraseLevels h.world,
    ⟨h.store.extended, h.store.classes⟩, ?_, ?_⟩
  · refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.created⟩
    intro i l hl
    rw [hloc] at hl
    cases hl
  · apply CacheOK.of_reset he
    refine ⟨h.cache.native, ?_⟩
    intro n sig i hs _
    rw [hsig] at hs
    cases hs
  · refine ⟨?_, h.handles.envs, h.handles.spines, h.handles.root, h.handles.empty⟩
    intro v slot hs
    have hv := h.handles.slots v slot hs
    cases hval : slot.val with
    | Lam d env b | Pi d env b =>
      rw [hval] at hv
      exact ⟨hv.1, hv.2.1, fun hf =>
        hv.2.2 (hf.imp hasFree_of_eraseLevels hasFree_of_eraseLevels)⟩
    | LamType d env b =>
      rw [hval] at hv
      exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun hf =>
        hv.2.2.2.2 (hasFree_of_eraseLevels hf)⟩
    | Neutral _ _ => simpa only [hval, SlotOrigins] using hv
    | _ => trivial

/-- A readable source level witnesses the coverage absent from world matching. -/
theorem erased_levels_incomplete {W en j u}
    (hl : Spec.LevelReads en.env.name_keys en.t.u.levels j u) :
    ¬ LevelsComplete (eraseLevels W) en := by
  intro hc
  have h := hc j u hl
  cases h

/-- Evaluation of a sort requires a world-level entry, so it cannot be derived
in the erased world even when its term node is present. -/
theorem erased_sort_not_evaluated {W Δ σ e j a}
    (hn : W.node e = some (.Sort j)) :
    ¬ EvalD (eraseLevels W) Δ σ e a := by
  intro h
  cases h <;> simp_all [eraseLevels]

end Kernel.Proof.Nbe.NeedsBE
