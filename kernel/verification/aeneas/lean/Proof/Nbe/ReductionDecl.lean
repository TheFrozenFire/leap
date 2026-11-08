import Proof.Nbe.ReductionSpines

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A successful declaration reader is the declaration-map lookup. -/
theorem view_decl_lookup {view : nbe.View} {n : Std.U32} {d : env.Decl}
    (h : nbe.View.decl view n = ok (.Ok d)) : Spec.lookupDecl view.env n = ok (some d) := by
  replace h := view_decl_get h
  unfold env.Environment.get at h
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  change Spec.lookupDecl view.env n = ok o at ho
  cases o with
  | none =>
    simp only [core.option.Option.map, bind_ok, core.option.Option.ok_or_else] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some d' =>
    simp [core.option.Option.map,
      alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once,
      alloc.sync.Arc.as_ref, bind_ok, core.option.Option.ok_or_else] at h
    repeat' (first | dsimp! at h | simp only [bind_ok] at h)
    subst d'
    exact ho

/-- A successful declaration reader agrees with the world's declaration record. -/
theorem StructuralWorldMatches.declRead {W names en n d} (hm : StructuralWorldMatches W names en)
    (h : nbe.View.decl ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ n = ok (.Ok d)) :
    ∃ di, W.decl n = some di ∧ DeclInfoReads en.env d di := by
  have hl := view_decl_lookup h
  rcases hm.decls n with ⟨d', di, hd', hi, hr⟩ | ⟨hd', hi⟩
  · rw [hl] at hd'
    cases Result.ok_injective hd'
    exact ⟨di, hi, hr⟩
  · rw [hl] at hd'
    cases Result.ok_injective hd'

end Kernel.Proof.Nbe
