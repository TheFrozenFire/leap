import Proof.Nbe.ReductionFields
import Proof.Nbe.ReductionDecl

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A successful prefix slice contains exactly the requested number of initial arguments. -/
theorem smallvec_prefix {args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V}
    {n : Std.Usize} {pre : Slice nbe.V}
    (h : smallvec.SmallVec.Insts.CoreOpsIndexIndex.index
      (ArrayT8.Insts.SmallvecArray nbe.V) (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V)
      args ⟨n⟩ = ok pre) : n.val ≤ args.data.val.length ∧ pre.val = args.data.val.take n.val := by
  simp only [smallvec.SmallVec.Insts.CoreOpsIndexIndex.index,
    smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref, core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · rename_i hb
    cases Result.ok_injective h
    exact ⟨by simpa [alloc.vec.Vec.val] using hb, by simp [List.slice, alloc.vec.Vec.val]⟩
  · simp at h

/-- The proof-only structure test instantiates the constructor's parameters and checks all fields. -/
theorem proof_only_structure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.proof_only_structure W names (Proof.Core.body fs) := by
  intro self induct ls sp out h G Δ us es key o hinv hus hsp hb ho hk hu
  dsimp only [Proof.Core.proof_only_structure, Proof.Core.body] at h
  obtain ⟨view, hview, h⟩ := bind_eq_ok h
  cases Result.ok_injective hview
  obtain ⟨decl, hdecl, h⟩ := bind_eq_ok h
  cases decl with
  | Err err =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun _ hv => by cases hv⟩
  | Ok decl =>
    obtain ⟨di, hdi, hread⟩ := hinv.world.declRead hdecl
    cases hkind : decl.kind <;> simp only [hkind] at h
    all_goals try
      cases Result.ok_injective h
      exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
        fun v hv ht => by cases hv; cases ht⟩
    rename_i params indices ctors recursive reflexive nested all
    obtain ⟨ctor, hctor, h⟩ := bind_eq_ok h
    have hctor' := vec_index hctor
    have hctor0 : ctors.val[0]? = some ctor := by simpa using hctor'
    obtain ⟨⟨r, en1⟩, ht, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
      ih.const_type self ctor ls _ ht G Δ us hinv hus
    cases r with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
    | Ok ty =>
      obtain ⟨T, hT, hscT, huT, hatT⟩ := hq1 ty rfl
      dsimp! at h
      obtain ⟨view1, hv1, h⟩ := bind_eq_ok h
      cases Result.ok_injective hv1
      obtain ⟨args, hargs, h⟩ := bind_eq_ok h
      have ho1 : (G1.handles.spine sp).Refines o := by
        cases hsp with
        | nil => rw [hinv1.handles.empty]; exact LocalOrigin.Refines.independent o
        | snoc hne hn hp he => rw [hg1.spines _ _ hn]; exact ho
      obtain ⟨codes, hes, hai⟩ := args_in_spec hinv1.handles (hsp.mono hx1) ho1 hb hargs
      obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
      obtain ⟨hbound, hpreeq⟩ := smallvec_prefix hpre
      have hlen := hai.length_eq
      have hpref : ArgsIn (Rd.ofEngine names en1) G1 key o pre.val (codes.take params.val) := by
        rw [hpreeq]
        exact List.forall₂_take _ hai
      simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
        core.slice.Slice.iter, bind_ok] at h
      obtain ⟨tail, htail, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
        ih.proof_only_structure_loop ⟨pre, 0⟩ en1 induct ls sp params ctors decl.name decl.params
          decl.ty params indices recursive reflexive nested all decl.unsafe_ decl.partial decl.identity ty args pre
          self.nodes self.meta self.env self.env en1.nodes en1.meta en1.env tail htail
          G1 Δ1 T (codes.take params.val) key o hinv1 hT (fun k _ => hscT k trivial)
          (huT.trans (LocalOrigin.Refines.independent o)) (by rw [hfg1.depth]; exact hk)
          (hfg1.usable hu) hpref
      cases tail <;> dsimp! at h <;> cases Result.ok_injective h
      all_goals
        have hatT' := ((hatT.restrict (LocalOrigin.Refines.independent o)).grow hg2.locals).frameGrows hfg2
        refine ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2,
          fun v hv ht d hc ho hp hs => ?_⟩
        obtain ⟨B, hm, hf⟩ := hq2 v hv ht d hc ho hp hs
        refine ⟨codes, hes ▸ appArgs_appElims codes, ?_⟩
        exact .proofOnly hdi (hread.kind.trans hkind) hctor0 (by omega)
          (hatT' d hc ho hp hs) hm hf

end Kernel.Proof.Nbe
