import Proof.Nbe.NeedsBT
import Proof.Nbe.ReductionDefinition

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

private theorem checkLevels_false (u : term.Universes) (params : alloc.vec.Vec U32) :
    ∀ iter result rest,
      StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
        nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool
        iter (u, params) = ok (result, rest) → result = false →
      ∀ l ∈ iter.slice.val.drop iter.i,
        term.Universes.level_allowed u l (alloc.vec.Vec.deref params) = ok true := by
  partial_induct StdModel.any
  intro rec ih iter result rest h hf
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next bound =>
    simp only [bind_ok] at h
    dsimp! only at h
    simp only [nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut] at h
    dsimp! at h
    simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨allowed, ha, h⟩ := bind_eq_ok h
    simp only [bind_ok] at h
    dsimp! at h
    cases allowed with
    | false =>
      change ok (true, _) = ok (result, rest) at h
      cases Result.ok_injective h
      cases hf
    | true =>
      change rec _ (u, params) = ok (result, rest) at h
      have tail := ih _ _ _ h hf
      rw [List.drop_eq_getElem_cons bound]
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ha
      · exact tail l hl
  · have bound : iter.slice.val.length ≤ iter.i := by scalar_tac
    simp [List.drop_eq_nil_of_le bound]

/-- Constant checks preserve the engine and certify safety and universe-parameter support. -/
theorem checkConstant_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    CheckConstantBT W names := by
  intro self n levels out hc G Δ us hi hus
  unfold nbe.Engine.check_constant at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hv
  obtain ⟨decl, hd, hc⟩ := bind_eq_ok hc
  cases decl with
  | Err err =>
    cases Result.ok_injective hc
    exact ⟨rfl, fun h => by cases h⟩
  | Ok decl =>
    obtain ⟨ls, hls, hc⟩ := bind_eq_ok hc
    dsimp! at hc
    split at hc
    · obtain ⟨_, _, hc⟩ := bind_eq_ok hc
      obtain ⟨_, _, hc⟩ := bind_eq_ok hc
      obtain ⟨_, _, hc⟩ := bind_eq_ok hc
      obtain ⟨_, _, hc⟩ := bind_eq_ok hc
      obtain ⟨_, _, hc⟩ := bind_eq_ok hc
      obtain ⟨_, _, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hc
      exact ⟨rfl, fun h => by cases h⟩
    · split at hc
      · obtain ⟨_, _, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        exact ⟨rfl, fun h => by cases h⟩
      · rename_i safe
        split at hc
        · obtain ⟨_, _, hc⟩ := bind_eq_ok hc
          cases Result.ok_injective hc
          exact ⟨rfl, fun h => by cases h⟩
        · rename_i total
          obtain ⟨ls', hls', hc⟩ := bind_eq_ok hc
          simp only [core.slice.Slice.iter, bind_ok] at hc
          obtain ⟨⟨answer, rest⟩, hcheck, hc⟩ := bind_eq_ok hc
          dsimp! at hc
          split at hc
          · obtain ⟨_, _, hc⟩ := bind_eq_ok hc
            cases Result.ok_injective hc
            exact ⟨rfl, fun h => by cases h⟩
          · rename_i noneBad
            cases Result.ok_injective hc
            obtain ⟨di, hdi, hread⟩ := hi.world.declRead hd
            refine ⟨rfl, fun _ => ⟨di, hdi, ?_, ?_⟩⟩
            · simp_all [DeclInfo.Safe, hread.unsafe_, hread.partial_]
            · intro u hu
              have allowed := checkLevels_false self.s.u self.params _ _ _ hcheck
                (by cases answer <;> simp_all)
              have reads := view_levels_spec hus hls'
              obtain ⟨l, hl, hr⟩ := Spec.forall₂_mem_right reads hu
              exact levelAllowed_of_invBT W names self l G Δ u hi hr
                (allowed l (by simpa using hl))

end Kernel.Proof.Nbe
