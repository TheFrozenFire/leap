import Proof.Nbe.LevelPrimitives
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

private theorem clone_level_list (xs : List U32) :
    StdModel.cloneList core.clone.CloneU32 xs = ok ⟨xs, rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [StdModel.cloneList, core.clone.CloneU32, bind_ok, ih]

/-- Level-list interning preserves the evaluator and its levelwise readings. -/
theorem levelList_inv (W : World) (names : verified_arena.Arena env.NameKey) :
    ∀ self (levels : Slice U32) l en, nbe.Engine.list self levels = ok (l, en) →
      ∀ G Δ us, Inv W G Δ names self → List.Forall₂ (Rd.LvlReads (Rd.ofEngine names self)) levels.val us →
      Inv W G Δ names en ∧ EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names en) ∧
        (Rd.ofEngine names en).LvlsReads l us ∧ LocalFootprint 0 self en := by
  intro self levels l self' hc G Δ us hi hus
  unfold nbe.Engine.list at hc
  obtain ⟨hit, hh, hc⟩ := bind_eq_ok hc
  have hlookup : Model.FiniteMap.lookup self.s.list_ids.contents levels = hit := by
    simpa only [std.collections.hash.map.HashMap.get,
      show Box.Insts.CoreBorrowBorrow (Slice U32) alloc.alloc.Global =
        ⟨fun k => ok k⟩ from rfl,
      Model.search_identity _ levelList_eq_spec, bind_ok, Model.FiniteMap.lookup,
      Result.ok.injEq] using hh
  cases hit with
  | some found =>
    cases Result.ok_injective hc
    exact ⟨hi, .refl _, ⟨levels, hi.cache.listIds levels l hlookup, hus⟩, .refl _ _⟩
  | none =>
    obtain ⟨i, hid, hc⟩ := bind_eq_ok hc
    obtain ⟨copied, hcopy, hc⟩ := bind_eq_ok hc
    have hcopied : copied = levels := by
      simp only [core.convert.IntoFrom.into,
        BoxSlice.Insts.CoreConvertFromShared0Slice.from, clone_level_list, bind_ok] at hcopy
      rw [Slice.eq_iff]
      simpa [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse] using
        congrArg Slice.val (Result.ok_injective hcopy).symm
    subst copied
    obtain ⟨lists, hpush, hc⟩ := bind_eq_ok hc
    obtain ⟨⟨old, ids⟩, hins, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    have hv := vec_push hpush
    have hiv : l.val = self.s.lists.val.length := (id_val hid).trans (alloc.vec.Vec.len_val _)
    have hnew : lists.val[l.val]? = some levels := by simp [hv, hiv]
    have hl : ∀ (j : Nat) ls, self.s.lists.val[j]? = some ls → lists.val[j]? = some ls := by
      intro j ls hj
      rw [hv, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
      exact hj
    have hids : ∀ b l, Model.FiniteMap.lookup ids.contents b = some l →
        lists.val[l.val]? = some b := by
      intro b l hb
      rw [Terms.map_insert_contents levelList_eq_spec hins] at hb
      by_cases he : b = levels
      · subst b
        rw [Model.FiniteMap.lookup_put_same] at hb
        cases hb
        exact hnew
      · rw [Model.FiniteMap.lookup_put_other _ _ _ _ he] at hb
        exact hl _ _ (hi.cache.listIds b l hb)
    have hs := StoreExtends.levelStore (Rd.ofEngine names self) self.s.u lists ids self.s.level_eqs
      (.refl _) hl
    have hlb : lists.val.length ≤ U32.max - 1 := by
      have := id_lt_stuck hid
      simp only [hv, List.length_append, List.length_singleton]
      omega
    exact ⟨hi.levelStore self.s.u lists ids self.s.level_eqs (.refl _) hi.store.universes
        hl hids hi.cache.levelEqs hlb, hs.issued, ⟨levels, hnew, hus⟩, LocalFootprint.of_eq rfl⟩

end Kernel.Proof.Nbe

