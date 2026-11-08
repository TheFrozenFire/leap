import Proof.Nbe.ComparisonCacheBC
import Proof.Nbe.Sized

open Aeneas Aeneas.Std Result Kernel
namespace Kernel.Proof.Nbe

/-- Two readings of the same unordered packed key identify the same pair up to exchange. -/
theorem NeedsBC.PairKey.same_pair {key x y x' y'}
    (h : NeedsBC.PairKey key x y) (h' : NeedsBC.PairKey key x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact .inl (pack_inj (h.symm.trans h'))
  · exact .inr (pack_inj (h.symm.trans h'))
  · exact .inr (by obtain ⟨rfl, rfl⟩ := pack_inj (h.symm.trans h'); exact ⟨rfl, rfl⟩)
  · exact .inl (by obtain ⟨rfl, rfl⟩ := pack_inj (h.symm.trans h'); exact ⟨rfl, rfl⟩)

/-- A positive unordered cache hit replays its stored orientation without reversing a derivation. -/
theorem NeedsBC.equalCacheReplay_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.EqualCacheReplaySpec W names := by
  intro self x y eager key t hit ht hh hsome hk G Δ a b hi ha hb hux huy
  cases hit with
  | none => cases hsome
  | some val =>
    cases val
    have bounded : ∀ {v A}, ReadsVal (Rd.ofEngine names self) v A → v.val < 4294967295 := by
      intro v A hr
      obtain ⟨val, hv⟩ := Option.isSome_iff_exists.mp hr.isSome
      obtain ⟨slot, hs, _⟩ := Option.map_eq_some_iff.mp hv
      have hlt := (List.getElem?_eq_some_iff.mp hs).1
      have hbound := hi.store.bounds.vals
      rw [U32.max_eq] at hbound
      omega
    have hxa := bounded ha
    have hyb := bounded hb
    have hne : key ≠ table.EMPTY := by
      intro he
      have he' : key.val = 18446744073709551615 := by
        rw [he]
        simp [table.EMPTY, core.num.U64.MAX, U64.rMax, U64.numBits]
      rcases hk with hk | hk <;> omega
    have htab := array_index_some ht
    have hbound : eager.val < 2 := by
      have := (List.getElem?_eq_some_iff.mp htab).1
      simpa using this
    have heq : t = self.s.equal.val[eager.val]'(by simpa using hbound) :=
      (List.getElem?_eq_some_iff.mp htab).2.symm
    obtain ⟨x', y', a', b', hk', ha', hb', hev⟩ :=
      hi.cache.equal eager.val hbound key (heq ▸ table_get_has hne hh)
    rcases NeedsBC.PairKey.same_pair hk' hk with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · subst x' y'
      cases ha'.functional ha
      cases hb'.functional hb
      exact fun Δ' hc ho _ _ => hev Δ' hc ho
    · subst x' y'
      cases ha'.functional hb
      cases hb'.functional ha
      have ho : (G.pairOrigin y x).Refines (G.pairOrigin x y) :=
        LocalOrigin.Refines.join (LocalOrigin.Refines.join_right hux huy)
          (LocalOrigin.Refines.join_left _ _)
      intro Δ' hc hu _ _
      exact (hev Δ' hc (ho _ hu)).symm

/-- An asymmetric successful cache query refutes query-oriented replay, even
though the unordered replay specification is supplied by the invariant. -/
theorem NeedsBC.not_orientedReplay_of_hit {W names self x y eager key t hit G Δ a b}
    (hi : Inv W G Δ names self)
    (ha : ReadsVal (Rd.ofEngine names self) x a)
    (hb : ReadsVal (Rd.ofEngine names self) y b)
    (hux : G.UsableVal Δ x) (huy : G.UsableVal Δ y)
    (ht : Array.index_usize self.s.equal eager = ok t)
    (hh : table.Table.get (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t key = ok hit)
    (hsome : hit.isSome = true) (hk : NeedsBC.PairKey key x y)
    (hbad : ¬ ConvD W Δ a b) : ¬ NeedsBC.OrientedCacheReplaySpec W names := by
  intro replay
  have h := replay self x y eager key t hit ht hh hsome hk G Δ a b hi ha hb
  exact hbad (h.here hi.current (LocalOrigin.join_allows hux huy))

/-- Either cache orientation has a sized derivation usable by symmetric joins. -/
theorem ConversionEvidence.sized {W T o a b} (h : ConversionEvidence W T o a b)
    {Δ} (hc : Δ.Current T) (ho : o.Allows Δ) :
    ∃ s, DerivesS W Δ (.conv a b) s ∨ DerivesS W Δ (.conv b a) s := by
  rcases h Δ hc ho with h | h
  · obtain ⟨s, hs⟩ := h.sized
    exact ⟨s, .inl hs⟩
  · obtain ⟨s, hs⟩ := h.sized
    exact ⟨s, .inr hs⟩

end Kernel.Proof.Nbe
