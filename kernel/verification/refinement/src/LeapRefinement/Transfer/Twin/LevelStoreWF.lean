module

public import LeapRefinement.Transfer.Twin.VerifiedInterner

/-! Frame facts for the level store: what `verified_level_store.intern` preserves. Callers that carry `ArenaWF` of
the level arena and the interner's base premise through a run use these. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Terms
open Leap.Host Leap.Refinement.Fixpoint

namespace Leap.Host.Transfer

private theorem arc_exclusive_mut_snd {T : Type} {a : alloc.sync.Arc T}
    {r : T × (T → alloc.sync.Arc T)}
    (h : verified_exclusive.arc_exclusive_mut a = ok r) : ∀ x, r.2 x = x := by
  unfold verified_exclusive.arc_exclusive_mut at h
  rw [alloc.sync.Arc.get_mut.eq_source] at h
  simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at h
  intro x
  rw [← h]

private theorem arc_exclusive_mut_fst2 {T : Type} {a : alloc.sync.Arc T}
    {r : T × (T → alloc.sync.Arc T)}
    (h : verified_exclusive.arc_exclusive_mut a = ok r) : r.1 = a := by
  unfold verified_exclusive.arc_exclusive_mut at h
  rw [alloc.sync.Arc.get_mut.eq_source] at h
  simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at h
  rw [← h]

/-- `Map::insert` never writes `.flat`: every return is a record update of `local`, `removed`, `len` or `undo`. -/
private theorem map_insert_flat {K V : Type} {hash : core.hash.Hash K} {eq : core.cmp.Eq K}
    {sh : storage.StableHash K} {cl : core.clone.Clone K} {rec : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} {k : K} {v : V}
    (h : storage.Map.insert hash eq sh cl rec m k v = ok m') : m'.flat = m.flat := by
  unfold storage.Map.insert at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr mm =>
    cases Result.ok_injective h
    split at hs
    · dsimp only at hs
      split at hs
      · obtain ⟨⟨_, hm⟩, -, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs; rfl
      · simp at hs
    · simp at hs
  | inl u =>
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    obtain ⟨uk, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨removed, hs'⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨old, hm⟩, -, h⟩ := bind_eq_ok h
    cases uk with
    | none => cases Result.ok_injective h; rfl
    | some key1 =>
      obtain ⟨⟨o1, amb⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨mu, ub⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨w, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rfl

/-- `verified_level_store.intern` keeps the level arena well formed and the interner's base map flat-backed: a
refusal returns both unchanged, and the push path extends the arena below `Usize.MAX` and inserts into a map whose
`flat` it keeps. -/
theorem verified_level_store.intern_wf {source : verified_arena.Arena level_ast.Univ}
    {hints : verified_interner.Interner level_ast.Univ U32} {node : level_ast.Univ}
    {r : Option U32} {source' : verified_arena.Arena level_ast.Univ}
    {hints' : verified_interner.Interner level_ast.Univ U32}
    (hw : ArenaWF source)
    (hfm : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (h : verified_level_store.intern source hints node = ok (r, source', hints')) :
    ArenaWF source' ∧ (∀ fm, (alloc.sync.Arc.deref hints'.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  unfold verified_level_store.intern at h
  obtain ⟨length, hl, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  by_cases hc : b = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨o, hget, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      simp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inl _ =>
        simp only at h
        by_cases hm : length = core.num.Usize.MAX
        · rw [ite_eq_left hm] at h
          cases Result.ok_injective h
          exact ⟨hw, hfm⟩
        · rw [ite_eq_right hm] at h
          obtain ⟨i, hi, h⟩ := bind_eq_ok h
          by_cases hg : length > i
          · rw [ite_eq_left hg] at h
            cases Result.ok_injective h
            exact ⟨hw, hfm⟩
          · rw [ite_eq_right hg] at h
            obtain ⟨index, hidx, h⟩ := bind_eq_ok h
            obtain ⟨source1, hpush, h⟩ := bind_eq_ok h
            obtain ⟨hints1, hins, h⟩ := bind_eq_ok h
            have hflat : (alloc.sync.Arc.deref hints1.base).flat =
                (alloc.sync.Arc.deref hints.base).flat := by
              unfold verified_interner.Interner.insert at hins
              by_cases hp : hints.private = true
              · simp only [hp, ↓reduceIte] at hins
                obtain ⟨u, hu, hins⟩ := bind_eq_ok hins
                cases Result.ok_injective hins
                simp
              · have hpf : hints.private = false := Bool.eq_false_iff.mpr hp
                simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hins
                obtain ⟨e, he, hins⟩ := bind_eq_ok hins
                by_cases hb2 : e = true
                · simp only [hb2, ↓reduceIte] at hins
                  by_cases hl2 : hints.leases > 0#usize
                  · simp only [hl2, ↓reduceIte] at hins
                    obtain ⟨u, hu, hins⟩ := bind_eq_ok hins
                    cases Result.ok_injective hins
                    simp
                  · simp only [hl2, ↓reduceIte] at hins
                    obtain ⟨ex, hex, hins⟩ := bind_eq_ok hins
                    obtain ⟨m1, hmi, hins⟩ := bind_eq_ok hins
                    cases Result.ok_injective hins
                    rw [arc_exclusive_mut_snd hex m1]
                    rw [arc_exclusive_mut_fst2 hex] at hmi
                    exact map_insert_flat hmi
                · simp only [hb2, ↓reduceIte, Bool.false_eq_true] at hins
                  obtain ⟨u, hu, hins⟩ := bind_eq_ok hins
                  cases Result.ok_injective hins
                  simp
            have hlen' := arena_len_of_bounded hw.bounded hl
            have hlen : arenaLen source < Usize.max := by
              rw [← hlen']
              have hmax : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
              have hle : length.val ≤ Usize.max := by scalar_tac
              have hne : length.val ≠ Usize.max := fun heq =>
                hm (UScalar.eq_of_val_eq (heq.trans hmax.symm))
              omega
            have hWF : ArenaWF source1 := (arena_push_wf hw hlen hpush).1
            have hfm' : ∀ fm, (alloc.sync.Arc.deref hints1.base).flat = some fm →
                FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
                  (alloc.sync.Arc.deref fm).entries := by
              intro fm hf
              rw [hflat] at hf
              exact hfm fm hf
            cases Result.ok_injective h
            exact ⟨hWF, hfm'⟩
      | inr _ =>
        simp at hs
    | some index =>
      simp only at h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inr v =>
        simp only at h
        cases Result.ok_injective h
        have hv : source' = source ∧ hints' = hints := by
          simp only [lift, bind_ok] at hs
          obtain ⟨o1, -, hs⟩ := bind_eq_ok hs
          cases o1 with
          | none => simp at hs
          | some old =>
            simp only [Aeneas.Std.bind_assoc] at hs
            obtain ⟨b1, -, hs⟩ := bind_eq_ok hs
            by_cases hb1 : b1 = true
            · simp only [hb1, ↓reduceIte, bind_ok] at hs
              cases Result.ok_injective hs
              exact ⟨rfl, rfl⟩
            · simp [hb1] at hs
        obtain ⟨rfl, rfl⟩ := hv
        exact ⟨hw, hfm⟩
      | inl _ =>
        simp only at h
        by_cases hm : length = core.num.Usize.MAX
        · rw [ite_eq_left hm] at h
          cases Result.ok_injective h
          exact ⟨hw, hfm⟩
        · rw [ite_eq_right hm] at h
          obtain ⟨i, hi, h⟩ := bind_eq_ok h
          by_cases hg : length > i
          · rw [ite_eq_left hg] at h
            cases Result.ok_injective h
            exact ⟨hw, hfm⟩
          · rw [ite_eq_right hg] at h
            obtain ⟨index, hidx, h⟩ := bind_eq_ok h
            obtain ⟨source1, hpush, h⟩ := bind_eq_ok h
            obtain ⟨hints1, hins, h⟩ := bind_eq_ok h
            have hflat : (alloc.sync.Arc.deref hints1.base).flat =
                (alloc.sync.Arc.deref hints.base).flat := by
              unfold verified_interner.Interner.insert at hins
              by_cases hp : hints.private = true
              · simp only [hp, ↓reduceIte] at hins
                obtain ⟨u, hu, hins⟩ := bind_eq_ok hins
                cases Result.ok_injective hins
                simp
              · have hpf : hints.private = false := Bool.eq_false_iff.mpr hp
                simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hins
                obtain ⟨e, he, hins⟩ := bind_eq_ok hins
                by_cases hb2 : e = true
                · simp only [hb2, ↓reduceIte] at hins
                  by_cases hl2 : hints.leases > 0#usize
                  · simp only [hl2, ↓reduceIte] at hins
                    obtain ⟨u, hu, hins⟩ := bind_eq_ok hins
                    cases Result.ok_injective hins
                    simp
                  · simp only [hl2, ↓reduceIte] at hins
                    obtain ⟨ex, hex, hins⟩ := bind_eq_ok hins
                    obtain ⟨m1, hmi, hins⟩ := bind_eq_ok hins
                    cases Result.ok_injective hins
                    rw [arc_exclusive_mut_snd hex m1]
                    rw [arc_exclusive_mut_fst2 hex] at hmi
                    exact map_insert_flat hmi
                · simp only [hb2, ↓reduceIte, Bool.false_eq_true] at hins
                  obtain ⟨u, hu, hins⟩ := bind_eq_ok hins
                  cases Result.ok_injective hins
                  simp
            have hlen' := arena_len_of_bounded hw.bounded hl
            have hlen : arenaLen source < Usize.max := by
              rw [← hlen']
              have hmax : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
              have hle : length.val ≤ Usize.max := by scalar_tac
              have hne : length.val ≠ Usize.max := fun heq =>
                hm (UScalar.eq_of_val_eq (heq.trans hmax.symm))
              omega
            have hWF : ArenaWF source1 := (arena_push_wf hw hlen hpush).1
            have hfm' : ∀ fm, (alloc.sync.Arc.deref hints1.base).flat = some fm →
                FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord
                  (alloc.sync.Arc.deref fm).entries := by
              intro fm hf
              rw [hflat] at hf
              exact hfm fm hf
            cases Result.ok_injective h
            exact ⟨hWF, hfm'⟩
  · have hf : b = false := Bool.eq_false_iff.mpr hc
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨hw, hfm⟩

end Leap.Host.Transfer
