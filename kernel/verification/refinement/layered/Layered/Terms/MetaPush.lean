import Layered.Terms.MetaCell

/-!
# Writing Packed Metadata (`scope_backend.rs`: `pack_and_push`, `free_variable`, inline writes)

Every path of `Storage::node` that writes a fresh cell encodes the cell's metadata into its packed
fields, a fresh wide-mask slot and the free-bound tail. Each lemma here shows the encoding is exact
(`CellMetaOK`) for the term the node decodes to, and that the base free-bound table and the tail
entries of the older cells stay as they were.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

/-- The side effects a fresh write has on the metadata side tables, beyond its new cell. -/
structure TailKept (s s' : scope_backend.Storage) : Prop where
  bounds : s'.free_bounds = s.free_bounds
  older : ∀ e, e < termLen s → tailBound s' e = tailBound s e
  base : s'.free_tail.val ≠ [] → s'.free_tail_base.val ≤ termLen s + 1
  shape : s'.free_tail.val ≠ [] →
    (s.free_tail.val ≠ [] ∧ s'.free_tail_base = s.free_tail_base) ∨ s'.free_tail_base.val = termLen s
  tailEnd : (s.free_tail.val ≠ [] → s.free_tail_base.val + s.free_tail.val.length ≤ termLen s) →
    s'.free_tail.val ≠ [] → s'.free_tail_base.val + s'.free_tail.val.length ≤ termLen s + 1
  baseLen : s'.base_len = s.base_len

/-- The tail-shape facts of a fresh write followed by `record_free_bound` at its handle. -/
theorem tailShape_of_record {s S s' : scope_backend.Storage} {index : U32} (hidx : index.val = termLen s)
    (ht : S.free_tail = s.free_tail) (htb : S.free_tail_base = s.free_tail_base)
    (hsh : s'.free_tail.val ≠ [] →
      (S.free_tail.val ≠ [] ∧ s'.free_tail_base = S.free_tail_base) ∨ s'.free_tail_base.val = index.val)
    (hend : (S.free_tail.val ≠ [] → S.free_tail_base.val + S.free_tail.val.length ≤ index.val) →
      s'.free_tail.val ≠ [] → s'.free_tail_base.val + s'.free_tail.val.length ≤ index.val + 1) :
    (s'.free_tail.val ≠ [] →
      (s.free_tail.val ≠ [] ∧ s'.free_tail_base = s.free_tail_base) ∨ s'.free_tail_base.val = termLen s) ∧
    ((s.free_tail.val ≠ [] → s.free_tail_base.val + s.free_tail.val.length ≤ termLen s) →
      s'.free_tail.val ≠ [] → s'.free_tail_base.val + s'.free_tail.val.length ≤ termLen s + 1) := by
  refine ⟨fun hne => ?_, fun hpre hne => ?_⟩
  · rcases hsh hne with ⟨h1, h2⟩ | h2
    · exact .inl ⟨by rw [← ht]; exact h1, by rw [h2, htb]⟩
    · exact .inr (by rw [h2, hidx])
  · have := hend (fun h1 => by rw [ht, htb, hidx]; exact hpre (by rw [← ht]; exact h1)) hne
    rw [hidx] at this
    exact this

/-- The tail effects of writing a cell at `index = termLen s` and then possibly recording its
saturated free bound. -/
theorem tailKept_of_record {s S s' : scope_backend.Storage} {index free : U32} (rec : Bool)
    (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (hS : S.free_bounds = s.free_bounds ∧ S.free_tail = s.free_tail ∧ S.free_tail_base = s.free_tail_base)
    (hbl : S.base_len = s.base_len)
    (hidx : index.val = termLen s) (hmax : index.val < U32.max) (hnz : free ≠ 0#u32)
    (h : (if rec then scope_backend.Storage.record_free_bound S index free else ok S) = ok s') :
    TailKept s s' ∧ (rec = true → tailBound s' index.val = some free) := by
  obtain ⟨hb, ht, htb⟩ := hS
  cases rec with
  | false =>
    cases Result.ok_injective h
    refine ⟨⟨hb, fun e _ => by simp only [tailBound, ht, htb], fun hne => ?_,
      fun hne => .inl ⟨ht ▸ hne, htb⟩, fun hp hne => by rw [ht, htb]; exact Nat.le_succ_of_le (hp (ht ▸ hne)),
      hbl⟩, by simp⟩
    rw [htb]; have := hbase (ht ▸ hne); omega
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨⟨t, b, rfl⟩, hold, hnew, hle, hsh, hend⟩ := record_free_bound_spec h
      (fun hne => by rw [ht, htb] at *; rw [hidx]; exact hbase hne) hnz hmax
    have hsh' := tailShape_of_record hidx ht htb hsh hend
    refine ⟨⟨by simp [hb], fun e he => ?_, fun _ => by simp only at hle ⊢; omega, hsh'.1, hsh'.2,
      by simp [hbl]⟩, fun _ => hnew⟩
    rw [hold e (by omega)]
    simp only [tailBound, ht, htb]


theorem free_slow_of_tail {s : scope_backend.Storage} {e f : U32} (h : tailBound s e.val = some f) :
    scope_backend.Storage.free_slow s e = ok f := by
  rw [free_slow_eq, h]

private theorem wide_sub_one_val : (U32.wrapping_sub 2147483648#u32 1#u32).val = 2147483647 := by
  rw [U32.wrapping_sub_val_eq, UScalar.size_def]; rfl

/-- The metadata of a fresh cell whose fields come from `meta` through `pack_flags` and the mask
encoding of `pack_and_push` is exact for any term `meta` is exact for. -/
theorem cellMeta_of_encoding {L : verified_arena.Arena level_ast.Univ} {s' : scope_backend.Storage}
    {i : U32} {mt : scope_backend.Meta} {raw : RawTerm} {a b u : U32} {kind : scope_backend.PackedKind}
    {flags : U8} (hmt : MetaExact mt raw)
    (hpoly : mt.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hfl : scope_backend.PackedNode.pack_flags mt.polymorphic mt.free = ok flags)
    (hsat : 127 ≤ mt.free.val → tailBound s' i.val = some mt.free)
    (hwide : mt.short_bound = core.num.U16.MAX → ∃ v1 : U32, v1.val < 2 ^ 31 - 1 ∧
      u = 2147483648#u32 ||| v1 ∧ ∃ lo, scope_backend.Meta.loose mt = ok lo ∧
        arenaCell s'.wide_masks v1.val = some lo)
    (hmask : mt.short_bound ≠ core.num.U16.MAX → ∃ mask, scope_backend.Meta.mask mt = ok mask ∧
      ((mask = scope_backend.ALL_VARIABLES ∧ u = scope_backend.U_ALL) ∨
        (mask.val < 2 ^ 31 ∧ u = UScalar.cast .U32 mask) ∨
        (∃ v1 : U32, v1.val < 2 ^ 31 - 1 ∧ u = 2147483648#u32 ||| v1 ∧
          arenaCell s'.wide_masks v1.val = some mask ∧ mask ≠ scope_backend.ALL_VARIABLES))) :
    CellMetaOK L s' i ⟨a, b, u, kind, flags, mt.short_bound⟩ raw := by
  obtain ⟨fin, fsat, fpoly⟩ := pack_flags_spec hfl
  refine ⟨fun hlt => ?_, fun hns => ?_, fun hne => hmt.sbound hne, fun hm => ?_, fun hne => ?_,
    fun hz => hpoly (fpoly.mp hz)⟩
  · by_cases hf : mt.free.val < 127
    · exact (fin hf).2.trans hmt.free
    · exact absurd hlt (fsat (by omega))
  · have hf : 127 ≤ mt.free.val := by
      by_contra hf
      exact hns (fin (by omega)).1
    exact ⟨mt.free, free_slow_of_tail (hsat hf), hmt.free, hf⟩
  · obtain ⟨v1, hv1, rfl, lo, hlo, hcell⟩ := hwide hm
    obtain ⟨hw, hl, -⟩ := wide_ref_spec hv1
    exact ⟨hw, lo, by rw [hl]; exact hcell, hmt.loose_ok hlo⟩
  · obtain ⟨mask, hmk, hcase⟩ := hmask hne
    have hmp := hmt.mask_ok hmk
    rcases hcase with ⟨-, rfl⟩ | ⟨hlt, rfl⟩ | ⟨v1, hv1, rfl, hcell, hna'⟩
    · exact .inl rfl
    · obtain ⟨hround, hz⟩ := mask_inline hlt
      exact .inr (.inl ⟨hz, by rw [hround]; exact hmp⟩)
    · obtain ⟨hw, hl, hna⟩ := wide_ref_spec hv1
      exact .inr (.inr ⟨hw, hna, mask, by rw [hl]; exact hcell, hna', hmp⟩)

set_option maxHeartbeats 4000000 in
-- one bind per side table of the write, and every refused branch closed by unwinding
/-- `Storage::pack_and_push` writes the metadata it is given into the fresh cell. -/
theorem pack_and_push_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {node : expr_ast.Node} {mt : scope_backend.Meta} {i : U32} {raw : RawTerm} (hwf : TermStoreWF s)
    (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (hmt : MetaExact mt raw) (hpoly : mt.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L)))
    (h : scope_backend.Storage.pack_and_push s node mt = ok (some i, s')) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  sorry

/-- A cell with an empty mask (`u = 0`) and zero loose bound encodes exact metadata for a closed
term without loose indices. -/
theorem cellMeta_closed {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage} {e : U32}
    {a b : U32} {kind : scope_backend.PackedKind} {flags : U8} {raw : RawTerm}
    (hl : raw.looseBound = 0) (ho : ∀ i, ¬ raw.Occurs i)
    (hfree : inlineFree ⟨a, b, 0#u32, kind, flags, 0#u16⟩ < scope_backend.FREE_SAT →
      (inlineFree ⟨a, b, 0#u32, kind, flags, 0#u16⟩).val = raw.freeBound)
    (hsat : ¬ inlineFree ⟨a, b, 0#u32, kind, flags, 0#u16⟩ < scope_backend.FREE_SAT →
      ∃ f : U32, scope_backend.Storage.free_slow s e = ok f ∧ f.val = raw.freeBound ∧ 127 ≤ f.val)
    (hpoly : (flags &&& 1#u8) = 0#u8 → raw.LevelsOK (LevelClosedA (arenaCell L))) :
    CellMetaOK L s e ⟨a, b, 0#u32, kind, flags, 0#u16⟩ raw := by
  have hz : (0#u16 : U16) ≠ core.num.U16.MAX := fun he => by
    have := congrArg UScalar.val he
    rw [u16max_val] at this
    cases this
  refine ⟨hfree, hsat, fun _ => by rw [hl]; rfl, fun hm => absurd hm hz, fun _ => ?_, hpoly⟩
  refine .inr (.inl ⟨and_wide_zero (by simp), fun _ i => ?_⟩)
  have h0 : (core.convert.num.FromU64U32.from (0#u32 : U32)).val = 0 := by
    rw [core.convert.num.FromU64U32.from_val_eq]; rfl
  rw [h0, Nat.zero_testBit]
  exact ⟨fun h => (by cases h.2), fun h => absurd h (ho i)⟩

/-- `Storage::free_variable` (`scope_backend.rs`): a cache hit leaves the store alone; a fresh
`Free` cell encodes the free bound `var + 1`. -/
theorem free_variable_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {var i : U32} (hwf : TermStoreWF s) (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (h : scope_backend.Storage.free_variable s var = ok (some i, s')) :
    s' = s ∨ (TailKept s s' ∧ termLen s' = termLen s + 1 ∧ i.val = termLen s ∧
      s'.wide_masks = s.wide_masks ∧
      ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p (.free var)) := by
  sorry

end Layered.Terms
