import Layered.Terms.MetaCell
import Layered.Nbe.TableHas

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

theorem inlineFree_le (p : scope_backend.PackedNode) : (inlineFree p).val ≤ 127 := by
  unfold inlineFree
  rw [free_shift_val]
  have key : ∀ b : BitVec 8, (b.ushiftRight 1).toNat ≤ 127 := by decide
  have hv : (UScalar.wrapping_shr_UScalar p.flags 1#u8).val =
      (p.flags.bv.ushiftRight ((1#u8).bv.toNat % 8)).toNat := by
    rw [UScalar.val, UScalar.wrapping_shr_UScalar_bv_eq]; rfl
  rw [hv]
  exact key _

theorem inlineFree_sat {p : scope_backend.PackedNode} :
    ¬ inlineFree p < scope_backend.FREE_SAT ↔ inlineFree p = scope_backend.FREE_SAT := by
  have h := inlineFree_le p
  rw [free_sat_val]
  constructor
  · intro hn
    apply UScalar.eq_of_val_eq
    have : ¬ (inlineFree p).val < 127 := fun hl => hn ((UScalar.lt_equiv _ _).mpr (by simpa using hl))
    simp; omega
  · intro he hl
    rw [he] at hl
    exact absurd hl (by decide)

theorem cast_u32_val {j : Usize} (h : j.val ≤ U32.max) : (UScalar.cast .U32 j).val = j.val := by
  have hU : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  rw [UScalar.cast_val_eq]
  have : j.val < 2 ^ UScalarTy.U32.numBits := by simp [UScalarTy.numBits]; omega
  exact Nat.mod_eq_of_lt this

private theorem usize_sub_val (i n : Usize) (hi : n.val ≤ i.val) :
    (Usize.wrapping_sub i n).val = i.val - n.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hb : i.val ≤ Usize.max := by scalar_tac
  have hn : n.val ≤ Usize.max := by scalar_tac
  rw [show i.val + (UScalar.size .Usize - n.val) = (i.val - n.val) + UScalar.size .Usize by omega]
  simp only [Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem cell_of_lt {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (hw : ArenaWF a) {i : Nat} (hi : i < arenaLen a) : ∃ x, arenaCell a i = some x := by
  sorry

/-- Entries sorted strictly by handle, all below `B`, number at most `B`. -/
theorem bounds_len_le {s : scope_backend.Storage} (hw : ArenaWF s.free_bounds)
    (hsorted : ∀ (i j : Nat) a b, i < j → arenaCell s.free_bounds i = some a →
      arenaCell s.free_bounds j = some b → boundId a < boundId b)
    {B : Nat} (hB : ∀ i a, arenaCell s.free_bounds i = some a → boundId a < B) :
    arenaLen s.free_bounds ≤ B := by
  sorry

/-- The loop of `Storage::flush_free_tail`: from handle `j` up to `stop`, every saturated cell's tail
bound is appended to the base table as `[handle, bound]`, in increasing handle order. -/
theorem flush_loop_spec (start stop : Usize) :
    ∀ (s : scope_backend.Storage) (j : Usize) (s' : scope_backend.Storage),
      scope_backend.Storage.flush_free_tail_loop s start stop j = ok s' →
      ArenaWF s.free_bounds → start.val ≤ j.val → stop.val ≤ U32.max →
      arenaLen s.free_bounds ≤ j.val →
      (∃ fb, s' = { s with free_bounds := fb }) ∧ ArenaWF s'.free_bounds ∧
      ArenaExtends s.free_bounds s'.free_bounds ∧
      (∀ (i : Nat) a, arenaLen s.free_bounds ≤ i → arenaCell s'.free_bounds i = some a →
        j.val ≤ boundId a ∧ boundId a < stop.val ∧
        s.free_tail.val[boundId a - start.val]? = some (a.val.getD 1 0#u32)) ∧
      (∀ (i i' : Nat) a b, arenaLen s.free_bounds ≤ i → i < i' →
        arenaCell s'.free_bounds i = some a → arenaCell s'.free_bounds i' = some b → boundId a < boundId b) ∧
      (∀ (k : Nat) (p : scope_backend.PackedNode), j.val ≤ k → k < stop.val → arenaCell s.packed k = some p →
        inlineFree p = scope_backend.FREE_SAT →
          ∃ i a, arenaCell s'.free_bounds i = some a ∧ boundId a = k) := by
  sorry

private theorem usize_min_val_fl (x y : Usize) :
    (core.cmp.impls.OrdUsize.min x y).val = min x.val y.val := by
  unfold core.cmp.impls.OrdUsize.min
  by_cases hlt : y < x
  · simp only [hlt, ↓reduceIte]
    have : y.val < x.val := hlt
    omega
  · simp only [hlt, ↓reduceIte]
    have : x.val ≤ y.val := Nat.le_of_not_lt hlt
    omega

/-- With the base table sorted by handle, the base lookup for a handle the table holds answers that
entry's bound. -/
theorem lookup_base_complete {s : scope_backend.Storage} (hw : ArenaWF s.free_bounds)
    (hsorted : ∀ (i j : Nat) a b, i < j → arenaCell s.free_bounds i = some a →
      arenaCell s.free_bounds j = some b → boundId a < boundId b)
    {e : U32} {k : Nat} {a} (hk : arenaCell s.free_bounds k = some a) (hid : boundId a = e.val) :
    scope_backend.Storage.free_bound_lookup_base s e = ok (some (a.val.getD 1 0#u32)) := by
  sorry

private theorem tailBound_some {s : scope_backend.Storage} {e : Nat} {b : U32} (h : tailBound s e = some b) :
    s.free_tail_base.val ≤ e ∧ s.free_tail.val[e - s.free_tail_base.val]? = some b := by
  unfold tailBound at h
  split at h
  · rename_i hle
    refine ⟨hle, ?_⟩
    split at h
    · rename_i b' hb'
      split at h
      · cases h
      · cases h; exact hb'
    · cases h
  · cases h

/-- `Storage::flush_free_tail` moves every saturated cell's tail bound into the sorted base table and
empties the tail, keeping `TermStoreOK`; it touches only the free-bound fields. -/
theorem flush_free_tail_spec {L : verified_arena.Arena level_ast.Univ} {s s1 : scope_backend.Storage}
    (hok : TermStoreOK L s) (h : scope_backend.Storage.flush_free_tail s = ok s1) :
    (∃ fb ft ftb, s1 = { s with free_bounds := fb, free_tail := ft, free_tail_base := ftb }) ∧
    s1.free_tail.val = [] ∧ TermStoreOK L s1 := by
  sorry

end Layered.Terms
