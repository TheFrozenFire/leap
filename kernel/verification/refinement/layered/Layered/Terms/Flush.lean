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
    (hw : InMemoryArenaWF a) {i : Nat} (hi : i < arenaLen a) : ∃ x, arenaCell a i = some x := by
  rw [arenaCell_eq_append hw]
  have hlt : i < (a.base.values.val ++ a.tail.val).length := by
    simp only [arenaLen, hw.baseLen] at hi
    simpa [List.length_append] using hi
  exact ⟨_, List.getElem?_eq_getElem hlt⟩

/-- Entries sorted strictly by handle, all below `B`, number at most `B`. -/
theorem bounds_len_le {s : scope_backend.Storage} (hw : InMemoryArenaWF s.free_bounds)
    (hsorted : ∀ (i j : Nat) a b, i < j → arenaCell s.free_bounds i = some a →
      arenaCell s.free_bounds j = some b → boundId a < boundId b)
    {B : Nat} (hB : ∀ i a, arenaCell s.free_bounds i = some a → boundId a < B) :
    arenaLen s.free_bounds ≤ B := by
  have hge : ∀ (i : Nat) a, arenaCell s.free_bounds i = some a → i ≤ boundId a := by
    intro i
    induction i with
    | zero => intro _ _; omega
    | succ i ih =>
      intro a ha
      have hlt := arenaCell_some_lt hw ha
      obtain ⟨b, hb⟩ := cell_of_lt hw (show i < arenaLen s.free_bounds by omega)
      have h1 := hsorted i (i + 1) b a (by omega) hb ha
      have h2 := ih b hb
      omega
  by_contra hlt
  obtain ⟨a, ha⟩ := cell_of_lt hw (show B < arenaLen s.free_bounds by omega)
  have h1 := hge B a ha
  have h2 := hB B a ha
  omega

/-- The loop of `Storage::flush_free_tail`: from handle `j` up to `stop`, every saturated cell's tail
bound is appended to the base table as `[handle, bound]`, in increasing handle order. -/
theorem flush_loop_spec (start stop : Usize) :
    ∀ (s : scope_backend.Storage) (j : Usize) (s' : scope_backend.Storage),
      scope_backend.Storage.flush_free_tail_loop s start stop j = ok s' →
      InMemoryArenaWF s.free_bounds → start.val ≤ j.val → stop.val ≤ U32.max →
      arenaLen s.free_bounds ≤ j.val →
      (∃ fb, s' = { s with free_bounds := fb }) ∧ InMemoryArenaWF s'.free_bounds ∧
      ArenaExtends s.free_bounds s'.free_bounds ∧
      (∀ (i : Nat) a, arenaLen s.free_bounds ≤ i → arenaCell s'.free_bounds i = some a →
        j.val ≤ boundId a ∧ boundId a < stop.val ∧
        s.free_tail.val[boundId a - start.val]? = some (a.val.getD 1 0#u32)) ∧
      (∀ (i i' : Nat) a b, arenaLen s.free_bounds ≤ i → i < i' →
        arenaCell s'.free_bounds i = some a → arenaCell s'.free_bounds i' = some b → boundId a < boundId b) ∧
      (∀ (k : Nat) (p : scope_backend.PackedNode), j.val ≤ k → k < stop.val → arenaCell s.packed k = some p →
        inlineFree p = scope_backend.FREE_SAT →
          ∃ i a, arenaCell s'.free_bounds i = some a ∧ boundId a = k) := by
  have hU : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have hUU := u32_max_le_usize_max
  partial_induct scope_backend.Storage.flush_free_tail_loop
  intro loop ih s j s' h hw hj hstop hlen
  dsimp only at h
  split at h
  · rename_i hlt
    have hltv : j.val < stop.val := (UScalar.lt_equiv _ _).mp hlt
    obtain ⟨pn, hpn, h⟩ := bind_eq_ok h
    have hcellj : arenaCell s.packed j.val = some pn := arenaCell_of_index hpn
    obtain ⟨fi, hfi, h⟩ := bind_eq_ok h
    have hfi' : fi = inlineFree pn := Result.ok_injective (hfi.symm.trans (inline_free_eq pn))
    subst hfi'
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1v : i1.val = j.val + 1 := by
      simp only [lift] at hi1
      rw [← Result.ok_injective hi1]
      exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by simp; omega)
    -- the step: either nothing, or the entry for `j` at the end of the table
    have hstep : (a = s.free_bounds ∧ inlineFree pn ≠ scope_backend.FREE_SAT) ∨
        (inlineFree pn = scope_backend.FREE_SAT ∧ InMemoryArenaWF a ∧ ArenaExtends s.free_bounds a ∧
          arenaLen a = arenaLen s.free_bounds + 1 ∧
          ∃ e, arenaCell a (arenaLen s.free_bounds) = some e ∧ boundId e = j.val ∧
            s.free_tail.val[j.val - start.val]? = some (e.val.getD 1 0#u32)) := by
      split at ha
      · rename_i hsat
        right
        obtain ⟨o1, ho1, ha⟩ := bind_eq_ok ha
        obtain ⟨bd, hbd, ha⟩ := bind_eq_ok ha
        obtain ⟨i2, hi2, ha⟩ := bind_eq_ok ha
        simp only [lift] at ho1 hi2
        have ho1v : o1.val = j.val - start.val := by
          rw [← Result.ok_injective ho1]; exact usize_sub_val _ _ hj
        have hi2v : i2.val = j.val := by
          rw [← Result.ok_injective hi2]; exact cast_u32_val (by omega)
        have hbdv := Layered.Nbe.vec_index hbd
        have hroom : arenaLen s.free_bounds < Usize.max := by omega
        obtain ⟨hw', hx, hlen', hnew, -⟩ := arena_push_spec hw hroom ha
        refine ⟨hsat, hw', hx, hlen', _, hnew, ?_, ?_⟩
        · simp [boundId, Std.Array.make, hi2v]
        · rw [← ho1v]; simpa [Std.Array.make] using hbdv
      · rename_i hsat
        cases Result.ok_injective ha
        exact .inl ⟨rfl, hsat⟩
    have hwa : InMemoryArenaWF a := by
      rcases hstep with ⟨rfl, -⟩ | ⟨-, hw', -⟩ <;> assumption
    have hlena : arenaLen a ≤ j.val + 1 := by
      rcases hstep with ⟨rfl, -⟩ | ⟨-, -, -, hl, -⟩ <;> omega
    obtain ⟨⟨fb, hfb⟩, hw2, hx2, hnew2, hsort2, hcomp2⟩ :=
      ih { s with free_bounds := a } i1 s' h hwa (by rw [hi1v]; omega) hstop (by rw [hi1v]; exact hlena)
    simp only at hnew2 hsort2 hcomp2 hx2
    refine ⟨⟨fb, by rw [hfb]⟩, hw2, ?_, fun i e hi he => ?_, fun i i' e b hi hii he hb => ?_,
      fun k p hk hks hp hsat => ?_⟩
    · rcases hstep with ⟨rfl, -⟩ | ⟨-, -, hx, -⟩
      · exact hx2
      · exact hx.trans hx2
    · rcases hstep with ⟨rfl, -⟩ | ⟨-, -, hx, hl, e0, he0, hid0, htail0⟩
      · obtain ⟨h1, h2, h3⟩ := hnew2 i e hi he
        exact ⟨by omega, h2, h3⟩
      · by_cases hia : i < arenaLen a
        · have hi0 : i = arenaLen s.free_bounds := by omega
          subst hi0
          rw [hx2 _ _ he0] at he
          cases he
          exact ⟨by omega, by omega, by rw [hid0]; exact htail0⟩
        · obtain ⟨h1, h2, h3⟩ := hnew2 i e (by omega) he
          exact ⟨by omega, h2, h3⟩
    · rcases hstep with ⟨rfl, -⟩ | ⟨-, -, hx, hl, e0, he0, hid0, -⟩
      · exact hsort2 i i' e b hi hii he hb
      · by_cases hia : i < arenaLen a
        · have hi0 : i = arenaLen s.free_bounds := by omega
          subst hi0
          rw [hx2 _ _ he0] at he
          cases he
          have := (hnew2 i' b (by omega) hb).1
          omega
        · exact hsort2 i i' e b (by omega) hii he hb
    · by_cases hkj : k = j.val
      · subst hkj
        rw [hcellj] at hp
        cases hp
        rcases hstep with ⟨-, hns⟩ | ⟨-, -, -, -, e0, he0, hid0, -⟩
        · exact absurd hsat hns
        · exact ⟨_, e0, hx2 _ _ he0, hid0⟩
      · exact hcomp2 k p (by omega) hks hp hsat
  · rename_i hge
    cases Result.ok_injective h
    have hgev : stop.val ≤ j.val := by
      have := (UScalar.lt_equiv j stop).not.mp hge
      omega
    refine ⟨⟨s.free_bounds, rfl⟩, hw, fun _ _ h => h, fun i e hi he => ?_, fun i i' e b hi _ he _ => ?_,
      fun k p hk hks _ _ => by omega⟩
    · have := arenaCell_some_lt hw he; omega
    · have := arenaCell_some_lt hw he; omega

end Layered.Terms
