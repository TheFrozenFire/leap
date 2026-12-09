import LeapRefinement.Terms.ArenaWF
import Layered.Check.ArcLaw
import Layered.Check.InputPrefix
import Layered.Check.MapJournal
import Layered.Check.EnvNames
import Layered.Check.InternName

/-!
# Environment Transactions (`env.rs:229-267`)

`Environment::begin_transaction` freezes the name arenas and opens a checkpoint on the declaration
map, the name map and the name interner; `commit_transaction` closes it, and `rollback_transaction`
rolls the three maps back and truncates the name arenas to the length `begin_transaction` returned.
`EnvJournaled ev snaps` records the environments at the open checkpoints, outermost first: each map
is `Journaled` with their states over its unchanged flat base, and their name arenas are prefixes of
each other and of the current ones. Rollback then gives an environment that `EnvAgrees` with the
innermost checkpoint's, and commit one that agrees with the current environment.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Check

/-! ### Exclusive `Arc` borrows and arena truncation -/

theorem arc_exclusive_mut_ok {T : Type}
    (hArc : ∀ (x : alloc.sync.Arc T) (o : Option T) (back : Option T → alloc.sync.Arc T),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
        (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {a : alloc.sync.Arc T} {t : T}
    {back : T → alloc.sync.Arc T} (h : verified_exclusive.arc_exclusive_mut a = Result.ok (t, back)) :
    t = a ∧ ∀ y, back y = y := by
  unfold verified_exclusive.arc_exclusive_mut at h
  obtain ⟨⟨o, gb⟩, hgm, h⟩ := bind_eq_ok h
  rcases hArc a o gb hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
  · obtain ⟨_, hexp, _⟩ := bind_eq_ok h
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  · obtain ⟨⟨t0, eb⟩, hexp, h⟩ := bind_eq_ok h
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun y => hback y⟩

theorem arenaVals_length {α : Type} {a : verified_arena.Arena α} (hwf : InMemoryArenaWF a) :
    (arenaVals a).length = arenaLen a := by
  simp [arenaVals, arenaLen, hwf.baseLen]

theorem arenaCell_eq_vals {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α} (hwf : InMemoryArenaWF a) (i : Nat) :
    arenaCell a i = (arenaVals a)[i]? :=
  arenaCell_eq_append hwf i

theorem arena_freeze_vals {α : Type} (hArc : ArcGetMutLaw) {a a' : verified_arena.Arena α}
    (hwf : InMemoryArenaWF a) (h : verified_arena.Arena.freeze a = Result.ok (true, a')) :
    InMemoryArenaWF a' ∧ arenaVals a' = arenaVals a := by
  sorry

/-- `storage.Base.append` (within the length bound): the length grows by the tail's, the tail is
emptied, and the records land at the end of the materialized values (in memory) or of the flat
tail (mapped). -/
private theorem base_append_gen {α : Type} {b b' : storage.Base α} {tail tail' : alloc.vec.Vec α}
    (hbound : b.len.val + tail.val.length ≤ Usize.max)
    (h : storage.Base.append b tail = Result.ok (b', tail')) :
    b'.len.val = b.len.val + tail.val.length ∧ tail'.val = [] ∧
    ((b.flat = none ∧ b'.flat = none ∧ b'.values.val = b.values.val ++ tail.val) ∨
     (∃ fl t', b.flat = some fl ∧ b'.values = b.values ∧ b'.flat = some { fl with tail := t' } ∧
        t'.val = fl.tail.val ++ tail.val)) := by
  have hlen' := Leap.Refinement.Models.usize_wrapping_add_val b.len (alloc.vec.Vec.len tail) hbound
  unfold storage.Base.append at h
  cases hf : b.flat with
  | none =>
    simp only [hf, lift, bind_ok] at h
    obtain ⟨isEmp, hisEmp, h2⟩ := bind_eq_ok h
    have hisEmpEq : isEmp = b.values.val.isEmpty := by
      simp only [alloc.vec.Vec.is_empty] at hisEmp
      exact (Result.ok_injective hisEmp).symm
    subst hisEmpEq
    by_cases he : b.values.val.isEmpty = true
    · have hnil : b.values.val = [] := List.isEmpty_iff.mp he
      simp only [he, ↓reduceIte] at h2
      obtain ⟨_, _, h3⟩ := bind_eq_ok h2
      obtain ⟨_, _, h4⟩ := bind_eq_ok h3
      split at h4
      · simp only [core.mem.swap] at h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
        exact ⟨hlen', hnil, .inl ⟨rfl, rfl, by simp [hnil]⟩⟩
      · obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        simp only [alloc.vec.Vec.append] at happ
        split at happ
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective happ)
          exact ⟨hlen', rfl, .inl ⟨rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
        · simp at happ
    · have heFalse : b.values.val.isEmpty = false := Bool.eq_false_iff.mpr he
      simp only [heFalse, Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      simp only [alloc.vec.Vec.append] at happ
      split at happ
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective happ)
        exact ⟨hlen', rfl, .inl ⟨rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
      · simp at happ
  | some fl =>
    simp only [hf, lift, bind_ok] at h
    obtain ⟨isEmp, hisEmp, h2⟩ := bind_eq_ok h
    have hisEmpEq : isEmp = fl.tail.val.isEmpty := by
      simp only [alloc.vec.Vec.is_empty] at hisEmp
      exact (Result.ok_injective hisEmp).symm
    subst hisEmpEq
    by_cases he : fl.tail.val.isEmpty = true
    · have hnil : fl.tail.val = [] := List.isEmpty_iff.mp he
      simp only [he, ↓reduceIte] at h2
      obtain ⟨_, _, h3⟩ := bind_eq_ok h2
      obtain ⟨_, _, h4⟩ := bind_eq_ok h3
      split at h4
      · simp only [core.mem.swap] at h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
        exact ⟨hlen', hnil, .inr ⟨fl, tail, rfl, rfl, rfl, by simp [hnil]⟩⟩
      · obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        simp only [alloc.vec.Vec.append] at happ
        split at happ
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective happ)
          exact ⟨hlen', rfl, .inr ⟨fl, _, rfl, rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
        · simp at happ
    · have heFalse : fl.tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
      simp only [heFalse, Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      simp only [alloc.vec.Vec.append] at happ
      split at happ
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective happ)
        exact ⟨hlen', rfl, .inr ⟨fl, _, rfl, rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
      · simp at happ

private theorem usize_max_lt' : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
  simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
  have : 0 < 2 ^ System.Platform.numBits := by positivity
  omega

private theorem usize_size_eq : UScalar.size .Usize = Usize.max + 1 := by
  simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
  have hpos : 0 < 2 ^ Usize.numBits := by positivity
  omega

/-- Below the sealed length a mapped base reads its pages and chunks, not its flat tail. -/
private theorem get_packed_lt_sealed {α : Type} (r : storage.PageRecord α) {b b' : storage.Base α}
    {fl : storage.Flat α} {t' : alloc.vec.Vec α} (hb : b.flat = some fl)
    (hb' : b'.flat = some { fl with tail := t' }) {i : Usize} (hi : i.val < fl.sealed_len.val) :
    storage.Base.get_packed r b' i = storage.Base.get_packed r b i := by
  have hni : ¬ (i ≥ fl.sealed_len) := by rw [ge_iff_le, UScalar.le_equiv]; omega
  unfold storage.Base.get_packed
  simp only [hb, hb', core.option.Option.as_ref, bind_ok, hni, ↓reduceIte]

/-- From the sealed length on, a mapped base reads its flat tail. -/
private theorem get_packed_ge_sealed {α : Type} (r : storage.PageRecord α) {b : storage.Base α}
    {fl : storage.Flat α} (hb : b.flat = some fl) {i : Usize} (hi : fl.sealed_len.val ≤ i.val) :
    storage.Base.get_packed r b i = Result.ok (fl.tail.val[i.val - fl.sealed_len.val]?) := by
  have hge : i ≥ fl.sealed_len := by rw [ge_iff_le, UScalar.le_equiv]; omega
  have hw : (Usize.wrapping_sub i fl.sealed_len).val = i.val - fl.sealed_len.val :=
    Leap.Refinement.Models.uscalar_wrapping_sub_val i fl.sealed_len hi
  unfold storage.Base.get_packed
  simp only [hb, core.option.Option.as_ref, bind_ok, hge, ↓reduceIte, lift, alloc.vec.Vec.deref,
    Slice.from_val, Leap.Refinement.Models.slice_get_usize_spec]
  rw [hw]

private theorem get_packed_none {α : Type} (r : storage.PageRecord α) {b : storage.Base α}
    (hb : b.flat = none) (i : Usize) : storage.Base.get_packed r b i = Result.ok none := by
  unfold storage.Base.get_packed
  simp [hb, core.option.Option.as_ref]

/-- `try_get` reads the materialized values, then the arena tail, then the packed base. -/
private theorem try_get_eq {α : Type} (r : storage.PageRecord α) (a : verified_arena.Arena α) (i : Usize) :
    verified_arena.Arena.try_get r a i =
      match a.base.values.val[i.val]? with
      | some x => Result.ok (some x)
      | none =>
        match a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? with
        | some y => Result.ok (some y)
        | none => storage.Base.get_packed r a.base i := by
  unfold verified_arena.Arena.try_get storage.Base.get_with_tail
  simp only [alloc.sync.Arc.deref, lift, bind_ok, Leap.Refinement.Models.slice_get_usize_spec,
    alloc.vec.Vec.deref, Slice.from_val]
  cases a.base.values.val[i.val]? with
  | some x => rfl
  | none =>
    simp only
    cases a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? <;> rfl

/-- `verified_arena.Arena.freeze` on a well-formed arena, in memory or mapped, keeps it well formed
with the same cells. -/
theorem arena_freeze_wf {α : Type} [Leap.EndStatement.ArenaRecord α] (hArc : ArcGetMutLaw)
    {a a' : verified_arena.Arena α} (hwf : Leap.Refinement.Terms.ArenaWF a)
    (hbound : arenaLen a ≤ Usize.max) (h : verified_arena.Arena.freeze a = Result.ok (true, a')) :
    Leap.Refinement.Terms.ArenaWF a' ∧ arenaLen a' = arenaLen a ∧ arenaCell a' = arenaCell a := by
  unfold verified_arena.Arena.freeze at h
  obtain ⟨isEmp, hisEmp, h1⟩ := bind_eq_ok h
  have hisEmpEq : isEmp = a.tail.val.isEmpty := by
    simp only [alloc.vec.Vec.is_empty] at hisEmp
    exact (Result.ok_injective hisEmp).symm
  subst hisEmpEq
  by_cases he : a.tail.val.isEmpty = true
  · simp only [he, ↓reduceIte] at h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    exact ⟨hwf, rfl, rfl⟩
  have heFalse : a.tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
  simp only [heFalse, Bool.false_eq_true, ↓reduceIte] at h1
  by_cases hpriv : a.private = true
  · simp only [hpriv, ↓reduceIte] at h1
    cases (Prod.mk.inj (Result.ok_injective h1)).1
  simp only [Bool.eq_false_iff.mpr hpriv, Bool.false_eq_true, ↓reduceIte] at h1
  by_cases hlease : a.leases > 0#usize
  · simp only [hlease, ↓reduceIte] at h1
    cases (Prod.mk.inj (Result.ok_injective h1)).1
  simp only [hlease, ↓reduceIte] at h1
  obtain ⟨⟨base0, backEx⟩, hex, h2⟩ := bind_eq_ok h1
  unfold verified_exclusive.arc_exclusive_mut at hex
  obtain ⟨⟨o, back⟩, hgm, hex1⟩ := bind_eq_ok hex
  rcases hArc a.base o back hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
  · obtain ⟨_, hexp, _⟩ := bind_eq_ok hex1
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  obtain ⟨⟨t0, expBack⟩, hexp, hex2⟩ := bind_eq_ok hex1
  simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
  rcases Prod.mk.inj (Result.ok_injective hex2) with ⟨rfl, rfl⟩
  obtain ⟨⟨b1, v1⟩, happ, hret⟩ := bind_eq_ok h2
  have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
  obtain ⟨hl1, hv1, hshape⟩ := base_append_gen (by omega) happ
  have ha' : a' = { base := b1, tail := v1, «private» := false, leases := a.leases } := by
    have := (Prod.mk.inj (Result.ok_injective hret)).2
    rw [← this]
    simp only [hback]
  subst ha'
  have hm := usize_size_eq
  have hlen' : arenaLen { base := b1, tail := v1, «private» := false, leases := a.leases } = arenaLen a := by
    simp only [arenaLen, hl1, hv1, List.length_nil]; omega
  have hlenB : a.base.len.val ≤ Usize.max := by scalar_tac
  -- the arena tail reads nothing below the base length
  have hwrap : ∀ i : Usize, i.val < a.base.len.val →
      a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? = none := by
    intro i hi
    have hiv : i.val ≤ Usize.max := by scalar_tac
    apply List.getElem?_eq_none
    rw [core.num.Usize.wrapping_sub_val_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsub : ∀ i : Usize, a.base.len.val ≤ i.val →
      (core.num.Usize.wrapping_sub i a.base.len).val = i.val - a.base.len.val := fun i hi =>
    Leap.Refinement.Models.uscalar_wrapping_sub_val i a.base.len hi
  -- `try_get` is unchanged at every index
  have key : ∀ idx : Usize, verified_arena.Arena.try_get ArenaRecord.record
      { base := b1, tail := v1, «private» := false, leases := a.leases } idx =
      verified_arena.Arena.try_get ArenaRecord.record a idx := by
    intro idx
    rw [try_get_eq, try_get_eq]
    simp only [hv1, List.getElem?_nil]
    rcases hshape with ⟨hf, hf1, hvals⟩ | ⟨fl, t', hf, hvals, hf1, ht'⟩
    · -- in memory: the values are exactly the base length long
      have hvl : a.base.values.val.length = a.base.len.val := by
        apply Nat.le_antisymm hwf.base.valuesLe
        by_contra hlt
        have hj : a.base.values.val.length < 2 ^ UScalarTy.Usize.numBits := by
          have := usize_max_lt'; omega
        obtain ⟨x, hx⟩ := hwf.cells a.base.values.val.length (by omega)
        have hc := Leap.Refinement.Terms.arenaCell_of_try_get (a := a)
          (i := Usize.ofNatCore _ hj) (o := none) (by
            rw [try_get_eq, Usize.ofNatCore_val_eq hj, List.getElem?_eq_none (Nat.le_refl _),
              hwrap _ (by rw [Usize.ofNatCore_val_eq hj]; omega), get_packed_none _ hf])
        rw [Usize.ofNatCore_val_eq hj, hx] at hc
        cases hc
      rw [hvals, get_packed_none _ hf1]
      by_cases h1 : idx.val < a.base.len.val
      · rw [List.getElem?_append_left (by omega)]
        obtain ⟨x, hx⟩ : ∃ x, a.base.values.val[idx.val]? = some x :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [hx]
      · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (show a.base.values.val.length ≤ idx.val by omega),
          hsub idx (by omega), hvl]
        cases a.tail.val[idx.val - a.base.len.val]? with
        | some y => rfl
        | none => rw [get_packed_none _ hf]
    · -- mapped: no materialized values, the flat tail carries the records up to the length
      obtain ⟨hps, hsl, hst, hv0, -, -, -⟩ := hwf.base.flatOK fl hf
      rw [hvals, hv0, List.getElem?_nil]
      simp only
      by_cases h1 : idx.val < a.base.len.val
      · rw [hwrap idx h1]
        by_cases h2 : idx.val < fl.sealed_len.val
        · exact get_packed_lt_sealed _ hf hf1 h2
        · rw [get_packed_ge_sealed _ hf1 (by simp; omega), get_packed_ge_sealed _ hf (by omega)]
          simp only [ht']
          rw [List.getElem?_append_left (by omega)]
      · rw [hsub idx (by omega), get_packed_ge_sealed _ hf1 (by simp; omega)]
        simp only [ht']
        rw [List.getElem?_append_right (by omega), show idx.val - fl.sealed_len.val - fl.tail.val.length =
          idx.val - a.base.len.val by omega]
        cases hy : a.tail.val[idx.val - a.base.len.val]? with
        | some y => rfl
        | none =>
          rw [get_packed_ge_sealed _ hf (by omega), List.getElem?_eq_none (by omega)]
  have hcell : arenaCell { base := b1, tail := v1, «private» := false, leases := a.leases } = arenaCell a :=
    funext fun i => Leap.Refinement.Terms.arenaCell_congr fun idx _ => key idx
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, ?_⟩, hlen', hcell⟩
  · rw [hcell]; exact hwf.cells i (by omega)
  · rw [hcell]; exact hwf.past i (by omega)
  · rcases hshape with ⟨hf, hf1, hvals⟩ | ⟨fl, t', hf, hvals, hf1, ht'⟩
    · refine ⟨?_, fun fl hfl => by simp [hf1] at hfl⟩
      simp only [hvals, List.length_append, hl1]
      have := hwf.base.valuesLe
      omega
    · obtain ⟨hps, hsl, hst, hv0, hpg, hpages, hchunks⟩ := hwf.base.flatOK fl hf
      have hget : ∀ i : Usize, i.val < fl.sealed_len.val →
          storage.Base.get ArenaRecord.record b1 i = storage.Base.get ArenaRecord.record a.base i := by
        intro i hi
        unfold storage.Base.get
        simp only [hvals, alloc.vec.Vec.deref, Slice.from_val, Leap.Refinement.Models.slice_get_usize_spec,
          bind_ok, hf, hf1, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        rw [get_packed_lt_sealed _ hf hf1 hi]
      refine ⟨show b1.values.val.length ≤ b1.len.val by
        rw [hvals, hl1]; have := hwf.base.valuesLe; omega, fun fl' hfl' => ?_⟩
      rw [hf1] at hfl'
      cases hfl'
      refine ⟨hps, show fl.sealed_len.val ≤ b1.len.val by rw [hl1]; omega,
        show fl.sealed_len.val + t'.val.length = b1.len.val by rw [hl1, ht', List.length_append]; omega,
        by rw [hvals]; exact hv0, hpg, fun pg hpg' => ?_, fun i hi1 hi2 => ?_⟩
      · obtain ⟨hcl, hdec⟩ := hpages pg hpg'
        exact ⟨hcl, fun i hi => by
          have hi' : i.val < fl.prefix_len.val := hi
          obtain ⟨v, hv, hg⟩ := hdec i hi'
          exact ⟨v, hv, by rw [hget i (by omega)]; exact hg⟩⟩
      · obtain ⟨v, hg⟩ := hchunks i hi1 hi2
        exact ⟨v, by rw [hget i hi2]; exact hg⟩

/-- A successful `Arena::truncate` (`verified_arena.rs`) keeps the first `n` cells of an in-memory
arena. -/
theorem arena_truncate_vals {α : Type} (hArc : ArcBaseGetMutLaw) {a a' : verified_arena.Arena α} {n : Usize}
    (hwf : InMemoryArenaWF a) (h : verified_arena.Arena.truncate a n = Result.ok (true, a')) :
    InMemoryArenaWF a' ∧ arenaVals a' = (arenaVals a).take n.val := by
  have hb := hwf.baseLen
  have hbd := hwf.bounded
  unfold verified_arena.Arena.truncate at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok, storage.Base.impl.len] at h
  split at h
  · rename_i hge
    have hge' : a.base.len.val ≤ n.val := by simpa [GE.ge, UScalar.le_equiv] using hge
    have hsub : (n.wrapping_sub a.base.len).val = n.val - a.base.len.val :=
      Leap.Refinement.Models.uscalar_wrapping_sub_val n a.base.len hge'
    simp only [alloc.vec.Vec.truncate, bind_ok] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨⟨hwf.unpacked, hb, ?_⟩, ?_⟩
    · simp only [arenaLen, alloc.vec.Vec.from_val, List.length_take] at hbd ⊢
      omega
    · simp only [arenaVals, alloc.vec.Vec.from_val]
      rw [List.take_append, List.take_of_length_le (l := a.base.values.val) (i := n.val) (by omega), hsub, hb]
  · rename_i hlt
    have hlt' : n.val < a.base.len.val := by simpa [GE.ge, UScalar.le_equiv] using hlt
    split at h
    · cases Result.ok_injective h
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      simp only [alloc.vec.Vec.is_empty] at hb1
      cases Result.ok_injective hb1
      split at h
      · rename_i hemp
        have htail : a.tail.val = [] := List.isEmpty_iff.mp hemp
        split at h
        · cases Result.ok_injective h
        · obtain ⟨⟨base, back⟩, hex, h⟩ := bind_eq_ok h
          obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          simp only [storage.Base.can_rewind, hwf.unpacked] at hb2
          cases Result.ok_injective hb2
          simp only [↓reduceIte] at h
          obtain ⟨base1, ht, h⟩ := bind_eq_ok h
          simp only [storage.Base.truncate, hwf.unpacked, alloc.vec.Vec.truncate, bind_ok, lift,
            core.cmp.impls.OrdUsize.min] at ht
          cases Result.ok_injective ht
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          rw [hback]
          have hmin : (if n < a.base.len then n else a.base.len) = n := by
            simp only [show n < a.base.len from hlt', ↓reduceIte]
          refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
          · simp only [alloc.vec.Vec.from_val, List.length_take]
            rw [hmin]
            omega
          · simp only [arenaLen, htail] at hbd ⊢
            rw [hmin]
            omega
          · simp only [arenaVals, alloc.vec.Vec.from_val, htail, List.append_nil]
      · cases Result.ok_injective h

/-! ### Keys -/

theorem lawfulKey_u32 : LawfulKey core.cmp.EqU32 core.clone.CloneU32 := ⟨lawfulEq_u32, fun _ => rfl⟩

theorem lawfulKey_arcStr :
    LawfulKey (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq) (core.clone.CloneArc Str) :=
  ⟨lawfulEq_arcStr, fun _ => rfl⟩

theorem lawfulKey_nameKey : LawfulKey env.NameKey.Insts.CoreCmpEq env.NameKey.Insts.CoreCloneClone :=
  ⟨lawfulEq_nameKey, fun k => by
    cases k <;> simp [env.NameKey.Insts.CoreCloneClone.clone, lift, alloc.sync.Arc.clone]⟩

/-! ### The environment's checkpoints -/

/-- Two environments with the same lookups: the same declaration map, name map and name interner
states over the same flat bases, and the same name arenas. -/
def EnvAgrees (ev e : env.Environment) : Prop :=
  mapSnap ev.decls = mapSnap e.decls ∧ ev.decls.flat = e.decls.flat ∧
    mapSnap ev.name_map = mapSnap e.name_map ∧ ev.name_map.flat = e.name_map.flat ∧
    mapSnap ev.name_intern = mapSnap e.name_intern ∧ ev.name_intern.flat = e.name_intern.flat ∧
    arenaVals ev.names = arenaVals e.names ∧ arenaVals ev.name_keys = arenaVals e.name_keys

/-- The environments at the open checkpoints of `ev`, outermost first: its maps are journaled with
their states over unchanged flat bases, and their name arenas extend one another up to `ev`'s. -/
def EnvJournaled (ev : env.Environment) (snaps : List env.Environment) : Prop :=
  Journaled ev.decls (snaps.map fun e => mapSnap e.decls) ∧ (∀ e ∈ snaps, e.decls.flat = ev.decls.flat) ∧
    Journaled ev.name_map (snaps.map fun e => mapSnap e.name_map) ∧
    (∀ e ∈ snaps, e.name_map.flat = ev.name_map.flat) ∧
    Journaled ev.name_intern (snaps.map fun e => mapSnap e.name_intern) ∧
    (∀ e ∈ snaps, e.name_intern.flat = ev.name_intern.flat) ∧
    (snaps ++ [ev]).Pairwise NamesPrefix

theorem namesPrefix_congr {e x y : env.Environment} (hx : NamesPrefix e x)
    (hN : arenaVals y.names = arenaVals x.names) (hK : arenaVals y.name_keys = arenaVals x.name_keys) :
    NamesPrefix e y := by
  unfold NamesPrefix at *
  rw [hN, hK]
  exact hx

theorem pairwise_snoc_replace {l : List env.Environment} {x y : env.Environment}
    (h : (l ++ [x]).Pairwise NamesPrefix)
    (hN : arenaVals y.names = arenaVals x.names) (hK : arenaVals y.name_keys = arenaVals x.name_keys) :
    (l ++ [y]).Pairwise NamesPrefix := by
  obtain ⟨hl, -, hlx⟩ := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_singleton _ _, fun z hz w hw => ?_⟩
  rw [List.mem_singleton] at hw
  subst hw
  exact namesPrefix_congr (hlx z hz x (List.mem_singleton_self x)) hN hK

/-- `Environment::begin_transaction` opens a checkpoint at the current environment and returns the
length of its name arena. -/
theorem env_begin_journaled (hArc : ArcGetMutLaw) {ev ev' : env.Environment} {n : Usize}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps) (hwfN : InMemoryArenaWF ev.names)
    (hwfK : InMemoryArenaWF ev.name_keys) (h : env.Environment.begin_transaction ev = Result.ok (.Ok n, ev')) :
    EnvJournaled ev' (snaps ++ [ev]) ∧ EnvAgrees ev' ev ∧ n.val = arenaLen ev.names ∧
      InMemoryArenaWF ev'.names ∧ InMemoryArenaWF ev'.name_keys ∧ ev'.checking_cache = none := by
  sorry

/-- `Environment::commit_transaction` closes the innermost checkpoint and keeps the environment's
lookups. -/
theorem env_commit_journaled (hArc : ArcGetMutLaw) {ev ev' e0 : env.Environment}
    {snaps : List env.Environment} (hj : EnvJournaled ev (snaps ++ [e0]))
    (h : env.Environment.commit_transaction ev = Result.ok ev') :
    EnvJournaled ev' snaps ∧ EnvAgrees ev' ev ∧ ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys ∧
      ev'.checking_cache = ev.checking_cache := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.commit_transaction at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
  obtain ⟨md, hmd, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
  obtain ⟨mn, hmn, h⟩ := bind_eq_ok h
  obtain ⟨mi, hmi, h⟩ := bind_eq_ok h
  have hev := Result.ok_injective h
  have hD : ev'.decls = md := by rw [← hev, hback]
  have hM : ev'.name_map = mn := by rw [← hev, hback1]
  have hI : ev'.name_intern = mi := by rw [← hev]
  have hN : ev'.names = ev.names := by rw [← hev]
  have hK : ev'.name_keys = ev.name_keys := by rw [← hev]
  have hC : ev'.checking_cache = ev.checking_cache := by rw [← hev]
  simp only [List.map_append, List.map_cons, List.map_nil] at hjd hjn hji
  obtain ⟨hjd', hsd, hfd'⟩ := journaled_commit _ _ _ hjd hmd
  obtain ⟨hjn', hsn, hfn'⟩ := journaled_commit _ _ _ hjn hmn
  obtain ⟨hji', hsi, hfi'⟩ := journaled_commit _ _ _ hji hmi
  unfold EnvJournaled EnvAgrees
  rw [hD, hM, hI, hN, hK]
  refine ⟨⟨hjd', fun e he => ?_, hjn', fun e he => ?_, hji', fun e he => ?_, ?_⟩,
    ⟨hsd, hfd', hsn, hfn', hsi, hfi', rfl, rfl⟩, rfl, rfl, hC⟩
  · rw [hfd', hfd e (List.mem_append_left _ he)]
  · rw [hfn', hfn e (List.mem_append_left _ he)]
  · rw [hfi', hfi e (List.mem_append_left _ he)]
  · have hsub : (snaps ++ [ev]).Sublist (snaps ++ [e0] ++ [ev]) :=
      List.Sublist.append_right (List.sublist_append_left _ _) _
    exact pairwise_snoc_replace (hpw.sublist hsub) (by rw [hN]) (by rw [hK])

/-- `Environment::rollback_transaction` to the name-arena length of the innermost checkpoint gives an
environment that agrees with that checkpoint's, and closes it. -/
theorem env_rollback_journaled (hArc : ArcGetMutLaw) {ev ev' e0 : env.Environment} {n : Usize}
    {snaps : List env.Environment} (hj : EnvJournaled ev (snaps ++ [e0])) (hwfN : InMemoryArenaWF ev.names)
    (hwfK : InMemoryArenaWF ev.name_keys) (hn : n.val = (arenaVals e0.names).length)
    (hnk : n.val = (arenaVals e0.name_keys).length)
    (h : env.Environment.rollback_transaction ev n = Result.ok ev') :
    EnvJournaled ev' snaps ∧ EnvAgrees ev' e0 ∧ InMemoryArenaWF ev'.names ∧ InMemoryArenaWF ev'.name_keys ∧
      ev'.checking_cache = none := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.rollback_transaction at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, i1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
  obtain ⟨md, hmd, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i2, i3⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
  obtain ⟨mn, hmn, h⟩ := bind_eq_ok h
  obtain ⟨mi, hmi, h⟩ := bind_eq_ok h
  obtain ⟨⟨b2, a⟩, hfr, h⟩ := bind_eq_ok h
  obtain ⟨_, hb2, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb2] at hfr
  obtain ⟨⟨b3, a1⟩, hfr1, h⟩ := bind_eq_ok h
  obtain ⟨_, hb3, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb3] at hfr1
  obtain ⟨⟨b4, a2⟩, htr, h⟩ := bind_eq_ok h
  obtain ⟨_, hb4, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb4] at htr
  obtain ⟨⟨b5, a3⟩, htr1, h⟩ := bind_eq_ok h
  obtain ⟨_, hb5, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb5] at htr1
  have hev := Result.ok_injective h
  obtain ⟨hwfA, hvA⟩ := arena_freeze_vals hArc hwfN hfr
  obtain ⟨hwfA1, hvA1⟩ := arena_freeze_vals hArc hwfK hfr1
  obtain ⟨hwfA2, hvA2⟩ := arena_truncate_vals hArc.base hwfA htr
  obtain ⟨hwfA3, hvA3⟩ := arena_truncate_vals hArc.base hwfA1 htr1
  have hD : ev'.decls = md := by rw [← hev, hback]
  have hM : ev'.name_map = mn := by rw [← hev, hback1]
  have hI : ev'.name_intern = mi := by rw [← hev]
  have hN : ev'.names = a2 := by rw [← hev]
  have hK : ev'.name_keys = a3 := by rw [← hev]
  have hC : ev'.checking_cache = none := by rw [← hev]
  simp only [List.map_append, List.map_cons, List.map_nil] at hjd hjn hji
  obtain ⟨hjd', hsd, hfd'⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 hjd hmd
  obtain ⟨hjn', hsn, hfn'⟩ := journaled_rollback _ _ _ _ lawfulKey_arcStr hjn hmn
  obtain ⟨hji', hsi, hfi'⟩ := journaled_rollback _ _ _ _ lawfulKey_nameKey hji hmi
  have hp0 : NamesPrefix e0 ev :=
    (List.pairwise_append.mp hpw).2.2 e0 (List.mem_append_right _ (List.mem_singleton_self e0)) ev
      (List.mem_singleton_self ev)
  have hvN : arenaVals a2 = arenaVals e0.names := by
    rw [hvA2, hvA, hn]
    exact (List.prefix_iff_eq_take.mp hp0.1).symm
  have hvK : arenaVals a3 = arenaVals e0.name_keys := by
    rw [hvA3, hvA1, hnk]
    exact (List.prefix_iff_eq_take.mp hp0.2).symm
  have hvN' : arenaVals ev'.names = arenaVals e0.names := by rw [hN, hvN]
  have hvK' : arenaVals ev'.name_keys = arenaVals e0.name_keys := by rw [hK, hvK]
  unfold EnvJournaled EnvAgrees
  rw [hD, hM, hI, hN, hK]
  refine ⟨⟨hjd', fun e he => ?_, hjn', fun e he => ?_, hji', fun e he => ?_, ?_⟩,
    ⟨hsd, ?_, hsn, ?_, hsi, ?_, hvN, hvK⟩, hwfA2, hwfA3, hC⟩
  · rw [hfd', hfd e (List.mem_append_left _ he)]
  · rw [hfn', hfn e (List.mem_append_left _ he)]
  · rw [hfi', hfi e (List.mem_append_left _ he)]
  · have hsub : (snaps ++ [e0]).Sublist (snaps ++ [e0] ++ [ev]) := List.sublist_append_left _ _
    exact pairwise_snoc_replace (hpw.sublist hsub) hvN' hvK'
  · rw [hfd', hfd e0 (List.mem_append_right _ (List.mem_singleton_self e0))]
  · rw [hfn', hfn e0 (List.mem_append_right _ (List.mem_singleton_self e0))]
  · rw [hfi', hfi e0 (List.mem_append_right _ (List.mem_singleton_self e0))]

#print axioms env_begin_journaled
#print axioms env_commit_journaled
#print axioms env_rollback_journaled

/-! ### The environment's writers keep the checkpoints -/

theorem arena_push_vals {α : Type} {a a' : verified_arena.Arena α} {v : α}
    (h : verified_arena.Arena.push a v = Result.ok a') : arenaVals a' = arenaVals a ++ [v] := by
  unfold verified_arena.Arena.push at h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp only [arenaVals, Leap.Refinement.Models.vec_push_val ht, List.append_assoc]

theorem pairwise_snoc_extend {l : List env.Environment} {x y : env.Environment}
    (h : (l ++ [x]).Pairwise NamesPrefix) (hxy : NamesPrefix x y) : (l ++ [y]).Pairwise NamesPrefix := by
  obtain ⟨hl, -, hlx⟩ := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_singleton _ _, fun z hz w hw => ?_⟩
  rw [List.mem_singleton] at hw
  subst hw
  obtain ⟨h1, h2⟩ := hlx z hz x (List.mem_singleton_self x)
  exact ⟨h1.trans hxy.1, h2.trans hxy.2⟩

/-- `Environment::insert` (`env.rs:629-645`) keeps the environments at the open checkpoints. -/
theorem env_insert_journaled {ev ev' : env.Environment} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {snaps : List env.Environment}
    (hj : EnvJournaled ev snaps) (hi : env.Environment.insert ev d = Result.ok (r, ev')) :
    EnvJournaled ev' snaps := by
  sorry

theorem name_map_mut_decls {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = Result.ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
    (back m').decls = ev.decls := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  rfl

/-- Outside any transaction the environment's journal is empty. -/
theorem EnvJournaled.nil {ev : env.Environment} (hd : ev.decls.undo = none) (hn : ev.name_map.undo = none)
    (hi : ev.name_intern.undo = none) : EnvJournaled ev ([] : List _) :=
  ⟨(journaled_none hd).mpr rfl, fun _ h => (by cases h), (journaled_none hn).mpr rfl, fun _ h => (by cases h),
    (journaled_none hi).mpr rfl, fun _ h => (by cases h), List.pairwise_singleton _ _⟩

theorem map_default_undo {K V : Type} {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) : m.undo = none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, -, h1⟩ := bind_eq_ok h
  obtain ⟨_, -, h2⟩ := bind_eq_ok h1
  cases Result.ok_injective h2
  rfl

theorem env_default_undo {ev : env.Environment} (h : env.Environment.Insts.CoreDefaultDefault.default = Result.ok ev) :
    ev.decls.undo = none ∧ ev.name_map.undo = none ∧ ev.name_intern.undo = none := by
  sorry

/-- `Environment::new` (`env.rs:308-315`) has an empty journal. -/
theorem env_new_journaled {ev : env.Environment} (h : env.Environment.new = Result.ok ev) : EnvJournaled ev ([] : List _) := by
  unfold env.Environment.new at h
  obtain ⟨e, he, h1⟩ := bind_eq_ok h
  obtain ⟨a, -, h2⟩ := bind_eq_ok h1
  obtain ⟨a1, -, h3⟩ := bind_eq_ok h2
  obtain ⟨a2, -, h4⟩ := bind_eq_ok h3
  obtain ⟨m, hm, h5⟩ := bind_eq_ok h4
  obtain ⟨⟨m1, back⟩, hnm, h6⟩ := bind_eq_ok h5
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at h6
  obtain ⟨m2, hm2, h7⟩ := bind_eq_ok h6
  cases Result.ok_injective h7
  obtain ⟨hd, hn, hi⟩ := env_default_undo he
  obtain ⟨hm1, hb2⟩ := name_map_mut_eq hnm
  obtain ⟨hmap, -, -, hint⟩ := hb2 m2
  have hdec := name_map_mut_decls hnm m2
  refine EnvJournaled.nil (by rw [hdec]; exact hd) ?_ ?_
  · rw [hmap]
    exact (map_insert_undo_none _ _ _ _ (by rw [hm1]; exact hn) hm2).1
  · rw [hint]
    exact (map_insert_undo_none _ _ _ _ hi hm).1

theorem name_map_mut_cache {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = Result.ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
    (back m').checking_cache = none := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

/-- `Environment::new` has no checking cache. -/
theorem env_new_cache {ev : env.Environment} (h : env.Environment.new = Result.ok ev) : ev.checking_cache = none := by
  unfold env.Environment.new at h
  obtain ⟨e, -, h1⟩ := bind_eq_ok h
  obtain ⟨a, -, h2⟩ := bind_eq_ok h1
  obtain ⟨a1, -, h3⟩ := bind_eq_ok h2
  obtain ⟨a2, -, h4⟩ := bind_eq_ok h3
  obtain ⟨m, -, h5⟩ := bind_eq_ok h4
  obtain ⟨⟨m1, back⟩, hnm, h6⟩ := bind_eq_ok h5
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at h6
  obtain ⟨m2, -, h7⟩ := bind_eq_ok h6
  cases Result.ok_injective h7
  exact name_map_mut_cache hnm m2

/-- An extension of a well-formed in-memory arena extends its cells as a list. -/
theorem arenaVals_prefix_of_extends {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hwa : InMemoryArenaWF a)
    (hwb : InMemoryArenaWF b) (hx : ArenaExtends a b) : arenaVals a <+: arenaVals b := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  split
  · rename_i hi
    obtain ⟨x, hx'⟩ : ∃ x, (arenaVals a)[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
    rw [hx']
    rw [← arenaCell_eq_vals hwa] at hx'
    rw [← arenaCell_eq_vals hwb, hx i x hx']
  · rename_i hi
    exact List.getElem?_eq_none (by omega)

#print axioms env_new_journaled
#print axioms arenaVals_prefix_of_extends

/-- `Environment::intern_name_in` (`env.rs:450-493`) keeps the environments at the open checkpoints: it
fills the interner through its entry and appends to the name arenas and the name map. -/
theorem intern_name_journaled {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) : EnvJournaled ev' snaps := by
  sorry

theorem str_name_journaled {ev ev' : env.Environment} {pre n : U32} {part : Str}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) : EnvJournaled ev' snaps := by
  sorry

theorem num_name_journaled {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) : EnvJournaled ev' snaps := by
  sorry

#print axioms env_insert_journaled
#print axioms intern_name_journaled

/-! ### The declaration paths' other writers -/

theorem EnvJournaled.congr {ev ev' : env.Environment} {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (hd : ev'.decls = ev.decls) (hm : ev'.name_map = ev.name_map) (hi : ev'.name_intern = ev.name_intern)
    (hn : ev'.names = ev.names) (hk : ev'.name_keys = ev.name_keys) : EnvJournaled ev' snaps := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold EnvJournaled
  rw [hd, hm, hi]
  exact ⟨hjd, hfd, hjn, hfn, hji, hfi, pairwise_snoc_replace hpw (by rw [hn]) (by rw [hk])⟩

/-- Writing the declaration map through `Environment::decls_mut` with a step that keeps its journal and
flat base keeps the environment's journal. -/
theorem EnvJournaled.decls_write {ev : env.Environment} {snaps : List env.Environment}
    {m1 m2 : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment} (hj : EnvJournaled ev snaps)
    (hdm : env.Environment.decls_mut ev = Result.ok (m1, back))
    (hw : Journaled m1 (snaps.map fun e => mapSnap e.decls) →
      Journaled m2 (snaps.map fun e => mapSnap e.decls) ∧ m2.flat = m1.flat) :
    EnvJournaled (back m2) snaps := by
  obtain ⟨hm1, hdecls, -, hnames, hmap, hkeys, hint⟩ := decls_mut_back hdm m2
  subst hm1
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  obtain ⟨hjd', hfd'⟩ := hw hjd
  unfold EnvJournaled
  rw [hdecls, hmap, hint]
  exact ⟨hjd', fun e he => (hfd e he).trans hfd'.symm, hjn, hfn, hji, hfi,
    pairwise_snoc_replace hpw (by rw [hnames]) (by rw [hkeys])⟩

/-- `inductive::replace` (`inductive.rs:1928-1930`) keeps the environment's journal. -/
theorem inductive_replace_journaled {inp out : parse.Input} {d : env.Decl} {snaps : List env.Environment}
    (hj : EnvJournaled inp.env snaps) (h : inductive.replace inp d = Result.ok out) : EnvJournaled out.env snaps := by
  sorry

/-- `Environment::replace_view_declaration` (`env.rs:651-656`) keeps the environment's journal. -/
theorem replace_view_declaration_journaled (hArc : ArcGetMutLaw) {ev ev' : env.Environment}
    {d : alloc.sync.Arc env.Decl} {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (h : env.Environment.replace_view_declaration ev d = Result.ok ev') : EnvJournaled ev' snaps := by
  unfold env.Environment.replace_view_declaration at h
  obtain ⟨_, -, h1⟩ := bind_eq_ok h
  obtain ⟨_, -, h2⟩ := bind_eq_ok h1
  obtain ⟨_, -, h3⟩ := bind_eq_ok h2
  obtain ⟨⟨m, back⟩, hex, h4⟩ := bind_eq_ok h3
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
  obtain ⟨d1, hd1, h5⟩ := bind_eq_ok h4
  obtain ⟨m1, hins, h6⟩ := bind_eq_ok h5
  cases Result.ok_injective h6
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  obtain ⟨hjd', hfd'⟩ := journaled_insert _ _ _ _ lawfulKey_u32 hjd hins
  unfold EnvJournaled
  rw [hback]
  exact ⟨hjd', fun e he => (hfd e he).trans hfd'.symm, hjn, hfn, hji, hfi, pairwise_snoc_replace hpw rfl rfl⟩

/-- `inductive::verify_recs`'s removal loop (`inductive.rs:1896-1898`) keeps the declaration map's
journal and flat base. -/
theorem verify_recs_loop1_journaled :
    ∀ (iter : core.slice.iter.Iter U32) (decls : storage.Map U32 (alloc.sync.Arc env.Decl)) out,
      inductive.verify_recs_loop1 iter decls = Result.ok out →
      ∀ snaps : List (MapSnap U32 (alloc.sync.Arc env.Decl)), Journaled decls snaps →
        Journaled out snaps ∧ out.flat = decls.flat := by
  partial_induct inductive.verify_recs_loop1
  intro loop ih iter decls out h snaps hj
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h1
    exact ⟨hj, rfl⟩
  | some n =>
    obtain ⟨⟨b, decls1⟩, hrm, h2⟩ := bind_eq_ok h1
    obtain ⟨hj1, hf1⟩ := journaled_remove _ _ _ _ lawfulKey_u32 hj hrm
    obtain ⟨hj2, hf2⟩ := ih iter1 decls1 out h2 snaps hj1
    exact ⟨hj2, hf2.trans hf1⟩

theorem vec_reserve_eq {α A : Type} {v v' : alloc.vec.Vec α} {n : Usize}
    (h : alloc.vec.Vec.reserve A v n = Result.ok v') : v' = v := by
  unfold alloc.vec.Vec.reserve at h
  obtain ⟨_, -, h1⟩ := bind_eq_ok h
  dsimp only at h1
  split at h1
  · exact (Result.ok_injective h1).symm
  · simp at h1

theorem map_reserve_eq {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : storage.StableHash K}
    {m m' : storage.Map K V} {n : Usize} (h : storage.Map.reserve H E SH m n = Result.ok m') : m' = m := by
  unfold storage.Map.reserve std.collections.hash.map.HashMap.reserve at h
  obtain ⟨hm, h1, h2⟩ := bind_eq_ok h
  obtain ⟨_, -, h3⟩ := bind_eq_ok h1
  dsimp only at h3
  split at h3
  · cases Result.ok_injective h3
    exact (Result.ok_injective h2).symm
  · simp at h3

theorem base_reserve_eq {α : Type} {b b' : storage.Base α} {n : Usize}
    (h : storage.Base.reserve b n = Result.ok b') : b' = b := by
  unfold storage.Base.reserve at h
  split at h
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    cases vec_reserve_eq hv
    exact (Result.ok_injective h1).symm
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    cases vec_reserve_eq hv
    rename_i flat1 hf
    cases Result.ok_injective h1
    rw [← hf]

theorem arena_reserve_eq (hArc : ArcGetMutLaw) {α : Type} {a a' : verified_arena.Arena α} {n : Usize}
    (h : verified_arena.Arena.reserve a n = Result.ok a') : a' = a := by
  unfold verified_arena.Arena.reserve at h
  split at h
  · exact (Result.ok_injective h).symm
  · obtain ⟨b, -, h1⟩ := bind_eq_ok h
    split at h1
    · obtain ⟨b1, -, h2⟩ := bind_eq_ok h1
      obtain ⟨b2, -, h3⟩ := bind_eq_ok h2
      split at h3
      · obtain ⟨v, hv, h4⟩ := bind_eq_ok h3
        cases vec_reserve_eq hv
        exact (Result.ok_injective h4).symm
      · split at h3
        · obtain ⟨⟨b3, back⟩, hex, h4⟩ := bind_eq_ok h3
          obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
          obtain ⟨b4, hb4, h5⟩ := bind_eq_ok h4
          cases base_reserve_eq hb4
          cases Result.ok_injective h5
          rw [hback]
        · exact (Result.ok_injective h3).symm
    · exact (Result.ok_injective h1).symm

/-- `Environment::reserve_for_export` (`env.rs:317-328`) only reserves capacity: it keeps the
environment's journal. -/
theorem reserve_for_export_journaled (hArc : ArcGetMutLaw) {ev ev' : env.Environment} {nodes : Usize}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    {track : Bool} (h : env.Environment.reserve_for_export ev nodes track = Result.ok ev') : EnvJournaled ev' snaps := by
  sorry

#print axioms inductive_replace_journaled
#print axioms replace_view_declaration_journaled
#print axioms verify_recs_loop1_journaled
#print axioms reserve_for_export_journaled

#print axioms str_name_journaled
#print axioms num_name_journaled
#print axioms EnvJournaled.nil
#print axioms EnvJournaled.congr
#print axioms EnvJournaled.decls_write
#print axioms arena_truncate_vals
#print axioms arena_freeze_vals
#print axioms arc_exclusive_mut_ok
#print axioms lawfulKey_nameKey
#print axioms map_default_undo
#print axioms env_default_undo
#print axioms name_map_mut_cache
#print axioms env_new_cache
#print axioms vec_reserve_eq
#print axioms map_reserve_eq
#print axioms base_reserve_eq
#print axioms arena_reserve_eq

end Layered.Check
