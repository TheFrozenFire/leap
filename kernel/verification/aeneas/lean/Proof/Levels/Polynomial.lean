import Proof.Levels.Comparison

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

theorem polyEval_append (φ : U32 → Nat) (xs ys : List Mono) :
    polyEval φ (xs ++ ys) = max (polyEval φ xs) (polyEval φ ys) := by
  induction xs with
  | nil => simp [polyEval]
  | cons x xs ih => simp [polyEval, ih, Nat.max_assoc]

theorem polyEval_member {φ : U32 → Nat} {xs : List Mono} {x : Mono}
    (h : x ∈ xs) : monoEval φ x ≤ polyEval φ xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem polyEval_bound {φ : U32 → Nat} {xs : List Mono} {n : Nat}
    (h : ∀ x ∈ xs, monoEval φ x ≤ n) : polyEval φ xs ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih => exact max_le (h x (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem slice_index {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> simp_all

private theorem vec_index {α : Type} {s : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) s i = ok x) :
    s.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h <;> simp_all

theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

private theorem option_eq (a b : Option U32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 a b =
      ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU32.eq]

/-- A successful key search points to a monomial with the requested parameter. -/
theorem find_key_loop_spec (poly : Slice Mono) (key : Option U32) :
    ∀ i j, verified_universe.find_key_loop poly key i = ok (some j) →
      ∃ m, poly.val[j.val]? = some m ∧ m.1 = key := by
  partial_induct verified_universe.find_key_loop
  intro f ih i j h
  dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, hx, h⟩ := bind_eq_ok h
    simp only [option_eq, bind_ok, decide_eq_true_eq] at h
    change (if k = key then ok (some i) else do
      let next ← i + 1#usize
      f next) = ok (some j) at h
    split at h
    · cases Option.some.inj (Result.ok_injective h)
      exact ⟨_, slice_index hx, by simpa using ‹(k, v).1 = key›⟩
    · obtain ⟨next, _, h⟩ := bind_eq_ok h
      exact ih next j h
  · simp at h

private theorem polyEval_set {φ : U32 → Nat} {xs : List Mono} {i : Nat} {old new : Mono}
    (hi : xs[i]? = some old) (hle : monoEval φ old ≤ monoEval φ new) :
    polyEval φ (xs.set i new) = max (polyEval φ xs) (monoEval φ new) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst x
      simp only [List.set_cons_zero, polyEval]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simp [polyEval, ih hi, Nat.max_left_comm, Nat.max_comm]

/-- Polynomial insertion preserves old monomials or adds the supplied monomial, and takes their semantic maximum. -/
theorem poly_insert_spec {poly : alloc.vec.Vec Mono} {entry : Mono} {out}
    (h : verified_universe.insert poly entry = ok (some (), out)) :
    out.val ≠ [] ∧ (∀ m ∈ out.val, m = entry ∨ m ∈ poly.val) ∧
      ∀ φ, polyEval φ out.val = max (polyEval φ poly.val) (monoEval φ entry) := by
  unfold verified_universe.insert at h
  obtain ⟨found, hf, h⟩ := bind_eq_ok h
  cases found with
  | none =>
    dsimp +zeta +iota +proj +zetaDelta only at h
    split at h
    · simp at h
    · obtain ⟨out', hp, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rw [vec_push_val hp]
      exact ⟨by simp, by simp [or_comm], by simp [polyEval_append, polyEval]⟩
  | some i =>
    obtain ⟨old, hi, hk⟩ := find_key_loop_spec _ _ _ _ hf
    obtain ⟨⟨k, v⟩, hx, h⟩ := bind_eq_ok h
    have hx' := vec_index hx
    have hi : poly.val[i.val]? = some old := by simpa [alloc.vec.Vec.deref] using hi
    have he : old = (k, v) := Option.some.inj (hi.symm.trans hx')
    subst old
    have hk : k = entry.1 := hk
    change (if v < entry.2 then do
      let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Mono) poly i
      ok (some (), back entry)
      else ok (some (), poly)) = ok (some (), out) at h
    split at h
    · simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
      obtain ⟨⟨_, back⟩, hm, h⟩ := bind_eq_ok h
      obtain ⟨x, _, hm⟩ := bind_eq_ok hm
      cases Result.ok_injective hm
      cases Result.ok_injective h
      simp only [alloc.vec.Vec.set_val_eq]
      refine ⟨?_, ?_, ?_⟩
      · have hb := (List.getElem_of_getElem? hi).choose
        intro he
        have := congrArg List.length he
        simp only [List.length_set, List.length_nil] at this
        omega
      · intro m hm
        exact (List.mem_or_eq_of_mem_set hm).symm
      · intro φ
        apply polyEval_set hi
        simp only [monoEval, hk]
        have hv : v.val < entry.2.val := by scalar_tac
        omega
    · cases Result.ok_injective h
      refine ⟨?_, fun _ hm => .inr hm, ?_⟩
      · intro he; simp [he] at hi
      · intro φ
        apply (Nat.max_eq_left ?_).symm
        apply Nat.le_trans _ (polyEval_member (List.mem_of_getElem? hi))
        simp only [monoEval, hk]
        have hv : entry.2.val ≤ v.val := by scalar_tac
        omega

/-- A successful merge computes the maximum of its initial accumulator and the unprocessed suffix. -/
theorem merge_loop_spec (rhs : Slice Mono) :
    ∀ lhs i out, verified_universe.merge_loop rhs lhs i = ok (some (), out) →
      (∀ m ∈ out.val, m ∈ lhs.val ∨ m ∈ rhs.val.drop i.val) ∧
      (lhs.val ≠ [] → out.val ≠ []) ∧
      ∀ φ, polyEval φ out.val = max (polyEval φ lhs.val) (polyEval φ (rhs.val.drop i.val)) := by
  partial_induct verified_universe.merge_loop
  intro f ih lhs i out h
  dsimp only at h
  split at h
  · obtain ⟨m, hm, h⟩ := bind_eq_ok h
    obtain ⟨⟨o, lhs'⟩, hp, h⟩ := bind_eq_ok h
    cases o with
    | none => simp at h
    | some u =>
      cases u
      obtain ⟨next, hn, h⟩ := bind_eq_ok h
      have hs := UScalar.add_equiv i 1#usize
      rw [hn] at hs
      simp only [Result.match.ok] at hs
      have hi := ih lhs' next out h
      have hp' := poly_insert_spec hp
      have hx := slice_index hm
      obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.mp hx
      rw [List.drop_eq_getElem_cons hb, he]
      have hnext : next.val = i.val + 1 := by scalar_tac
      rw [hnext] at hi
      refine ⟨?_, fun _ => hi.2.1 hp'.1, ?_⟩
      · intro x hx
        rcases hi.1 x hx with hx | hx
        · rcases hp'.2.1 x hx with rfl | hx
          · exact .inr List.mem_cons_self
          · exact .inl hx
        · exact .inr (List.mem_cons_of_mem _ hx)
      · intro φ
        rw [hi.2.2 φ, hp'.2.2 φ]
        simp only [polyEval, Nat.max_assoc]
  · cases Result.ok_injective h
    have hb : rhs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hb, polyEval]

/-- Successful increment shifts every unprocessed offset by one and preserves the parameter keys. -/
theorem increment_loop_spec :
    ∀ poly i out, verified_universe.increment_loop poly i = ok (some (), out) →
      out.val.length = poly.val.length ∧
      ∀ j m, poly.val[j]? = some m → ∃ n, out.val[j]? = some n ∧
        n.1 = m.1 ∧ n.2.val = m.2.val + (if i.val ≤ j then 1 else 0) := by
  partial_induct verified_universe.increment_loop
  intro f ih poly i out h
  dsimp only at h
  split at h
  · obtain ⟨⟨key, offset⟩, hx, h⟩ := bind_eq_ok h
    change (do
      let o ← lift (U32.checked_add offset 1#u32)
      match o with
      | some val => do
        let s ← Slice.update poly i (key, val)
        let next ← i + 1#usize
        f s next
      | none => ok (none, poly)) = ok (some (), out) at h
    simp only [lift, bind_ok] at h
    cases hc : U32.checked_add offset 1#u32 with
    | none => simp [hc] at h
    | some val =>
      rw [hc] at h
      obtain ⟨s, hu, h⟩ := bind_eq_ok h
      obtain ⟨next, hn, h⟩ := bind_eq_ok h
      have hx' := slice_index hx
      have hu' : s.val = poly.val.set i.val (key, val) := by
        unfold Slice.update at hu
        rw [hx'] at hu
        cases Result.ok_injective hu
        simp
      have hv : val.val = offset.val + 1 := by
        have hs := UScalar.add_equiv offset 1#u32
        have he : offset + 1#u32 = ok val := by
          unfold U32.checked_add core.num.checked_add_UScalar Option.ofResult at hc
          split at hc <;> simp_all
        rw [he] at hs
        exact hs.2.1
      have hs := UScalar.add_equiv i 1#usize
      rw [hn] at hs
      simp only [Result.match.ok] at hs
      have hnext : next.val = i.val + 1 := hs.2.1
      have hi := ih s next out h
      refine ⟨by simpa [hu'] using hi.1, ?_⟩
      intro j m hm
      by_cases he : i.val = j
      · have hm' : m = (key, offset) := by
          rw [← he] at hm
          exact Option.some.inj (hm.symm.trans hx')
        subst m
        obtain ⟨n, hn, hk, hv'⟩ := hi.2 j (key, val) (by
          rw [hu', ← he]
          exact List.getElem?_set_self (List.getElem_of_getElem? hx').choose)
        refine ⟨n, hn, hk, ?_⟩
        have hlt : ¬ next.val ≤ j := by omega
        have hle : i.val ≤ j := by omega
        simp only [hlt, hle, ↓reduceIte] at hv' ⊢
        omega
      · obtain ⟨n, hn, hk, hv'⟩ := hi.2 j m (by
          rw [hu', List.getElem?_set_ne he]
          exact hm)
        refine ⟨n, hn, hk, ?_⟩
        rw [hnext] at hv'
        have heq : (i.val + 1 ≤ j) ↔ (i.val ≤ j) := by omega
        simpa only [heq] using hv'
  · cases Result.ok_injective h
    have hb : poly.val.length ≤ i.val := by scalar_tac
    refine ⟨rfl, ?_⟩
    intro j m hm
    have hj := (List.getElem_of_getElem? hm).choose
    exact ⟨m, hm, rfl, by simp [show ¬i.val ≤ j by omega]⟩

private theorem shifted_poly {φ : U32 → Nat} {xs ys : List Mono}
    (h : List.Forall₂ (fun a b : Mono => b.1 = a.1 ∧ b.2.val = a.2.val + 1) xs ys)
    (hne : xs ≠ []) : polyEval φ ys = polyEval φ xs + 1 := by
  induction h with
  | nil => contradiction
  | @cons a b xs ys hab htail ih =>
    have hb : monoEval φ b = monoEval φ a + 1 := by simp [monoEval, hab.1, hab.2, Nat.add_assoc]
    cases xs with
    | nil => cases htail; simp [polyEval, hb]
    | cons x xs =>
      have ht := ih (by simp)
      simp only [polyEval, hb, ht]
      omega

/-- The public increment operation preserves nonemptiness and shifts polynomial evaluation by one. -/
theorem increment_spec {poly out : Slice Mono} (hne : poly.val ≠ [])
    (h : verified_universe.increment poly = ok (some (), out)) :
    out.val ≠ [] ∧ (∀ m ∈ out.val, 0 < m.2.val) ∧
      ∀ φ, polyEval φ out.val = polyEval φ poly.val + 1 := by
  have hi := increment_loop_spec poly 0#usize out h
  have hr : List.Forall₂ (fun a b : Mono => b.1 = a.1 ∧ b.2.val = a.2.val + 1)
      poly.val out.val := by
    apply List.forall₂_of_length_eq_of_get hi.1.symm
    intro i h₁ h₂
    obtain ⟨n, hn, hk, hv⟩ := hi.2 i poly.val[i] (List.getElem?_eq_getElem h₁)
    have he : n = out.val[i] := by simpa [List.getElem?_eq_getElem h₂] using hn.symm
    subst n
    exact ⟨hk, by simpa using hv⟩
  refine ⟨?_, ?_, fun φ => shifted_poly hr hne⟩
  · intro he
    have := hr.length_eq
    simp [he] at this
    exact hne this
  · intro m hm
    obtain ⟨a, _, ha⟩ := forall₂_mem_right hr hm
    omega

end Kernel.Proof.Levels
