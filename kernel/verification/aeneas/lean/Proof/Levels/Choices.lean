import Proof.Levels.Polynomial
import Proof.Levels.Valuation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

private theorem slice_index {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> simp_all

private theorem suffix_get {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi, hx]

/-- Generated branch lookup implements first-match choice selection. -/
theorem choice_lookup_spec (cs : Slice (U32 × Bool)) (p : U32) :
    ∀ i out, verified_universe.lookup cs p i = ok out →
      out = decision (cs.val.drop i.val) p := by
  partial_induct verified_universe.lookup
  intro f ih i out h
  dsimp only at h
  split at h
  · next he =>
    cases Result.ok_injective h
    have he' : i.val = cs.val.length := by simpa using congrArg UScalar.val he
    simp [he', decision]
  · obtain ⟨⟨q, b⟩, hx, h⟩ := bind_eq_ok h
    change (if q = p then ok (some b) else do
      let next ← i + 1#usize
      f next) = ok out at h
    rw [suffix_get (slice_index hx), decision]
    split at h
    · cases Result.ok_injective h; simp_all
    · obtain ⟨next, hn, h⟩ := bind_eq_ok h
      have hs := UScalar.add_equiv i 1#usize
      rw [hn] at hs
      simp only [Result.match.ok] at hs
      have hi := ih next out h
      simp [hs.2.1, *]

/-- The generated copy loop appends precisely the remaining choice suffix. -/
theorem extend_loop_spec (cs : Slice (U32 × Bool)) :
    ∀ acc i out, verified_universe.extend_loop cs acc i = ok out →
      out.val = acc.val ++ cs.val.drop i.val := by
  partial_induct verified_universe.extend_loop
  intro f ih acc i out h
  dsimp only at h
  split at h
  · obtain ⟨p, hp, h⟩ := bind_eq_ok h
    obtain ⟨acc', ha, h⟩ := bind_eq_ok h
    obtain ⟨next, hn, h⟩ := bind_eq_ok h
    have hs := UScalar.add_equiv i 1#usize
    rw [hn] at hs
    simp only [Result.match.ok] at hs
    rw [ih acc' next out h, vec_push_val ha, suffix_get (slice_index hp), hs.2.1]
    simp [List.append_assoc]
  · cases Result.ok_injective h
    have hb : cs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hb]

/-- A successful branch extension appends exactly one zero/positive decision. -/
theorem extend_spec {cs p bit out}
    (h : verified_universe.extend cs p bit = ok (some out)) :
    out.val = cs.val ++ [(p, bit)] := by
  unfold verified_universe.extend at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨acc, ha, h⟩ := bind_eq_ok h
    obtain ⟨out', ho, h⟩ := bind_eq_ok h
    cases Option.some.inj (Result.ok_injective h)
    rw [vec_push_val ho, extend_loop_spec cs _ _ _ ha]
    simp

private def ClassifyPost (xs : List Mono) (v : Option U32) : Sum Unit (Option U32) → Prop
  | .inl _ => ∃ m ∈ xs, 0 < m.2.val
  | .inr w => (∀ m ∈ xs, m.2.val = 0) ∧
      (w = none → v = none ∧ ∀ m ∈ xs, m.1 = none) ∧
      ∀ n, w = some n → v = some n ∨ (some n, 0#u32) ∈ xs

private theorem classify_cons (xs : List Mono) (v key : Option U32) (out : Sum Unit (Option U32))
    (h : ClassifyPost xs (if key.isSome then key else v) out) :
    ClassifyPost ((key, 0#u32) :: xs) v out := by
  cases out with
  | inl u => obtain ⟨m, hm, hp⟩ := h; exact ⟨m, List.mem_cons_of_mem _ hm, hp⟩
  | inr w =>
    cases key <;> simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, ClassifyPost] at h ⊢
    all_goals simp only [List.mem_cons, forall_eq_or_imp]; grind

private theorem classify_loop_spec (poly : Slice Mono) :
    ∀ v i out, verified_universe.classify_loop poly v i = ok out →
      ClassifyPost (poly.val.drop i.val) v out := by
  partial_induct verified_universe.classify_loop
  intro f ih v i out h
  dsimp only at h
  split at h
  · obtain ⟨⟨key, offset⟩, hx, h⟩ := bind_eq_ok h
    change (if offset > 0#u32 then ok (Sum.inl ()) else do
      let w ← if core.option.Option.is_some key then ok key else ok v
      let next ← i + 1#usize
      f w next) = ok out at h
    rw [suffix_get (slice_index hx)]
    split at h
    · cases Result.ok_injective h
      exact ⟨(key, offset), List.mem_cons_self, by scalar_tac⟩
    · have hz : offset = 0#u32 := by scalar_tac
      subst offset
      cases key <;> simp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true, bind_ok, ↓reduceIte] at h
      all_goals
        obtain ⟨next, hn, h⟩ := bind_eq_ok h
        have hs := UScalar.add_equiv i 1#usize
        rw [hn] at hs
        simp only [Result.match.ok] at hs
        have hi := ih _ next out h
        rw [hs.2.1] at hi
        apply classify_cons
        simpa [Option.isSome] using hi
  · cases Result.ok_injective h
    have hb : poly.val.length ≤ i.val := by scalar_tac
    simp [ClassifyPost, List.drop_eq_nil_iff.mpr hb]

/-- Classification provides either universal positivity, universal zero, or an unshifted variable monomial. -/
theorem classify_spec {poly : Slice Mono} {out}
    (h : verified_universe.classify poly = ok out) :
    match out with
    | .Positive => ∀ φ, 0 < polyEval φ poly.val
    | .Zero => ∀ φ, polyEval φ poly.val = 0
    | .Variable n => (some n, 0#u32) ∈ poly.val := by
  unfold verified_universe.classify at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hp := classify_loop_spec poly none 0#usize r hr
  change ClassifyPost poly.val none r at hp
  cases r with
  | inl u =>
    cases Result.ok_injective h
    obtain ⟨m, hm, hv⟩ := hp
    intro φ
    have hb := polyEval_member (φ := φ) hm
    have ho : m.2.val ≤ monoEval φ m := by
      unfold monoEval; omega
    omega
  | inr v =>
    cases v with
    | none =>
      cases Result.ok_injective h
      intro φ
      apply Nat.eq_zero_of_le_zero
      apply polyEval_bound
      intro m hm
      simp [monoEval, (hp.2.1 rfl).2 m hm, hp.1 m hm]
    | some n =>
      cases Result.ok_injective h
      exact (hp.2.2 n rfl).resolve_left (by simp)

end Kernel.Proof.Levels
