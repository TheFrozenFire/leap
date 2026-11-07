import Proof.Levels.Invariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

abbrev Mono := Option U32 × U32

/-- A monomial comparison valid for every natural assignment of its parameter keys. -/
def Dominates (a b : Mono) : Prop :=
  a.2.val ≤ b.2.val ∧ (a.1 = none ∨ a.1 = b.1)

instance (a b : Mono) : Decidable (Dominates a b) := by unfold Dominates; infer_instance

@[simp] theorem monomial_le_spec (ak : Option U32) (a : U32) (bk : Option U32) (b : U32) :
    verified_level.monomial_le ak a bk b = ok (decide (Dominates (ak, a) (bk, b))) := by
  cases ak <;> cases bk <;>
    simp [verified_level.monomial_le, Dominates, core.option.Option.is_none,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU32.eq] <;>
    split <;> simp_all

private theorem vec_index {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h <;> simp_all

private theorem drop_of_get {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi, hx]

/-- A returning dominator search decides exactly whether a sufficient monomial is present in its suffix. -/
theorem has_dominator_spec (key : Option U32) (offset : U32) (rhs : alloc.vec.Vec Mono) :
    ∀ start out, start.val ≤ rhs.val.length →
      verified_level.has_dominator key offset rhs start = ok out →
      out = (rhs.val.drop start.val).any (fun b => decide (Dominates (key, offset) b)) := by
  partial_induct verified_level.has_dominator
  intro f ih start out hbound h
  dsimp only at h
  split at h
  · next heq =>
    cases Result.ok_injective h
    have heq' : start.val = rhs.val.length := by simpa using congrArg UScalar.val heq
    simp [heq']
  · obtain ⟨⟨other, value⟩, hx, h⟩ := bind_eq_ok h
    have hx' := vec_index hx
    change (do let b ← verified_level.monomial_le key offset other value
               if b then ok true else do
                 let next ← start + 1#usize
                 f next) = ok out at h
    simp only [monomial_le_spec, bind_ok] at h
    rw [drop_of_get hx']
    split at h
    · cases Result.ok_injective h
      simp_all
    · obtain ⟨next, hn, h⟩ := bind_eq_ok h
      have hs := UScalar.add_equiv start 1#usize
      rw [hn] at hs
      simp only [Result.match.ok] at hs
      have hnext : next.val ≤ rhs.val.length := by
        have := (List.getElem_of_getElem? hx').choose
        scalar_tac
      have hi := ih next out hnext h
      simp_all

/-- A returning polynomial comparison decides pointwise domination of every remaining monomial. -/
theorem polynomial_le_spec (lhs rhs : alloc.vec.Vec Mono) :
    ∀ start out, start.val ≤ lhs.val.length →
      verified_level.polynomial_le lhs rhs start = ok out →
      out = (lhs.val.drop start.val).all
        (fun a => rhs.val.any (fun b => decide (Dominates a b))) := by
  partial_induct verified_level.polynomial_le
  intro f ih start out hbound h
  dsimp only at h
  split at h
  · next heq =>
    cases Result.ok_injective h
    have heq' : start.val = lhs.val.length := by simpa using congrArg UScalar.val heq
    simp [heq']
  · obtain ⟨⟨key, value⟩, hx, h⟩ := bind_eq_ok h
    have hx' := vec_index hx
    change (do let head ← verified_level.has_dominator key value rhs 0#usize
               if head then do
                 let next ← start + 1#usize
                 f next
               else ok false) = ok out at h
    obtain ⟨head, hh, h⟩ := bind_eq_ok h
    have hhead := has_dominator_spec key value rhs 0#usize head (by simp) hh
    simp at hhead
    rw [drop_of_get hx']
    cases head
    · cases Result.ok_injective h
      simp_all
    · obtain ⟨next, hn, h⟩ := bind_eq_ok h
      have hs := UScalar.add_equiv start 1#usize
      rw [hn] at hs
      simp only [Result.match.ok] at hs
      have hnext : next.val ≤ lhs.val.length := by
        have := (List.getElem_of_getElem? hx').choose
        scalar_tac
      have hi := ih next out hnext h
      simp_all

/-- Natural evaluation of a normalized monomial. -/
def monoEval (φ : U32 → Nat) (m : Mono) : Nat :=
  (match m.1 with | none => 0 | some p => φ p) + m.2.val

@[simp] theorem monoEval_zero (m : Mono) : monoEval (fun _ => 0) m = m.2.val := by
  obtain ⟨k, v⟩ := m
  cases k <;> simp [monoEval]

/-- Natural evaluation of a finite maximum of monomials. -/
def polyEval (φ : U32 → Nat) : List Mono → Nat
  | [] => 0
  | m :: ms => max (monoEval φ m) (polyEval φ ms)

theorem Dominates.sound {a b : Mono} (h : Dominates a b) (φ : U32 → Nat) :
    monoEval φ a ≤ monoEval φ b := by
  obtain ⟨hle, he⟩ := h
  rcases he with he | he
  · simp only [monoEval, he]
    cases b.1 <;> simp_all; omega
  · simp only [monoEval, he]
    omega

private theorem mono_le_poly {φ m ms} (h : m ∈ ms) : monoEval φ m ≤ polyEval φ ms := by
  induction ms with
  | nil => simp at h
  | cons a ms ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

/-- The generated polynomial comparator is sound at every natural valuation. -/
theorem polynomial_le_sound {lhs rhs : alloc.vec.Vec Mono}
    (h : verified_level.polynomial_le lhs rhs 0#usize = ok true) :
    ∀ φ, polyEval φ lhs.val ≤ polyEval φ rhs.val := by
  have hh := polynomial_le_spec lhs rhs 0#usize true (by simp) h
  have hall := hh.symm
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hall
  simp at hall
  intro φ
  have aux : ∀ ms : List Mono,
      (∀ a ∈ ms, ∃ b ∈ rhs.val, Dominates a b) → polyEval φ ms ≤ polyEval φ rhs.val := by
    intro ms
    induction ms with
    | nil => simp [polyEval]
    | cons a ms ih =>
      intro hall
      obtain ⟨b, hb, hab⟩ := hall a (by simp)
      have ha := hab.sound φ |>.trans (mono_le_poly hb)
      have ht := ih (fun a ha => hall a (by simp [ha]))
      exact max_le ha ht
  exact aux lhs.val (by simpa [eq_comm] using hall)

private theorem poly_lt {φ : U32 → Nat} {ms : List Mono} {n : Nat}
    (hn : 0 < n) (h : ∀ m ∈ ms, monoEval φ m < n) : polyEval φ ms < n := by
  induction ms with
  | nil => exact hn
  | cons m ms ih =>
    exact max_lt (h m (by simp)) (ih (fun m hm => h m (by simp [hm])))

/-- Failure to dominate one monomial has a natural countervaluation when the right polynomial is nonempty. -/
theorem not_dominated_witness (a : Mono) (rhs : List Mono) (hne : rhs ≠ [])
    (h : ∀ b ∈ rhs, ¬ Dominates a b) :
    ∃ φ : U32 → Nat, polyEval φ rhs < monoEval φ a := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have off_bound : ∀ b ∈ first :: rest, b.2.val ≤ polyEval (fun _ => 0) (first :: rest) := by
    intro b hb
    have hh := mono_le_poly (φ := fun _ => 0) hb
    simpa only [monoEval_zero] using hh
  cases a with
  | mk key off =>
    cases key with
    | none =>
      refine ⟨fun _ => 0, poly_lt ?_ ?_⟩
      · have hh := h first (by simp)
        simp only [Dominates, true_or, and_true, not_le] at hh
        simpa [monoEval] using Nat.lt_of_le_of_lt (Nat.zero_le _) hh
      · intro b hb
        have hh := h b hb
        simp only [Dominates, true_or, and_true, not_le] at hh
        simpa only [monoEval_zero] using hh
    | some p =>
      let m := polyEval (fun _ => 0) (first :: rest)
      let φ : U32 → Nat := fun q => if q = p then m + 1 else 0
      refine ⟨φ, poly_lt ?_ ?_⟩
      · simp [monoEval, φ]
      · intro b hb
        obtain ⟨key, value⟩ := b
        cases key with
        | none =>
          have hh := off_bound (none, value) hb
          simp only at hh
          simp only [monoEval, φ, ↓reduceIte]
          change 0 + value.val < m + 1 + off.val
          omega
        | some q =>
          by_cases hpq : q = p
          · subst q
            have hh := h (some p, value) hb
            simp only [Dominates, or_true,
              and_true, not_le] at hh
            simp only [monoEval, φ, ↓reduceIte]
            omega
          · have hh := off_bound (some q, value) hb
            simp only at hh
            simp only [monoEval, φ, ite_eq_right hpq, ↓reduceIte]
            change 0 + value.val < m + 1 + off.val
            omega

/-- For a nonempty right polynomial, the generated comparator's returning verdict is semantically complete as promised by the Rust specification. -/
theorem polynomial_le_complete {lhs rhs : alloc.vec.Vec Mono} {answer : Bool}
    (hne : rhs.val ≠ [])
    (h : verified_level.polynomial_le lhs rhs 0#usize = ok answer) :
    answer = true ↔ ∀ φ, polyEval φ lhs.val ≤ polyEval φ rhs.val := by
  constructor
  · intro ha
    subst answer
    exact polynomial_le_sound h
  · intro hsem
    have hs := polynomial_le_spec lhs rhs 0#usize answer (by simp) h
    by_contra ha
    have hnot : ¬ lhs.val.all (fun a => rhs.val.any (fun b => decide (Dominates a b))) = true := by
      intro ht
      exact ha (hs.trans ht)
    have hex : ∃ a ∈ lhs.val, ∀ b ∈ rhs.val, ¬ Dominates a b := by
      simp only [List.all_eq_true, not_forall] at hnot
      obtain ⟨a, hamem, hbad⟩ := hnot
      refine ⟨a, hamem, ?_⟩
      intro b hb hd
      apply hbad
      exact List.any_eq_true.mpr ⟨b, hb, by simpa using hd⟩
    obtain ⟨a, ha, hbad⟩ := hex
    obtain ⟨φ, hφ⟩ := not_dominated_witness a rhs.val hne hbad
    have hmono := mono_le_poly (φ := φ) ha
    have hh := hsem φ
    omega

end Kernel.Proof.Levels
