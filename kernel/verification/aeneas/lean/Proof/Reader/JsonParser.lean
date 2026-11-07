import Proof.Reader.JsonAccessors
import Proof.Fixpoint
import Kernel.Funs
import Aeneas.Std.Scalar.EqOrd


open Aeneas Aeneas.Std Result WP Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

/-- A successful whitespace scan advances through exactly JSON whitespace and stops at the first other byte. -/
theorem json_whitespace_result (bytes : Slice U8) :
    ∀ start stop, json.skip_whitespace_loop bytes start = ok stop →
      start.val ≤ bytes.val.length →
      start.val ≤ stop.val ∧ stop.val ≤ bytes.val.length ∧
        (∀ i b, start.val ≤ i → i < stop.val → bytes.val[i]? = some b →
          b = 32#u8 ∨ b = 9#u8 ∨ b = 10#u8 ∨ b = 13#u8) ∧
        (∀ b, bytes.val[stop.val]? = some b →
          b ≠ 32#u8 ∧ b ≠ 9#u8 ∧ b ≠ 10#u8 ∧ b ≠ 13#u8) := by
  partial_induct json.skip_whitespace_loop
  intro f ih start stop h hb
  dsimp only at h
  simp only [core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, bind_ok] at h
  cases hx : bytes.val[start.val]? with
  | none =>
    simp only [hx, bind_ok, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
    subst stop
    exact ⟨Nat.le_refl _, hb, by omega, by simp [hx]⟩
  | some b =>
    simp only [hx] at h
    split at h
    all_goals simp only [bind_ok, ↓reduceIte, Bool.false_eq_true] at h
    any_goals
      obtain ⟨next, hn, h⟩ := bind_eq_ok h
      have hadd := UScalar.add_equiv start 1#usize
      rw [hn] at hadd
      simp only [Result.match.ok] at hadd
      have hi : start.val < bytes.val.length := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨hleft, hright, hscan, hend⟩ := ih next stop h (by scalar_tac)
      refine ⟨by scalar_tac, hright, ?_, hend⟩
      intro i x hstart hstop he
      by_cases hi : i = start.val
      · cases Option.some.inj (he.symm.trans (hi ▸ hx))
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
      · exact hscan i x (by scalar_tac) hstop he
    · have he : start = stop := Result.ok_injective h
      subst stop
      refine ⟨Nat.le_refl _, hb, by omega, ?_⟩
      intro x he
      have heq : x = b := Option.some.inj (he.symm.trans hx)
      subst x
      exact ⟨by assumption, by assumption, by assumption, by assumption⟩

/-- On an NDJSON line, the consumed byte interval of the generated whitespace scanner satisfies the declarative whitespace grammar. -/
theorem json_whitespace_lexical {bytes : Slice U8} {start stop : Usize}
    (h : json.skip_whitespace bytes start = ok stop)
    (hb : start.val ≤ bytes.val.length) (hn : 10#u8 ∉ bytes.val) :
    start.val ≤ stop.val ∧ stop.val ≤ bytes.val.length ∧
      JsonSpace ((bytes.val.slice start.val stop.val).map (fun b => Char.ofNat b.val)) := by
  obtain ⟨hl, hr, hs, _⟩ := json_whitespace_result bytes start stop h hb
  refine ⟨hl, hr, ?_⟩
  intro c hc
  obtain ⟨b, hbmem, rfl⟩ := List.mem_map.mp hc
  simp only [List.slice] at hbmem
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hbmem
  have hlen : i < (bytes.val.drop start.val).length := by
    have hi' : i < min (stop.val - start.val) (bytes.val.length - start.val) := by simpa using hi
    simp only [List.length_drop]
    omega
  have hi' : start.val + i < bytes.val.length := by
    simp only [List.length_drop] at hlen
    omega
  have he' : bytes.val[start.val + i]? = some b := by
    rw [List.getElem_take] at he
    rw [List.getElem_drop] at he
    exact List.getElem?_eq_some_iff.mpr ⟨hi', he⟩
  have hstop : start.val + i < stop.val := by
    have hi' : i < min (stop.val - start.val) (bytes.val.length - start.val) := by simpa using hi
    omega
  rcases hs _ b (by omega) hstop he' with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact (hn (List.mem_of_getElem? he')).elim
  · exact Or.inr (Or.inr rfl)

end

end Kernel.Proof.Reader
