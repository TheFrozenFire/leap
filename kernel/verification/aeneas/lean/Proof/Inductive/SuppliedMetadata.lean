import Proof.Inductive.IteratorRemaining

open Aeneas Aeneas.Std Result Proof.Fixpoint Lean.Order

namespace Kernel.Proof.Inductive

set_option maxRecDepth 10000
set_option synthInstance.maxSize 2147483648
set_option maxHeartbeats 2000000

/-- Successful supplied-recursor checking compares constructor names and field counts for every remaining pair of computation rules. -/
theorem verify_rec_loop0_rules_metadata :
    ∀ iter input i v i1 ap ai am an ar ak i2 b b1 identity v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 identity' s s1 out,
      inductive.verify_rec_loop0 iter input i v i1 ap ai am an ar ak i2 b b1 identity v1
        i3 v2 i4 ep ei em en er ek i5 b2 b3 identity' s s1 = ok out →
      out.elim Prod.fst Prod.fst = .Ok () →
      ∀ pair ∈ (iter.fst.slice.val.drop iter.fst.i).zip (iter.snd.slice.val.drop iter.snd.i),
        pair.1.ctor = pair.2.ctor ∧ pair.1.nfields = pair.2.nfields := by
  partial_induct inductive.verify_rec_loop0
  intro rec ih iter input i v i1 ap ai am an ar ak i2 b b1 identity v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 identity' s s1 out h success
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  have remaining := zip_next_remaining _ _ _ _
    (slice_next_remaining env.Rule) (slice_next_remaining env.Rule) _ _ _ hn
  cases item with
  | none => simp [remaining]
  | some pair =>
    rcases pair with ⟨actual, expected⟩
    dsimp only at remaining
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    by_cases ctor : actual.ctor = expected.ctor
    · by_cases fields : actual.nfields = expected.nfields
      · simp [ctor, fields] at h
        have tail := ih next input i v i1 ap ai am an ar ak i2 b b1 identity v1
          i3 v2 i4 ep ei em en er ek i5 b2 b3 identity' s s1 out h success
        rw [remaining]
        intro pair hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨ctor, fields⟩
        · exact tail pair hp
      · simp [ctor, fields] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        cases success
    · simp [ctor] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      cases success

end Kernel.Proof.Inductive
