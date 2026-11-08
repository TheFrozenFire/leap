import JS.Verify
import JS.Verify.Lib

/-!
# `partition`

`partition` calls its predicate on each element and pushes it to `truthy` or `falsy`. The postconditions say that the two results are the filters of the array by the predicate and by its negation, so they are complementary stable subsequences. The loop invariant keeps both results equal to the filters of the prefix `arr.slice(0, i)`; its step is proved here with `filterI_extract_succ`.
-/

namespace EsToolkit

verify_ts "../estoolkit/partition.ts"

open JS.Shallow

theorem partition.loop_1.preserved := by
  simp only [SM.ForStep, partition.loop_1.cond, partition.loop_1.body, partition.loop_1.measure,
    partition.loop_1.frame, partition.loop_1.invariant, partition.loop_1.update] at *
  ts_exec []
  all_goals
    have hi0 : 0 ≤ s.i := ‹_›
    have hidx : s.i.toNat < s.arr.size := by omega
    have ht : s.truthy = filterI (s.arr.extract 0 s.i.toNat) _ := ‹_›
    have hf : s.falsy = filterI (s.arr.extract 0 s.i.toNat) _ := ‹_›
    rw [show (s.i + 1).toNat = s.i.toNat + 1 by omega, filterI_extract_succ _ _ hidx, filterI_extract_succ _ _ hidx,
      ← ht, ← hf, ← Number.ofInt_eq_ofNat_toNat hi0]
    simp_all
    all_goals omega

end EsToolkit
