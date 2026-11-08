import Proof.Native.Frame
import Proof.Native.Cache
import Proof.Terms.RangeMemo

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The level comparator only grows its level memo. It retains every old key
and records the requested pair, including on a negative structural result. Its
expression memo and dependency worklist are untouched. -/
structure LevelMemoPost (before after : native.Match) (a b : U32) : Prop where
  dependencies : after.dependencies = before.dependencies
  expressions : after.expressions = before.expressions
  retains : ∀ p ∈ cacheKeys before.levels, p ∈ cacheKeys after.levels
  records : (a, b) ∈ cacheKeys after.levels

/-- Every returning level comparison retains the old memo and records its
pair. The result is a memo-graph fact, not an assumption that a freshly
inserted pair already has equal mathematical readings. -/
theorem match_level_memo : ∀ m a b out,
    native.Match.level m a b = ok out → LevelMemoPost m out.2 a b := by
  partial_induct native.Match.level
  intro rec ih m a b out h
  dsimp only at h
  repeat' first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
  | split at h
  | (guard_cursor_bind h
     obtain ⟨value, hr, h⟩ := bind_eq_ok h
     first
     | (have hk := cache_insert_keys Terms.u32_pair_eq_spec hr)
     | (have hm := ih _ _ _ _ hr
        rcases hm with ⟨hdeps, hexpr, hretain, hrecord⟩)
     | skip)
  all_goals first
  | (have hm := ih _ _ _ _ h
     rcases hm with ⟨hdeps, hexpr, hretain, hrecord⟩
     constructor <;> simp_all only <;> grind only)
  | (cases Result.ok_injective h
     constructor <;> simp_all only <;> grind only)

end Kernel.Proof.Native
