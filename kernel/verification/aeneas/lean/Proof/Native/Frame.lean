import Proof.Native.Matching
import Proof.Reader.FastCursor

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The immutable inputs of a matcher, independently of its dependency worklist
and its expression and universe memo sets. -/
def MatchFrame (before after : native.Match) : Prop :=
  after.actual = before.actual ∧ after.env = before.env ∧
    after.reference = before.reference ∧ after.params = before.params ∧
    after.reference_params = before.reference_params

theorem MatchFrame.refl (m : native.Match) : MatchFrame m m := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem MatchFrame.trans {a b c : native.Match} (h : MatchFrame a b) (h' : MatchFrame b c) :
    MatchFrame a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1,
    h'.2.2.2.1.trans h.2.2.2.1, h'.2.2.2.2.trans h.2.2.2.2⟩

/-- Every returning level comparison preserves the matcher inputs, including
on a cached pair and on a failed structural comparison. -/
theorem match_level_frame : ∀ m a b out,
    native.Match.level m a b = ok out → MatchFrame m out.2 := by
  partial_induct native.Match.level
  intro rec ih m a b out h
  dsimp only at h
  repeat' first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
  | split at h
  | (guard_cursor_bind h
     obtain ⟨value, hr, h⟩ := bind_eq_ok h
     try
       have hf := ih _ _ _ _ hr
       rcases hf with ⟨ha, he, href, hp, hq⟩)
  all_goals first
  | (have hf := ih _ _ _ _ h
     rcases hf with ⟨ha', he', href', hp', hq'⟩
     simp_all [MatchFrame])
  | (cases Result.ok_injective h
     simp_all [MatchFrame])

/-- Comparing a constant's universe arguments preserves all matcher inputs. -/
theorem match_expr_loop_frame (actual expected a us b vs s s1 s2 s3 t e t1 e1 im im1 im2 i nz
    v v1 v2 s4 v3 o v4 b1 hm hm1) : ∀ iter m out
    (hcall : native.Match.expr_loop iter m actual expected a us b vs s s1 s2 s3 t e t1 e1 im im1 im2
      i nz v v1 v2 s4 v3 o v4 b1 hm hm1 = ok out), MatchFrame m (out.elim id id) := by
  partial_induct native.Match.expr_loop
  intro rec ih iter m out h
  dsimp only at h
  repeat' first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
  | split at h
  | (guard_cursor_bind h
     obtain ⟨value, hr, h⟩ := bind_eq_ok h
     first
     | (have hf := match_level_frame _ _ _ _ hr
        rcases hf with ⟨ha, he, href, hp, hq⟩)
     | skip)
  all_goals first
  | (have hf := ih _ _ _ h
     rcases hf with ⟨ha', he', href', hp', hq'⟩
     simp_all [MatchFrame])
  | (cases Result.ok_injective h
     simp_all [MatchFrame])


end Kernel.Proof.Native
