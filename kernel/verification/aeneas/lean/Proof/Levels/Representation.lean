import Proof.Levels.Arena

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- Universe interning preserves the physical arena invariant. The checked
length and explicit maximum guard bound every successful append. -/
theorem intern_arena_wf {source hints node out} (hw : ArenaWF source)
    (h : verified_level_store.intern source hints node = ok out) : ArenaWF out.2.1 := by
  unfold verified_level_store.intern at h
  obtain ⟨length, hl, h⟩ := bind_eq_ok h
  have hlength := arena_len hl hw.base
  repeat' first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at h
    | split at h
    | (guard_cursor_bind h
       obtain ⟨value, hr, h⟩ := bind_eq_ok h)
  all_goals
    cases Result.ok_injective h
    first
    | exact hw
    | (apply ArenaWF.push hw (by assumption)
       rw [← hlength]
       have hmax : core.num.Usize.MAX.val = Usize.max := by
         simp [core.num.Usize.MAX, Usize.rMax, Usize.max]
       have hne : length ≠ core.num.Usize.MAX := by assumption
       have hle : length.val ≤ Usize.max := by scalar_tac
       have hneq : length.val ≠ Usize.max := by
         intro he
         exact hne (UScalar.eq_of_val_eq (he.trans hmax.symm))
       omega)

end Kernel.Proof.Levels
