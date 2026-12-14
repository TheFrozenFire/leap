import Layered.Nbe.Reads

set_option autoImplicit false

open Kernel

namespace Layered.Nbe

theorem ReadsVal.neutral_shape {R v a head spine} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.Neutral head spine)) : ∃ h args, a = .neutral h args := by
  have hn := reading.isNeutral_of_slot raw
  cases a <;> first | exact ⟨_, _, rfl⟩ | cases hn

theorem ReadsVal.sort_shape {R v a l} (reading : ReadsVal R v a)
    (raw : R.slotVal v = some (.Sort l)) : ∃ u, a = .sort u ∧ R.LvlReads l u := by
  cases reading with
  | sort h hl => rw [raw] at h; cases h; exact ⟨_, rfl, hl⟩
  | neutral h _ _ | nat h _ | str h | lam h _ | pi h _ | lamType h _ _ | unused h =>
    rw [raw] at h; cases h

end Layered.Nbe
