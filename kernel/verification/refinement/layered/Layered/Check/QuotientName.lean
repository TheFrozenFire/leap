import Layered.Session.Spelling

/-! The canonical Quot display of a session name resolves to its occupied slot. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Terms Layered.Terms
open Layered.Session

namespace Layered.Check

theorem name_quot_of_display {ev : env.Environment} (keys : NameKeysOK ev) {n : U32}
    (cell : arenaCell ev.names n.val = some (toStr "Quot")) :
    env.Environment.name ev (toStr "Quot") = Result.ok (n, ev) := by
  have fixed : `Quot ∈ fixedSpellings := by decide
  obtain ⟨plain, nonempty⟩ := fixed_plain _ fixed
  have bytes : bv (toStr "Quot") = joinBytes `Quot := by
    unfold bv
    rw [toStr_ascii (s := "Quot") (lit_fits _ (by decide)) (fun ch hc => (plain.2.2 ch hc).1)]
    rfl
  have key := display_denotes keys.tables plain nonempty cell bytes
  have hit := keys.spelling _ fixed n _ key cell
  unfold env.Environment.name
  simp only [lift, bind_ok]
  change (do let answer ← nameGet ev (toStr "Quot")
             match answer with
             | none => _
             | some n => Result.ok (n, ev)) = _
  simp only [hit, bind_tc_ok]

end Layered.Check
