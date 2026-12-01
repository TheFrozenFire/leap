import Layered.Check.QuoteInv

/-!
# Type Formers of an Inductive Block (`inductive.rs`: `check_type_formers`)

`Checker::ensure_sort` reduces a type to weak head normal form and reads a sort off it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

include hF in
/-- `Checker::ensure_sort` (`check.rs:340-351`): the weak head normal form of `e` is a sort node, and
either `e` itself or a certified reduct of it. -/
theorem ensure_sort_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < arenaLen ck.en.t.scope.nodes) (h : check.Checker.ensure_sort ck e = ok (.Ok l, ck')) :
    ∃ G' w, QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      arenaCell ck'.en.t.scope.nodes w.val = some (.«Sort» l) ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) := by
  unfold check.Checker.ensure_sort at h
  obtain ⟨⟨r0, ck1⟩, hw, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective h)).1
    cases this
  | Ok w =>
    obtain ⟨G1, hq, hck, hlt, hc⟩ := checker_whnf_ok hF hinv ho he hw
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    simp only [lift] at hi
    cases Result.ok_injective hi
    have hcell := arena_index_cell hq.outer.store.terms.nodesWF hn
    rw [cast_usize_val] at hcell
    cases n with
    | «Sort» l0 =>
      obtain ⟨hl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hl
      exact ⟨G1, w, hq, hck, hcell, hc⟩
    | _ =>
      all_goals
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := (Prod.mk.inj (Result.ok_injective h)).1
        cases this

#print axioms ensure_sort_ok

end Layered.Check
