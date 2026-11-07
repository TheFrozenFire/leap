import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Validation of every reserved declaration changes only term storage, for either Rust verdict. -/
theorem validate_all_loop_frame :
    ∀ iter before result after,
      inductive.validate_all_loop iter before = ok (result, after) →
      after = {before with t := after.t} := by
  partial_induct inductive.validate_all_loop
  intro rec ih iter before result after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    rfl
  | some declarationName =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨found, _, h⟩ := bind_eq_ok h
    cases found with
    | Err error =>
      cases Result.ok_injective h
      rfl
    | Ok declaration =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨verdict, terms⟩, _, h⟩ := bind_eq_ok h
      cases verdict with
      | Err error =>
        cases Result.ok_injective h
        rfl
      | Ok value =>
        simpa using ih next {before with t := terms} result after h

/-- Public reserved-name validation retains the complete installed declaration environment and parser state outside term storage. -/
theorem validate_all_frame {before after used result}
    (h : inductive.validate_all before used = ok (result, after)) :
    after = {before with t := after.t} := by
  unfold inductive.validate_all at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact validate_all_loop_frame iter before result after h

end Kernel.Proof.Inductive
