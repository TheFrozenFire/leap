import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Constructor type checking retains every parser field except terms and checking storage, for either Rust verdict. -/
theorem check_ctor_types_frame {before after params constructors result}
    (h : inductive.check_ctor_types before params constructors = ok (result, after)) :
    after = {before with t := after.t, checks := after.checks} := by
  unfold inductive.check_ctor_types at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨result, checker⟩, _, h⟩ := bind_eq_ok h
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
  cases Result.ok_injective h
  rfl

end Kernel.Proof.Inductive
