import Proof.Nbe.NatConstructorNames

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
namespace Kernel.Proof.Native
open Nbe Reader

/-- The known Nat type is selected by the exact display lookup at engine creation. -/
theorem known_new_nat_type {environment : env.Environment} {known : nbe.Known}
    (run : nbe.Known.new environment = ok known) :
    displayLookup environment (toStr "Nat") = ok known.nat := by
  simp only [nbe.Known.new, known_lookup_display, bind_ok] at run
  obtain ⟨_, nat, run⟩ := bind_eq_ok run
  iterate 11
    obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact nat

/-- Exact rendering selects the structural Nat type's own handle in the
known-name table. Engine initialization establishes the supplied table equation. -/
theorem known_nat_type_of_rendering {environment : env.Environment} {known : nbe.Known} {handle}
    (coherent : NamesCoherent environment) (rendered : NamesRendered environment)
    (run : nbe.Known.new environment = ok known)
    (named : CNameReads environment handle ConLeche.natName) : known.nat = some handle := by
  obtain ⟨source, reading, equation⟩ := named
  have structural : source = Lean.Name.str .anonymous "Nat" :=
    ofLeanName_injective equation.symm
  subst source
  have literal : StrReads (toStr "Nat") "Nat" :=
    str_of_string_reads (FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide))
  have found := NamesRendered.lookup_name coherent rendered reading literal (by decide) (by decide)
  exact Result.ok_injective ((known_new_nat_type run).symm.trans found)

end Kernel.Proof.Native
