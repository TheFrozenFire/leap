import Proof.Reader.NameRendering
import Proof.Nbe.Contracts
import Proof.Native.FixedLiterals

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Nbe
open Spec Reader
noncomputable section

/-- `Known::new` consults the environment's display-name map using the borrowed string's exact bytes. -/
theorem known_lookup_display (environment : env.Environment) (text : Str) :
    nbe.Known.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call environment text =
      ok (environment.name_map.contents.lookup text) := by
  simp only [nbe.Known.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call,
    lift, alloc.sync.Arc.deref, bind_ok, std.collections.hash.map.HashMap.get]
  rw [Model.search_spec _ _ id ⟨by intro k; rfl, by intro a b; simp [Str.Insts.CoreCmpEq, Str.Insts.CoreCmpPartialEqStr, Str.Insts.CoreCmpPartialEqStr.eq]⟩]
  simp [bind_ok, core.option.OptionShared0T.copied, Model.FiniteMap.lookup]

/-- The Nat constructor fields of the freshly created known-name table are its exact display lookups. -/
theorem known_new_nat_constructors {environment : env.Environment} {known : nbe.Known}
    (run : nbe.Known.new environment = ok known) :
    known.nat_zero = environment.name_map.contents.lookup (toStr "Nat.zero") ∧
      known.nat_succ = environment.name_map.contents.lookup (toStr "Nat.succ") := by
  simp only [nbe.Known.new, known_lookup_display, bind_ok] at run
  cases Result.ok_injective run
  exact ⟨rfl, rfl⟩

/-- Rendering coherence establishes Nat constructor completeness for the actual `Known::new` result. Both fixed lookup strings are escape-free by computation. -/
theorem natConstructorCompleteness_of_rendering {W : World} {environment : env.Environment}
    {known : nbe.Known} (coherent : NamesCoherent environment) (rendered : NamesRendered environment)
    (run : nbe.Known.new environment = ok known) (knownMatches : W.known = known) :
    NatConstructorCompleteness W environment := by
  obtain ⟨zero, succ⟩ := known_new_nat_constructors run
  intro handle info parent params fields declared kind
  have available : (W.decl handle).isSome := by simp [declared]
  constructor
  · rintro ⟨nm, reading, equation⟩
    have structural : nm = Lean.Name.str (.str .anonymous "Nat") "zero" :=
      ofLeanName_injective equation.symm
    subst nm
    have literal : StrReads (toStr "Nat.zero") "Nat.zero" :=
      str_of_string_reads (Native.FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide))
    have found := NamesRendered.lookup_name coherent rendered reading literal (by decide) (by decide)
    exact ⟨by rw [knownMatches, zero]; exact found, available⟩
  · rintro ⟨nm, reading, equation⟩
    have structural : nm = Lean.Name.str (.str .anonymous "Nat") "succ" :=
      ofLeanName_injective equation.symm
    subst nm
    have literal : StrReads (toStr "Nat.succ") "Nat.succ" :=
      str_of_string_reads (Native.FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide))
    have found := NamesRendered.lookup_name coherent rendered reading literal (by decide) (by decide)
    exact ⟨by rw [knownMatches, succ]; exact found, available⟩

/-- Engine creation establishes the world's Nat-constructor completeness from the name arenas' interning and rendering invariants. -/
theorem engine_new_nat_constructors
    {W : World} {terms nodes metadata environment store params unsafe_ partial_ engine}
    (coherent : NamesCoherent environment) (rendered : NamesRendered environment)
    (run : nbe.Engine.new terms nodes metadata environment store params unsafe_ partial_ = ok engine)
    (knownMatches : W.known = engine.known) : NatConstructorCompleteness W engine.env := by
  unfold nbe.Engine.new at run
  iterate 6
    obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨known, knownRun, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  exact natConstructorCompleteness_of_rendering coherent rendered knownRun knownMatches

end
end Kernel.Proof.Nbe
