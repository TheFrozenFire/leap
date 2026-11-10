import Proof.Native.PackageReading
import Proof.Reader.NameCoherence

open Aeneas Aeneas.Std Result ConLeche
namespace Kernel.Proof.Native

/-- Each successful declaration comparison retains the actual safe declaration
at the matched structural name, independently of its denotation reading. -/
theorem DeclarationCheck.safe_actual {t environment reference root out nm}
    (checked : DeclarationCheck t environment reference root out)
    (reading : Spec.EnvironmentReads t environment image)
    (lookup : Spec.LookupCoherent t environment image)
    (referenceStorage : Spec.ArenaWF reference.input.env.name_keys)
    (referenceName : Spec.CNameReads reference.input.env root nm) :
    ∃ handle raw, Spec.lookupDecl environment handle = ok (some raw) ∧
      Spec.CNameReads environment handle nm ∧ raw.unsafe_ = false ∧ raw.partial = false := by
  obtain ⟨handle, actual, expected, memo, typed, display, displayAt, displayLookup,
    expectedFound, actualFound, _, _, safe, total, sameName, _, _⟩ := checked
  obtain ⟨actualInfo, actualRead⟩ := environment_declaration_readable reading actualFound
  have actualName : Spec.CNameReads environment handle actualInfo.name := by
    rw [← lookup.keys handle actual actualFound]
    exact actualRead.name
  have equality := match_name_reads lookup.nameStorage referenceStorage actualName referenceName sameName
  exact ⟨handle, actual, actualFound, equality ▸ actualName, safe, total⟩

/-- Successful whole-package matching excludes unsafe and partial flags for
every member, including the Boolean constructors returned by native steps. -/
theorem CheckedPackage.safe_named {t environment reference ids image pinned nm handle}
    (checked : CheckedPackage t environment reference ids)
    (reading : Spec.EnvironmentReads t environment image)
    (lookup : Spec.LookupCoherent t environment image)
    (coherent : Reader.NamesCoherent environment)
    (referenceStorage : Spec.ArenaWF reference.input.env.name_keys)
    (member : nm ∈ packageNames reference pinned ids)
    (named : Spec.CNameReads environment handle nm) :
    ∃ raw, Spec.lookupDecl environment handle = ok (some raw) ∧
      raw.unsafe_ = false ∧ raw.partial = false := by
  classical
  obtain ⟨root, rootMember, rootName⟩ := of_decide_eq_true (List.mem_filter.mp member).2
  obtain ⟨out, declaration, _⟩ := checked root rootMember
  obtain ⟨actual, raw, found, actualName, safe, total⟩ :=
    declaration.safe_actual reading lookup referenceStorage rootName
  obtain ⟨source, sourceRead, sourceEq⟩ := actualName
  obtain ⟨target, targetRead, targetEq⟩ := named
  have equal : actual = handle :=
    coherent.namesInjective _ _ _ _ sourceRead targetRead (sourceEq.symm.trans targetEq)
  subst actual
  exact ⟨raw, found, safe, total⟩

end Kernel.Proof.Native
