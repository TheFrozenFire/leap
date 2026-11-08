import Proof.Native.EmbeddedSources
import Proof.Native.PrivateRecordMaps

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

/-- Any successful load of one of the binary's three fixed references has the
complete ordered private-map fold of its actual checked record run. The fold
starts at the generated empty maps and includes every declaration and every
package member, independently of allocation capacity. -/
theorem embedded_private_maps {version : ReferenceVersion} {reference : native.Reference}
    (loaded : native.Reference.load version.source = ok reference) :
    ∃ (input : parse.Input) (packages : List PrivatePackage),
      parse.Input.new FixedData.threads = ok input ∧
      FixedRecordTrace (embeddedSource version).tree.rustLines
        (FixedData.initial input) reference ∧
      (∀ package ∈ packages, PrivatePackage.Valid package) ∧
      privateMapContents reference = packages.foldl PrivatePackage.update
        (Model.FiniteMap.empty, Model.FiniteMap.empty) := by
  obtain ⟨input, hinput, trace⟩ := embedded_records_of_load loaded
  obtain ⟨packages, hv, he⟩ := trace.initial_private_maps
  exact ⟨input, packages, hinput, trace, hv, he⟩

end Kernel.Proof.Native
