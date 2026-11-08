import Proof.Native.FixedSources.V4_29_1Checks
import Proof.Native.FixedSources.V4_34_1Checks
import Proof.Native.FixedSources.V4_35_0Checks

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

/-- The checked source tree for each immutable release in the binary. -/
noncomputable def embeddedSource : (version : ReferenceVersion) → FixedSource version
  | .v4_29_1 => FixedSources.V4_29_1.source
  | .v4_34_1 => FixedSources.V4_34_1.source
  | .v4_35_0 => FixedSources.V4_35_0.source

/-- All embedded release records consist of checked printable ASCII. -/
theorem embeddedSource_printable (version : ReferenceVersion) :
    (embeddedSource version).tree.printable = true := by
  cases version
  · exact FixedSources.V4_29_1.printable
  · exact FixedSources.V4_34_1.printable
  · exact FixedSources.V4_35_0.printable

/-- Every embedded source offset and its terminal increment fit either
supported pointer width. -/
theorem embeddedSource_size_bound (version : ReferenceVersion) :
    (embeddedSource version).tree.byteCount ≤ 4294967294 := by
  cases version
  · exact FixedSources.V4_29_1.size_bound
  · exact FixedSources.V4_34_1.size_bound
  · exact FixedSources.V4_35_0.size_bound

/-- Authorization's successful load follows precisely this release's fixed
record sequence, starting from the actual successful generated initializer.
No separate source, scanner, or initialization-success assumption is needed. -/
theorem embedded_records_of_load {version : ReferenceVersion} {reference : native.Reference}
    (loaded : native.Reference.load version.source = ok reference) :
    ∃ input, parse.Input.new FixedData.threads = ok input ∧
      FixedRecordTrace (embeddedSource version).tree.rustLines
        (FixedData.initial input) reference :=
  fixed_records_of_load (embeddedSource version) (embeddedSource_printable version)
    (embeddedSource_size_bound version) loaded

end Kernel.Proof.Native
