import Proof.Native.FixedImages.V4_29_1
import Proof.Native.FixedImages.V4_34_1
import Proof.Native.FixedImages.V4_35_0

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- The fixed declaration-syntax carrier for each embedded release. Runtime
reference readings are supplied by `RuntimeReferenceInitialization`. -/
def embeddedImage : ReferenceVersion → Env
  | .v4_29_1 => FixedImages.V4_29_1.image
  | .v4_34_1 => FixedImages.V4_34_1.image
  | .v4_35_0 => FixedImages.V4_35_0.image

/-- The complete fixed named group-map enumeration for each embedded release. -/
def embeddedGroups : ReferenceVersion → List (Name × List Name)
  | .v4_29_1 => FixedImages.V4_29_1.groups
  | .v4_34_1 => FixedImages.V4_34_1.groups
  | .v4_35_0 => FixedImages.V4_35_0.groups

/-- All three fixed syntax carriers have parameter-free Nat and Bool result
constructors and parameter-free definitions for all fourteen native heads. -/
theorem embeddedImage_layout (version : ReferenceVersion) :
    NativeReferenceLayout (embeddedImage version) := by
  cases version
  · exact FixedImages.V4_29_1.referenceLayout
  · exact FixedImages.V4_34_1.referenceLayout
  · exact FixedImages.V4_35_0.referenceLayout

/-- Every supported release pins both native Boolean results as fieldless
constructors without parameters. -/
theorem embeddedImage_boolConstructors (version : ReferenceVersion) :
    ∀ n ∈ [boolTrueName, boolFalseName],
      ∃ cv, (embeddedImage version).find? n = some (.ctorInfo cv 0 0) := by
  cases version
  · exact FixedImages.V4_29_1.boolConstructors
  · exact FixedImages.V4_34_1.boolConstructors
  · exact FixedImages.V4_35_0.boolConstructors

/-- Complete structural group readings refine the fixed Nat and Bool group
data to the actual generated private group maps for every supported release. -/
theorem embeddedImage_packageLayout (version : ReferenceVersion) (reference : native.Reference)
    (injective : ∀ a b nm, Spec.CNameReads reference.input.env a nm →
      Spec.CNameReads reference.input.env b nm → a = b)
    (hg : GroupMapReads reference.input.env reference.group.contents (embeddedGroups version)) :
    NativePackageLayout reference (embeddedImage version) := by
  cases version
  · exact FixedImages.V4_29_1.packageLayout reference injective hg
  · exact FixedImages.V4_34_1.packageLayout reference injective hg
  · exact FixedImages.V4_35_0.packageLayout reference injective hg

/-- The successful-run map and name refinements assemble the fixed native loader
certificate. The head layouts and Nat/Bool constructor package data are
kernel-checked for each release; initialization success comes from the run. -/
def embeddedLoaderCertificate (version : ReferenceVersion)
    (reads : ∀ reference, native.Reference.load version.source = ok reference →
      ReferenceReads reference (embeddedImage version))
    (groups : ∀ reference, native.Reference.load version.source = ok reference →
      GroupMapReads reference.input.env reference.group.contents (embeddedGroups version))
    (names : ∀ reference, native.Reference.load version.source = ok reference →
      Reader.NamesCoherent reference.input.env) :
    SuccessfulLoaderCertificate version := by
  cases version
  · exact FixedImages.V4_29_1.loaderCertificate reads groups names
  · exact FixedImages.V4_34_1.loaderCertificate reads groups names
  · exact FixedImages.V4_35_0.loaderCertificate reads groups names

end Kernel.Proof.Native
