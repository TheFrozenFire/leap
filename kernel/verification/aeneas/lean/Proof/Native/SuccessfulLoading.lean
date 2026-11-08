import Proof.Native.PackageLayout
import Proof.Native.LoaderNames

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- Fixed native-package data for an embedded release, certified for every
successful generated load. The image is independent of the actual input and
of the loader's erased allocation choices. Authorization supplies successful
loading; the certificate requires no unconditional Arc-ownership theorem. -/
structure SuccessfulLoaderCertificate (version : ReferenceVersion) where
  image : Env
  reads : ∀ reference, native.Reference.load version.source = ok reference →
    ReferenceReads reference image
  referenceLayout : NativeReferenceLayout image
  /-- The two Boolean results pinned by authorization are fieldless
  constructors of their fixed Boolean package. -/
  boolConstructors : ∀ nm ∈ [boolTrueName, boolFalseName],
    ∃ cv, image.find? nm = some (.ctorInfo cv 0 0)
  packageLayout : ∀ reference, native.Reference.load version.source = ok reference →
    NativePackageLayout reference image

/-- Authorization's successful loader result provides the reference witness
for its fixed release image. This does not postulate successful loading in
other branches of the erased Arc model. -/
def SuccessfulLoaderCertificate.reading {version : ReferenceVersion}
    (certificate : SuccessfulLoaderCertificate version) {reference : native.Reference}
    (loaded : native.Reference.load version.source = ok reference) : VersionReading version :=
  ⟨reference, loaded, certificate.image, certificate.reads reference loaded⟩

end Kernel.Proof.Native
