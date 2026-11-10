import Proof.Native.PackageLayout

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- The fixed, parameter-free singleton block in `Type` used for native
result types, including its complete ordered constructor list. -/
def nativeResultInductive (name_ : Name) (constructors : List Name) : ConstantInfo :=
  .indInfo ⟨name_, [], .sort (.succ .zero)⟩
    { all := [name_], nparams := 0, ctors := constructors }

/-- The result type named by a native operation's pinned signature. -/
def nativeOperationResultName : nbe.NatOp → Name
  | .Beq | .Ble => boolName
  | _ => natName

/-- The exact binary signature of every dispatched native operation. -/
def nativeOperationType (operation : nbe.NatOp) : Expr :=
  .forallE (.const natName [])
    (.forallE (.const natName []) (.const (nativeOperationResultName operation) []))

/-- Fixed native-package data for an embedded release, certified for every
successful generated load. The image is independent of the actual input and
of the loader's erased allocation choices. Authorization supplies successful
loading; the certificate requires no unconditional Arc-ownership theorem. -/
structure SuccessfulLoaderCertificate (version : ReferenceVersion) where
  image : Env
  reads : ∀ reference, native.Reference.load version.source = ok reference →
    ReferenceReads reference image
  /-- Runtime initialization retains structural interning and display-map coherence. -/
  names : ∀ reference, native.Reference.load version.source = ok reference →
    Reader.NamesCoherent reference.input.env
  referenceLayout : NativeReferenceLayout image
  /-- The fixed type of every matched operation is binary and parameter-free. -/
  operationTypes : ∀ operation ci, image.find? (operationName operation) = some ci →
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = nativeOperationType operation
  /-- The two Boolean results pinned by authorization are fieldless
  constructors of their fixed Boolean package. -/
  boolConstructors : ∀ nm ∈ [boolTrueName, boolFalseName],
    ∃ cv, image.find? nm = some (.ctorInfo cv 0 0)
  /-- The two Boolean constructors have the exact parameter-free Bool type. -/
  boolConstructorTypes : ∀ nm ∈ [boolTrueName, boolFalseName], ∀ cv,
    image.find? nm = some (.ctorInfo cv 0 0) →
    cv.levelParams = [] ∧ cv.type = .const boolName []
  /-- The complete pinned Nat block signature, including constructor order. -/
  natInductive : image.find? natName =
    some (nativeResultInductive natName [natZeroName, natSuccName])
  /-- The complete pinned Bool block signature, including constructor order. -/
  boolInductive : image.find? boolName =
    some (nativeResultInductive boolName [boolFalseName, boolTrueName])
  packageLayout : ∀ reference, native.Reference.load version.source = ok reference →
    NativePackageLayout reference image

/-- Authorization's successful loader result provides the reference witness
for its fixed release image. This does not postulate successful loading in
other branches of the erased Arc model. -/
def SuccessfulLoaderCertificate.reading {version : ReferenceVersion}
    (certificate : SuccessfulLoaderCertificate version) {reference : native.Reference}
    (loaded : native.Reference.load version.source = ok reference) : VersionReading version :=
  ⟨reference, loaded, certificate.image, certificate.reads reference loaded,
    (certificate.packageLayout reference loaded).constructorGroups⟩

end Kernel.Proof.Native
