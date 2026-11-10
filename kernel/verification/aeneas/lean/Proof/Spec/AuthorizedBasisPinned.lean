import Proof.Spec.CleanModelInterface
import Proof.Native.PackageReading

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.ModelConstruction

/-- The structural pin law licensed by successful native authorization. Only
members of the matched defining package are pinned; universe binders compare
positionally through `BoundReadingEq`. -/
def AuthorizedBasisPinned (t : term.Terms) (env : env.Environment) (image : Env)
    (pins : ∀ version, Native.VersionReading version) : Prop :=
  ∀ handle, native.authorized t env handle = ok true →
    ∃ version text root ids,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.names
        (UScalar.cast .Usize handle) = ok text ∧
      Reader.displayLookup (pins version).reference.input.env text = ok (some root) ∧ root ∈ ids ∧
      Native.CheckedPackage t env (pins version).reference ids ∧
      Native.PackageReading image (pins version).image
        (Native.packageNames (pins version).reference (pins version).image ids) ∧
      (∀ n ∈ ids, ∃ nm ∈ Native.packageNames (pins version).reference (pins version).image ids,
        Spec.CNameReads (pins version).reference.input.env n nm)

/-- The actual authorization code supplies conditional structural pins. No
membership or shape statement is made for an unauthorized declaration. -/
theorem authorizedBasisPinned {t env image}
    (hr : Spec.EnvironmentReads t env image) (hw : Spec.LookupCoherent t env image)
    (pins : ∀ version, Native.VersionReading version)
    (hi : ∀ version a b nm, Spec.CNameReads (pins version).reference.input.env a nm →
      Spec.CNameReads (pins version).reference.input.env b nm → a = b) :
    AuthorizedBasisPinned t env image pins :=
  fun _ h => Native.authorized_package_reading h hr hw pins hi

end Kernel.Proof.ModelConstruction
