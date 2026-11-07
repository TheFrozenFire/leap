import Proof.Native.PackageLayout

open Aeneas Aeneas.Std Result ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native
open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- The evaluator world with exactly the generated native authorization gate.
Its stored terms, universe readings, declarations, pins and dispatch remain
the supplied world's data. -/
def authorizedWorld (W : World) (t : term.Terms) (e : env.Environment) : World :=
  {W with authorized := fun n => native.authorized t e n = ok true}

omit [SetTheory V] in
/-- Exact authorization does not change the world's term and declaration reading. -/
theorem readingMatches_authorizedWorld {W : World} {R : Reading V}
    (h : ReadingMatches W R) : ReadingMatches (authorizedWorld W R.t R.env) R :=
  ⟨h.nodes, h.levels, h.decls, h.known⟩

/-- The generated authorization gate satisfies `SemWorld.native` from its
whole-package matcher, fixed loader readings and layouts, and the named
conservative model-construction and structural dispatch bridges. The fixed
syntax certificates are data obligations, not semantic assumptions about
native arithmetic. -/
theorem native_of_authorizedWorld {W : World} {R : Reading V}
    (hR : ReadingMatches W R) (pins : ∀ version, VersionReading version)
    (sources : ∀ version, VersionCertificateSource (pins version))
    (hl : ∀ version, NativeReferenceLayout (pins version).image)
    (hp : ∀ version, NativePackageLayout (pins version).reference (pins version).image)
    (ha : Reader.NamesCoherent R.env)
    (hb : ∀ version, Reader.NamesCoherent (pins version).reference.input.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (hn : NativeDispatchNames W R)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (clean : Name → Prop)
    (hc : ∀ version members,
      ConservativeSupportConstruction (pins version) (sources version) R clean members) :
    let W' := authorizedWorld W R.t R.env
    ∀ n d op a b r (us : List Lvl), W'.authorized n → W'.natOp n = some op →
      W'.decl n = some d → d.params.length = us.length → NativeResult W' op a b r →
      ∀ Δ θ C A B x, R.ConstDen n us θ.φ C → R.NatDen θ.φ a A → R.NatDen θ.φ b B →
        ValDenotes W' R Δ θ r x → appN C [A, B] = x := by
  let W' := authorizedWorld W R.t R.env
  have hn' : NativeDispatchNames W' R := hn
  have hd' : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W'.natOp n) := hd
  exact native_of_conservative_support (readingMatches_authorizedWorld hR) pins sources hl clean hc
    (nativePackagesRead_of_authorized pins ha hb hd' hn' hr hw (fun _ h => h) hp)

end Kernel.Proof.Native
