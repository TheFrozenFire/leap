import Proof.Native.SuccessfulLoading
import Proof.Nbe.ProvenanceNative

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

/-- The generated authorization gate establishes `AuthorizedMeaning` from fixed
successful-load certificates, the whole-package matcher, and the named model
construction fields and the reader's exact display rendering. Each reference witness comes
from the accepting execution itself; the Arc model need not prove that all
embedded loads succeed under every erased ownership choice. -/
theorem authorizedMeaning_of_authorizedWorld {W : World} {R : Reading V}
    (hR : ReadingMatches W R) (pins : ∀ version, SuccessfulLoaderCertificate version)
    (sources : ∀ version, (pin : VersionReading version) → VersionCertificateSource pin)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (clean : Name → Prop)
    (hc : ModelConstructionHypothesis sources R.image R.cval clean) :
    AuthorizedMeaning (authorizedWorld W R.t R.env) R := by
  let W' := authorizedWorld W R.t R.env
  have hd' : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W'.natOp n) := hd
  intro n d op us φ C hgate hop _ _ hC
  obtain ⟨version, reference, loaded, hmatch⟩ := authorized_version hgate
  let pin := (pins version).reading loaded
  have hb : Reader.NamesCoherent reference.input.env :=
    reference_load_names_coherent version.source_readable loaded
  obtain ⟨ids, hchecked, hpackage, hoperation⟩ :=
    matches_operation_package hmatch ha hb hd' rendered hop hr hw pin.reads pin.groups
  have hi : ∀ a b nm, Spec.CNameReads reference.input.env a nm →
      Spec.CNameReads reference.input.env b nm → a = b := by
    intro a b nm hA hB
    obtain ⟨A, hA, heA⟩ := hA
    obtain ⟨B, hB, heB⟩ := hB
    exact hb.namesInjective a b A B hA hB (heA.symm.trans heB)
  obtain ⟨hz, hs, hbool⟩ := hchecked.native_constructors hw.nodeStorage hw.levelStorage pin.reads hi
    ((pins version).packageLayout reference loaded) hoperation
  exact binaryMeaning_of_conservative_support (readingMatches_authorizedWorld hR)
    (pins version).referenceLayout hc hpackage hz hs op
    hoperation hbool (matches_dispatch_name ha.displayStorage rendered hd' hmatch hop) hC

/-- The generated authorization gate satisfies `SemWorld.native` from fixed
successful-load certificates, the whole-package matcher, and the named model
construction fields and the reader's exact display rendering. Each reference witness comes
from the accepting execution itself; the Arc model need not prove that all
embedded loads succeed under every erased ownership choice. -/
theorem native_of_authorizedWorld {W : World} {R : Reading V}
    (hR : ReadingMatches W R) (pins : ∀ version, SuccessfulLoaderCertificate version)
    (sources : ∀ version, (pin : VersionReading version) → VersionCertificateSource pin)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (clean : Name → Prop)
    (hc : ModelConstructionHypothesis sources R.image R.cval clean) :
    let W' := authorizedWorld W R.t R.env
    ∀ n d op a b r (us : List Lvl), W'.authorized n → W'.natOp n = some op →
      W'.decl n = some d → d.params.length = us.length → NativeResult W' op a b r →
      ∀ Δ θ C A B x, R.ConstDen n us θ.φ C → R.NatDen θ.φ a A → R.NatDen θ.φ b B →
        ValDenotes W' R Δ θ r x → appN C [A, B] = x := by
  exact native_of_binaryMeaning
    (authorizedMeaning_of_authorizedWorld hR pins sources ha hd rendered hr hw clean hc)

end Kernel.Proof.Native
