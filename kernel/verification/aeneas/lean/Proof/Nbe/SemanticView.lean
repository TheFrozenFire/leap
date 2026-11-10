import Proof.Nbe.SemanticCert
import Proof.Nbe.SemanticRename
import Proof.Nbe.SemanticComplete

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Certificate-indexed type views

A Π-like type code realizes through a body chosen per fresh level (`rPi`
evaluates it, `rLamType` infers it), and neither evaluation nor inference is
functional. A **view certificate** (`ViewCert`, fitting a code: `ViewCert.OK`)
fixes the witnesses, recursively: the atom certificate for a code that is not
a λ type; for a Π-like code `P`, its recorded domain `D`, a level `k` fresh
for both, the recorded instantiation `inst P (rigidVar k A) β`, and
certificates for `D` and `β`; and for an instantiation result, the
instantiated certified Π-like code and the argument. The **selected view**
(`ViewDen`) interprets a certified code through its certificate: an atom by
its denotation, a Π-like code by its domain's view and, at every domain
member `x`, the view of `β` under the valuation binding `k : A` to `x`, and an
instantiation by the instantiated code's fibre at the argument's denotation,
which must lie in its domain. A certificate fixes its view up to structural
agreement, given determinate denotations of the codes that are not λ types
(`ViewDen.equivalent`).

A directly witnessed certificate's view is one admissible realization
(`ViewCert.Direct`, `ViewDen.realizes`): the other fresh levels' witnesses
are the certificate's, renamed
(`TypeRealizes.pi_of_one`, `TypeRealizes.lamType_of_one`). A λ type therefore
denotes its view's meaning (`ViewDen.lamType_denotes`). A code that is not a λ type
denotes every realization's meaning (`RealizesDenote`), hence its directly
witnessed views' (`SemanticViews.lean`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- **A certificate fixes its view** up to structural agreement, hence its
meaning, given determinate denotations of the codes that are not λ types,
under a reading that is the world's. -/
theorem ViewDen.equivalent {W : World} {R : Reading V} {Δ : Ctx}
    (hatom : ∀ θ c, ¬ c.IsLamType → Determinate W R Δ θ c) (hR : ReadingMatches W R) {cert θ c T}
    {w} (h : ViewDen W R Δ cert θ c T) (hok : ViewCert.OK W Δ cert c w) :
    ∀ {T'}, ViewDen W R Δ cert θ c T' → T.Equivalent T' := by
  induction h generalizing w with
  | atom hX =>
    intro T' h'
    cases h' with
    | atom hY =>
      cases hok with
      | atom hc => rw [hatom _ _ hc _ _ hX hY]; exact .atom
  | pi _ _ ihD ihB =>
    cases hok with
    | pi _ _ _ _ _ hokD hokB =>
      intro T' h'
      cases h' with
      | pi hD' hB' =>
        have hm := (ihD hokD hD').meaning_eq
        rw [← hm]
        exact .pi fun x hx => ihB x hx hokB (hB' x (hm ▸ hx))
  | instView hP hx hxD ih =>
    cases hok with
    | inst _ hokP ha _ _ =>
      intro T' h'
      cases h' with
      | instView hP' hx' hxD' =>
        obtain rfl := hatom _ _ ha _ _ hx hx'
        cases ih hokP hP' with
        | pi hB => exact hB _ hxD
      | instClosure => cases hP
  | @instClosure θ d σ b a τ ρ D x Y hc hD hx hxD hY =>
    cases hok with
    | inst _ _ ha hcells _ =>
      intro T' h'
      cases h' with
      | instView hP' => cases hP'
      | @instClosure _ _ _ _ _ _ ρ' D' x' Y' hc' hD' hx' hxD' hY' =>
        obtain rfl := hatom _ _ ha _ _ hx hx'
        have hρ : ∀ i, ClosureMentions W d b i → ρ i = ρ' i := by
          intro i hm
          obtain ⟨c, hcell, hcL⟩ := hcells d σ b rfl rfl i hm
          exact hatom _ _ hcL _ _ (hc i c hm hcell) (hc' i c hm hcell)
        obtain rfl : D = D' := (hD.local hR fun i hm => hρ i (Or.inl hm)).functional hD'
        obtain rfl : Y = Y' :=
          (hY.local hR (push_agree (P := Mentions W b) fun i hm => hρ i (Or.inr hm))).functional hY'
        exact .atom

/-- **A selected view is a realization** of the certified code, for a directly
witnessed certificate, in a frame whose local types mention no rigid
variable. -/
theorem ViewDen.realizes {W : World} {R : Reading V} {Δ : Ctx}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) {cert θ P T}
    {w} (h : ViewDen W R Δ cert θ P T) (hok : ViewCert.OK W Δ cert P w) (hd : cert.Direct P) :
    TypeRealizes W Δ R θ P T := by
  induction h generalizing w with
  | atom hX =>
    cases hd with
    | sort => rw [hX.sort_inv]; exact .rSort
    | neutral => exact .rNeutral hX
  | @pi θ P D k A β dc bc DV BV _ _ ihD ihB =>
    cases hd with
    | pi hdD hdB =>
    cases hok with
    | pi hP hdom hPk hDk hinst hokD hokB =>
      have hD := ihD hokD hdD
      have hB := fun x hx => ihB x hx hokB hdB
      cases P with
      | pi d σ b =>
        cases hdom with
        | domPi he =>
          cases hinst with
          | instPi hb =>
            exact TypeRealizes.pi_of_one hfr he.derives hD hPk hDk hb.derives hB
      | lamType d σ b =>
        cases hdom
        cases hinst with
        | instLamType hb =>
          exact TypeRealizes.lamType_of_one hfr hD hPk.1 hPk.2 hb.derives hB
      | _ => exact hP.elim
  | instView => cases hd
  | instClosure => cases hd

/-- **A λ type denotes its selected view's meaning.** -/
theorem ViewDen.lamType_denotes {W : World} {R : Reading V} {Δ : Ctx}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) {cert θ d σ b T}
    {w} (h : ViewDen W R Δ cert θ (.lamType d σ b) T) (hok : ViewCert.OK W Δ cert (.lamType d σ b) w)
    (hd : cert.Direct (.lamType d σ b)) : ValDenotes W R Δ θ (.lamType d σ b) T.meaning :=
  .lamType (h.realizes hfr hok hd)

end Kernel.Proof.Nbe
