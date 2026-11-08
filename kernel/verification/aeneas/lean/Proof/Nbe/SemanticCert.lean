import Proof.Nbe.Realize
import Proof.Nbe.Sized

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # View certificates and selected views

The witnesses a type code's selected view reads, recorded (`ViewCert`,
fitting a code: `ViewCert.OK`), and the view they select (`ViewDen`, its
meaning `Interp`); the theorems about them are in `SemanticView.lean`. -/

universe v

variable {V : Type v} [SetTheory V]

/-- A λ type code. -/
def CVal.IsLamType : CVal → Prop
  | .lamType .. => True
  | _ => False

/-- The witness tree of a selected view: the atom certificate; for a Π-like
code, its domain `D`, the level `k` and type `A` of the rigid variable the
body is instantiated at (a comparison instantiates both sides at one side's
domain), the instantiated body `β`, and certificates of the domain and the
body; and for an instantiation, the instantiated Π-like code `P`, its
certificate and the argument. -/
inductive ViewCert where
  | atom
  | pi (D : CVal) (k : Nat) (A β : CVal) (dom body : ViewCert)
  | inst (P : CVal) (cP : ViewCert) (a : CVal)

/-- A certificate fits a code, with the total size `w` of the derivations it
records: the atom certificate fits a code that is not a λ type; a Π
certificate records the code's domain, a level fresh for the code and the
binder type, the instantiation there, and certificates of the domain and the
instantiated body; an instantiation certificate records a certified Π-like
code instantiated at an argument that is not a λ type to the code, an
ordinary Π through the atom certificate having the cells its terms mention,
not λ types. -/
inductive ViewCert.OK (W : World) (Δ : Ctx) : ViewCert → CVal → Nat → Prop
  | atom {c} : ¬ c.IsLamType → ViewCert.OK W Δ .atom c 0
  | pi {P D k A β dc bc sD sβ wD wβ} : IsPi P → DerivesS W Δ (.dom P D) sD → P.Fresh k → A.Fresh k →
      DerivesS W Δ (.inst P (.rigidVar k A) β) sβ → ViewCert.OK W Δ dc D wD → ViewCert.OK W Δ bc β wβ →
      ViewCert.OK W Δ (.pi D k A β dc bc) P (sD + sβ + wD + wβ + 1)
  | inst {P cP a τ wP s} : IsPi P → ViewCert.OK W Δ cP P wP → ¬ a.IsLamType →
      (∀ d σ b, P = .pi d σ b → cP = .atom → ∀ i, ClosureMentions W d b i →
        ∃ c, σ.cell i = some c ∧ ¬ c.IsLamType) →
      DerivesS W Δ (.inst P a τ) s → ViewCert.OK W Δ (.inst P cP a) τ (wP + s + 1)

/-- A directly witnessed certificate: atoms on sorts and neutral types, and Π
certificates whose rigid variables are typed by their Π's own domain, with
directly witnessed parts. Such a certificate's view is a realization
(`ViewDen.realizes`). -/
inductive ViewCert.Direct : ViewCert → CVal → Prop
  | sort {u} : ViewCert.Direct .atom (.sort u)
  | neutral {h es} : ViewCert.Direct .atom (.neutral h es)
  | pi {P D k β dc bc} : ViewCert.Direct dc D → ViewCert.Direct bc β → ViewCert.Direct (.pi D k D β dc bc) P

/-- **The selected view** of a code through a certificate: an atom by its
denotation; a Π-like code by its domain's selected view and the selected
views of the instantiated body under the valuation binding the certificate's
level to each domain member; an instantiation by the instantiated code's
fibre at the argument's denotation, which must lie in its domain: of its
selected view, or, for an ordinary Π through the atom certificate, of its body
term under the captured cells' denotations. -/
inductive ViewDen (W : World) (R : Reading V) (Δ : Ctx) :
    ViewCert → Valuation V → CVal → TypeShape CVal V → Prop
  | atom {θ c X} : ValDenotes W R Δ θ c X → ViewDen W R Δ .atom θ c (.atom X)
  | pi {θ P D k A β dc bc DV} {BV : V → TypeShape CVal V} : ViewDen W R Δ dc θ D DV →
      (∀ x, x ∈ˢ DV.meaning → ViewDen W R Δ bc (θ.bind k A x) β (BV x)) →
      ViewDen W R Δ (.pi D k A β dc bc) θ P (.pi P DV.meaning BV)
  | instView {θ P cP a τ code D x} {B : V → TypeShape CVal V} : ViewDen W R Δ cP θ P (.pi code D B) →
      ValDenotes W R Δ θ a x → x ∈ˢ D → ViewDen W R Δ (.inst P cP a) θ τ (B x)
  | instClosure {θ d σ b a τ ρ D x Y} :
      (∀ i c, ClosureMentions W d b i → σ.cell i = some c → ValDenotes W R Δ θ c (ρ i)) →
      TermDen R (σ.subst θ.φ) (θ.free Δ) ρ d D → ValDenotes W R Δ θ a x → x ∈ˢ D →
      TermDen R (σ.subst θ.φ) (θ.free Δ) (push x ρ) b Y → ViewDen W R Δ (.inst (.pi d σ b) .atom a) θ τ (.atom Y)

/-- A code means `X` through a certificate: the meaning of its selected view. -/
def Interp (W : World) (R : Reading V) (Δ : Ctx) (cert : ViewCert) (θ : Valuation V) (c : CVal) (X : V) :
    Prop :=
  ∃ T, ViewDen W R Δ cert θ c T ∧ T.meaning = X

/-- Through the atom certificate a code means its denotation. -/
theorem Interp.atom_iff {W : World} {R : Reading V} {Δ θ c X} :
    Interp W R Δ .atom θ c X ↔ ValDenotes W R Δ θ c X := by
  constructor
  · rintro ⟨T, h, rfl⟩
    cases h with
    | atom h => exact h
  · exact fun h => ⟨_, .atom h, rfl⟩

end Kernel.Proof.Nbe
