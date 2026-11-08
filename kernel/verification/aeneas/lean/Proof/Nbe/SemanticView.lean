import Proof.Nbe.SemanticRename
import Proof.Nbe.SemanticComplete
import Proof.Nbe.Sized

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Certificate-indexed type views

A Π-like type code realizes through a body chosen per fresh level (`rPi`
evaluates it, `rLamType` infers it), and neither evaluation nor inference is
functional. A **view certificate** (`ViewCert`) fixes that witness, recursively:
for a Π-like code `P`, its recorded domain `D`, a level `k` fresh for both,
the recorded instantiation `inst P (rigidVar k D) β`, and certificates for
`D` and `β` (`ViewCert.OK`). The **selected view** (`ViewDen`) interprets a
certified code through its certificate: an atom (a sort or a neutral type) by
its denotation, a Π-like code by its domain's view and, at every domain
member `x`, the view of `β` under the valuation binding `k : D` to `x`.
A certificate fixes its view up to structural agreement, given determinate
neutral atoms (`ViewDen.equivalent`).

The selected view is one admissible realization (`ViewDen.realizes`): the
other fresh levels' witnesses are the certificate's, renamed
(`TypeRealizes.pi_of_one`, `TypeRealizes.lamType_of_one`). A λ type therefore
denotes its view's meaning (`ViewDen.lamType_denotes`). An ordinary Π closure
denotes through its source terms instead (`Sem.pi`), so its bridge
(`ViewDen.pi_denotes`) relates the selected views of the certificate's
recorded evaluations to the terms' readings under the captured cells'
denotations: `EvalViewSound`, below the evaluations' sizes. The installer
statement (`ViewDen.declared_member`) gives a declared type's source
denotation and the constant's membership from its selected view, given that
relation for the type's evaluation and the constant's membership in the view's
meaning. -/

universe v

variable {V : Type v} [SetTheory V]

/-- The witness tree of a selected view: for a Π-like code, its domain `D`,
the level `k` and type `A` of the rigid variable the body is instantiated at
(a comparison instantiates both sides at one side's domain), the instantiated
body `β`, and certificates of the domain and the body. -/
inductive ViewCert where
  | atom
  | pi (D : CVal) (k : Nat) (A β : CVal) (dom body : ViewCert)

/-- A certificate fits a code, with the total size `w` of the derivations it
records: an atom certifies a sort or a neutral type; a Π certificate records
the code's domain, a level fresh for the code and the binder type, the
instantiation there, and certificates of the domain and the instantiated
body. -/
inductive ViewCert.OK (W : World) (Δ : Ctx) : ViewCert → CVal → Nat → Prop
  | sort {u} : ViewCert.OK W Δ .atom (.sort u) 0
  | neutral {h es} : ViewCert.OK W Δ .atom (.neutral h es) 0
  | pi {P D k A β dc bc sD sβ wD wβ} : IsPi P → DerivesS W Δ (.dom P D) sD → P.Fresh k → A.Fresh k →
      DerivesS W Δ (.inst P (.rigidVar k A) β) sβ → ViewCert.OK W Δ dc D wD → ViewCert.OK W Δ bc β wβ →
      ViewCert.OK W Δ (.pi D k A β dc bc) P (sD + sβ + wD + wβ + 1)

/-- A certificate whose rigid variables are typed by their Π's own domain. -/
def ViewCert.Canon : ViewCert → Prop
  | .atom => True
  | .pi D _ A _ dc bc => A = D ∧ dc.Canon ∧ bc.Canon

/-- **The selected view** of a code through a certificate: an atom by its
denotation; a Π-like code by its domain's selected view and the selected
views of the instantiated body under the valuation binding the certificate's
level to each domain member. -/
inductive ViewDen (W : World) (R : Reading V) (Δ : Ctx) :
    ViewCert → Valuation V → CVal → TypeShape CVal V → Prop
  | atom {θ c X} : ValDenotes W R Δ θ c X → ViewDen W R Δ .atom θ c (.atom X)
  | pi {θ P D k A β dc bc DV} {BV : V → TypeShape CVal V} : ViewDen W R Δ dc θ D DV →
      (∀ x, x ∈ˢ DV.meaning → ViewDen W R Δ bc (θ.bind k A x) β (BV x)) →
      ViewDen W R Δ (.pi D k A β dc bc) θ P (.pi P DV.meaning BV)

/-- A code means `X` through a certificate: the meaning of its selected view. -/
def Interp (W : World) (R : Reading V) (Δ : Ctx) (cert : ViewCert) (θ : Valuation V) (c : CVal) (X : V) :
    Prop :=
  ∃ T, ViewDen W R Δ cert θ c T ∧ T.meaning = X

/-- A λ type code. -/
def CVal.IsLamType : CVal → Prop
  | .lamType .. => True
  | _ => False

/-- A certificate fits a code, with its recorded size: a fitting view
certificate, or the atom certificate of a code that is not a λ type. -/
def CertFits (W : World) (Δ : Ctx) (κ : ViewCert) (c : CVal) (w : Nat) : Prop :=
  ViewCert.OK W Δ κ c w ∨ (κ = .atom ∧ ¬ c.IsLamType ∧ w = 0)

/-- Through the atom certificate a code means its denotation. -/
theorem Interp.atom_iff {W : World} {R : Reading V} {Δ θ c X} :
    Interp W R Δ .atom θ c X ↔ ValDenotes W R Δ θ c X := by
  constructor
  · rintro ⟨T, h, rfl⟩
    cases h with
    | atom h => exact h
  · exact fun h => ⟨_, .atom h, rfl⟩

/-- **A certificate fixes its view** up to structural agreement, hence its
meaning, given determinate neutral atoms. -/
theorem ViewDen.equivalent {W : World} {R : Reading V} {Δ : Ctx}
    (hatom : ∀ θ h es, Determinate W R Δ θ (.neutral h es)) {cert θ c T}
    {w} (h : ViewDen W R Δ cert θ c T) (hok : ViewCert.OK W Δ cert c w) :
    ∀ {T'}, ViewDen W R Δ cert θ c T' → T.Equivalent T' := by
  induction h generalizing w with
  | atom hX =>
    intro T' h'
    cases h' with
    | atom hY =>
      cases hok with
      | sort => rw [hX.sort_inv, hY.sort_inv]; exact .atom
      | neutral => rw [hatom _ _ _ _ _ hX hY]; exact .atom
  | pi _ _ ihD ihB =>
    cases hok with
    | pi _ _ _ _ _ hokD hokB =>
      intro T' h'
      cases h' with
      | pi hD' hB' =>
        have hm := (ihD hokD hD').meaning_eq
        rw [← hm]
        exact .pi fun x hx => ihB x hx hokB (hB' x (hm ▸ hx))

/-- **A selected view is a realization** of the certified code, in a frame
whose local types mention no rigid variable. -/
theorem ViewDen.realizes {W : World} {R : Reading V} {Δ : Ctx}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) {cert θ P T}
    {w} (h : ViewDen W R Δ cert θ P T) (hok : ViewCert.OK W Δ cert P w) (hc : cert.Canon) :
    TypeRealizes W Δ R θ P T := by
  induction h generalizing w with
  | atom hX =>
    cases hok with
    | sort => rw [hX.sort_inv]; exact .rSort
    | neutral => exact .rNeutral hX
  | @pi θ P D k A β dc bc DV BV _ _ ihD ihB =>
    obtain ⟨rfl, hcD, hcB⟩ := hc
    cases hok with
    | pi hP hdom hPk hDk hinst hokD hokB =>
      have hD := ihD hokD hcD
      have hB := fun x hx => ihB x hx hokB hcB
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

/-- **A λ type denotes its selected view's meaning.** -/
theorem ViewDen.lamType_denotes {W : World} {R : Reading V} {Δ : Ctx}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) {cert θ d σ b T}
    {w} (h : ViewDen W R Δ cert θ (.lamType d σ b) T) (hok : ViewCert.OK W Δ cert (.lamType d σ b) w)
    (hc : cert.Canon) : ValDenotes W R Δ θ (.lamType d σ b) T.meaning :=
  .lamType (h.realizes hfr hok hc)

/-- **Evaluation soundness for selected views below measure `N`**, at a
valuation: a supplied evaluation below `N` of a term under cells denoting
`ρ` on what the term mentions gives a code whose selected view means the
term's denotation under `ρ`. -/
def EvalViewSound (W : World) (R : Reading V) (Δ : Ctx) (θ : Valuation V) (N : Nat) : Prop :=
  ∀ (σ : CEnv) e v s cert w T (ρ : Nat → V), DerivesS W Δ (.eval σ e v) s → s < N → ViewCert.OK W Δ cert v w →
    ViewDen W R Δ cert θ v T → (∀ i a, Mentions W e i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i)) →
    TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e T.meaning

/-- **An ordinary Π closure denotes its selected view's meaning**, given the
captured cells' denotations `ρ` and evaluation soundness for selected views
below the certificate's recorded domain evaluation and instantiation, at the
valuation and at its bindings of the certificate's level. -/
theorem ViewDen.pi_denotes {W : World} {R : Reading V} {Δ : Ctx}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) {θ d σ b D k β dc bc DV BV sD sβ}
    (hdom : DerivesS W Δ (.dom (.pi d σ b) D) sD) (hPk : (CVal.pi d σ b).Fresh k)
    (hinst : DerivesS W Δ (.inst (.pi d σ b) (.rigidVar k D) β) sβ)
    {wD wβ} (hokD : ViewCert.OK W Δ dc D wD) (hokB : ViewCert.OK W Δ bc β wβ)
    (hD : ViewDen W R Δ dc θ D DV) (hB : ∀ x, x ∈ˢ DV.meaning → ViewDen W R Δ bc (θ.bind k D x) β (BV x))
    {ρ : Nat → V} (hρ : ∀ i a, ClosureMentions W d b i → σ.cell i = some a → ValDenotes W R Δ θ a (ρ i))
    (hsD : EvalViewSound W R Δ θ sD) (hsB : ∀ x, x ∈ˢ DV.meaning → EvalViewSound W R Δ (θ.bind k D x) sβ) :
    ValDenotes W R Δ θ (.pi d σ b) (TypeShape.pi (CVal.pi d σ b) DV.meaning BV).meaning := by
  cases hdom with
  | domPi he =>
    cases hinst with
    | instPi hb =>
      have hσk : σ.Fresh k := hPk
      refine .pi (ρ := ρ) hρ (hsD _ _ _ _ _ _ _ _ he (by omega) hokD hD fun i a hm hc => hρ i a (Or.inl hm) hc)
        fun x hx => ?_
      have hbody := hsB x hx _ _ _ _ _ _ _ (push x ρ) hb (by omega) hokB (hB x hx) fun i a hm hc => ?_
      · exact hbody
      · cases i with
        | zero =>
          simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
          subst hc
          have hr := Sem.rigid (W := W) (R := R) (Δ := Δ) (θ := θ.bind k D x) (k := k) (ty := D)
          rw [Valuation.bind_rigid] at hr
          exact hr
        | succ i =>
          have hc' : σ.cell i = some a := by simpa using hc
          exact ((freshInvariant (W := W) (R := R) Δ θ k D x a hfr (CEnv.Fresh.cell hσk hc')).1 _).mp
            (hρ i a (Or.inr hm) hc')

/-- **A declared type's source denotation and its constant's membership, from
its selected view.** The declaration's type, read without locals, evaluates
under the root environment to a certified code; given evaluation soundness
for selected views below that evaluation and the constant's membership in the
view's meaning (the installer's soundness obligations), the type's source
reading denotes that meaning and the constant lies in it. -/
theorem ViewDen.declared_member {W : World} {R : Reading V} {Δ : Ctx} {θ : Valuation V}
    {ps : List ConLeche.Name} {us : List Lvl} {ty : Std.U32} {E : ConLeche.Expr} {T₀ : CVal} {s : Nat}
    {cert : ViewCert} {T : TypeShape CVal V} {c : V}
    (hE : Spec.ExprReads R.t R.env Spec.noLocals ty E) (hev : DerivesS W Δ (.eval (CEnv.root ps us) ty T₀) s)
    {w : Nat} (hok : ViewCert.OK W Δ cert T₀ w) (hT : ViewDen W R Δ cert θ T₀ T) (hs : EvalViewSound W R Δ θ (s + 1))
    (hmem : c ∈ˢ T.meaning) :
    ∀ ρ, ∃ X, Denotes R.cval R.image ((CEnv.root ps us).subst θ.φ) ρ E X ∧ c ∈ˢ X := by
  intro ρ
  have hden := hs _ _ _ _ _ _ _ ρ hev (by omega) hok hT fun i a _ hc => by
    simp [CEnv.root, CEnv.cell, CEnv.cells] at hc
  exact ⟨_, (readingAgrees hE).mp hden, hmem⟩

end Kernel.Proof.Nbe
