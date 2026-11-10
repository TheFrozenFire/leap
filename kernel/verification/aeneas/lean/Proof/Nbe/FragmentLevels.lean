import Proof.Nbe.ProvenanceTraced
import Proof.Nbe.ViewRename

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Well-leveled rigid variables

A rigid variable is **well-leveled** when its type lies below its level: a
binder introduces `rigidVar k A` only with `A.Below k`. Recorded runs produce
only well-leveled codes from well-leveled inputs, since every rigid variable a
result reaches, with its type, is one an input reaches (`Derives.occ`). A
recorded certificate is therefore well-leveled when its code and binder types
are (`ViewCertT.OK.wellLeveled`): its domains and instantiated bodies are run
results, its binders rigid variables of well-leveled types. The binder types of
the certificates recorded runs give are domains of well-leveled codes, also
run results (`DerivesT.dom_wellLeveled`), including a comparison's
instantiation of one side at the other side's domain (`convPi`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- Every rigid variable a code reaches has its type below its level. -/
def CVal.WellLeveled (W : World) (c : CVal) : Prop := ∀ l ty, Occ W c l ty → ty.Below l

/-- Every rigid variable a certified view reaches has its type below its level. -/
def CertWellLeveled (W : World) (κ : ViewCert) (c : CVal) : Prop :=
  ∀ l ty, CertReach W κ c l ty → ty.Below l

/-- The binder types and instantiation arguments of a certificate, and the
codes its instantiations instantiate, are well-leveled. -/
def ViewCert.BindersWellLeveled (W : World) : ViewCert → Prop
  | .atom => True
  | .pi _ _ A _ dc bc => A.WellLeveled W ∧ dc.BindersWellLeveled W ∧ bc.BindersWellLeveled W
  | .inst P cP a => P.WellLeveled W ∧ a.WellLeveled W ∧ cP.BindersWellLeveled W

theorem occ_rigidVar {W : World} {k A l ty} (h : Occ W (.rigidVar k A) l ty) :
    (l = k ∧ ty = A) ∨ Occ W A l ty := by
  cases h with
  | head => exact Or.inl ⟨rfl, rfl⟩
  | headTy hh => cases hh with | rigid ho => exact Or.inr ho
  | arg hm => simp at hm

/-- A binder's rigid variable is well-leveled. -/
theorem CVal.WellLeveled.rigidVar {W : World} {k A} (hA : A.WellLeveled W) (hk : A.Below k) :
    (CVal.rigidVar k A).WellLeveled W := fun l ty ho => by
  rcases occ_rigidVar ho with ⟨rfl, rfl⟩ | ho
  · exact hk
  · exact hA l ty ho

variable {W : World} {tr : Trace}

/-- A recorded domain of a well-leveled code is well-leveled. -/
theorem DerivesT.dom_wellLeveled {Δ P D n} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (h : DerivesT W tr Δ (.dom P D) n) (hP : P.WellLeveled W) : D.WellLeveled W :=
  fun l ty ho => hP l ty (h.derives.occ hfr l ty ho)

/-- A recorded instantiation of a well-leveled code at a well-leveled argument
is well-leveled. -/
theorem DerivesT.inst_wellLeveled {Δ P a τ n} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (h : DerivesT W tr Δ (.inst P a τ) n) (hP : P.WellLeveled W) (ha : a.WellLeveled W) :
    τ.WellLeveled W := fun l ty ho => by
  rcases h.derives.occ hfr l ty ho with ho | ho
  · exact hP l ty ho
  · exact ha l ty ho

/-- **A comparison's certificate of its other side is well-leveled.** A recorded
`convPi` instantiates `y` at the rigid variable of `x`'s domain `dx`; for
well-leveled `x` and `y`, the binder type `dx` and the instantiated body are
well-leveled, so the certificate of `y` at binder type `dx ≠ dy` meets
`ViewCertT.OK.wellLeveled`'s premises with its sub-certificates. -/
theorem DerivesT.convPi_wellLeveled {Δ x y dx k by' n₁ n₂}
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) (hdx : DerivesT W tr Δ (.dom x dx) n₁)
    (hk : dx.Below k) (hby : DerivesT W tr Δ (.inst y (.rigidVar k dx) by') n₂)
    (hx : x.WellLeveled W) (hy : y.WellLeveled W) : dx.WellLeveled W ∧ by'.WellLeveled W := by
  have hdxw := hdx.dom_wellLeveled hfr hx
  exact ⟨hdxw, hby.inst_wellLeveled hfr hy (hdxw.rigidVar hk)⟩

/-- **A recorded certificate is well-leveled** when its code and binder types
are: its domains and instantiated bodies are recorded run results. -/
theorem ViewCertT.OK.wellLeveled {Δ κ c S} (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (h : ViewCertT.OK W tr Δ κ c S) (hc : c.WellLeveled W) (hb : κ.BindersWellLeveled W) :
    CertWellLeveled W κ c := by
  induction h with
  | atom => exact hc
  | @pi P D k A β dc bc nD nβ SD Sβ Sc _ hD _ hAk _ hβ _ _ _ _ ihD ihβ =>
    obtain ⟨hA, hdc, hbc⟩ := hb
    have hDw := hD.dom_wellLeveled hfr hc
    have hβw := hβ.inst_wellLeveled hfr hc (hA.rigidVar hAk)
    rintro l ty (ho | ho | ho | ⟨ho, -⟩)
    · exact hc l ty ho
    · exact hA l ty ho
    · exact ihD hDw hdc l ty ho
    · exact ihβ hβw hbc l ty ho
  | inst _ _ _ _ _ _ ih =>
    obtain ⟨hP, ha, hcP⟩ := hb
    rintro l ty (ho | ho | ho)
    · exact hc l ty ho
    · exact ha l ty ho
    · exact ih hP hcP l ty ho

end Kernel.Proof.Nbe
