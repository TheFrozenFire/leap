import Proof.Nbe.SemanticSpec
import Proof.Nbe.SemanticAgree
import Proof.Nbe.SemanticFreshInv

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Satisfied frames under a change of rigid readings

A frame's local types mention no rigid variable, and its satisfaction reads
the valuation only through universe assignments, local values and the
realizations of those types, so a satisfied frame stays satisfied whatever
the rigid variables read (`FrameSat.withRigid`). Fibre comparisons bind fresh
variables by changing only rigid readings (`shiftVal`). -/

universe v

variable {V : Type v} [SetTheory V] {W : World} {R : Reading V} {Δ : Ctx}

/-- A code fresh at every level reaches no rigid variable. -/
theorem no_occ_of_fresh {c : CVal} (hc : ∀ k, c.Fresh k) {l : Nat} {ty : CVal} (ho : Occ W c l ty) : False :=
  Occ.level_ne ho (hc l) rfl

/-- A type reaching no rigid variable realizes alike whatever they read. -/
theorem TypeRealizes.withRigid {θ : Valuation V} {τ : CVal} {T : TypeShape CVal V} (hτ : ∀ k, τ.Fresh k)
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) (h : TypeRealizes W Δ R θ τ T) (r : Nat → CVal → V) :
    TypeRealizes W Δ R { θ with rigid := r } τ T :=
  Sem.agree (f := .realizes Δ θ τ T) h hfr r fun _ _ ho => (no_occ_of_fresh hτ ho).elim

/-- A code reaching no rigid variable has satisfied leaves alike whatever they
read. -/
theorem LeafSat.withRigid {θ : Valuation V} {a : CVal} (ha : ∀ k, a.Fresh k)
    (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) (h : LeafSat W R Δ θ a) (r : Nat → CVal → V) :
    LeafSat W R Δ { θ with rigid := r } a := by
  intro hd hin
  have hhf : ∀ k, hd.Fresh k := fun k => HeadIn.fresh hin (ha k)
  cases hd with
  | rigid k ty => exact absurd rfl (hhf k).1
  | loc id i ty val =>
    obtain ⟨⟨X, hX, hx⟩, h₂⟩ := h _ hin
    exact ⟨⟨X, Sem.agree (f := .val Δ θ ty X) hX hfr r fun _ _ ho => (no_occ_of_fresh hhf ho).elim, hx⟩, h₂⟩
  | const => trivial

/-- **A satisfied frame stays satisfied under any rigid readings.** -/
theorem FrameSat.withRigid {θ : Valuation V} (h : FrameSat W R Δ θ) (r : Nat → CVal → V) :
    FrameSat W R Δ { θ with rigid := r } := by
  have hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0 := fun i l hl => (h i l hl).1
  intro i l hl
  obtain ⟨hb, hleaf, ⟨⟨u, ι, ⟨hready, hι⟩, hιb⟩, hg⟩, hmem, hval⟩ := h i l hl
  have hf : ∀ k, l.ty.Fresh k := fun k => hb.fresh (Nat.zero_le k)
  exact ⟨hb, hleaf.withRigid hf hfr r,
    ⟨⟨u, ι, ⟨hready, fun e he => (hι e he).withRigid (fun k => (hιb e he).fresh (Nat.zero_le k)) hfr r⟩, hιb⟩,
      Sem.agree (f := .graded Δ θ l.ty) hg hfr r fun _ _ ho => (no_occ_of_fresh hf ho).elim⟩,
    hmem.elim fun X ⟨hX, hXt, hx⟩ =>
      ⟨X, Sem.agree (f := .val Δ θ l.ty X) hX hfr r fun _ _ ho => (no_occ_of_fresh hf ho).elim, hXt, hx⟩,
    hval⟩

end Kernel.Proof.Nbe
