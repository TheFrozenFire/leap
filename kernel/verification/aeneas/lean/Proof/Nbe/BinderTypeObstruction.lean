import Proof.Nbe.SemanticCert

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe.BinderTypeObstruction

/-! # A Π certificate's binder type fixes its meaning

A Π certificate instantiates its λ type at a rigid variable of its binder
type, and its view's fibres are read there. Nothing in a certificate ties the
binder type to the domain, so two certificates of one λ type can mean
differently. The λ type of `λ x : Type. x` (body the bound variable) has
fibre the binder type itself: certified at its domain `Type` it means
`Π x ∈ Type. Type`; certified at binder type `Prop` it means
`Π x ∈ Type. Prop`, a different set. A coherence statement comparing λ types
through arbitrary certificates is therefore false; a recorded certificate whose
binder type is not its domain must record a conversion between the two, as
the comparisons that produce such instantiations do. No conversion relates
`Prop` and `Type`. -/

universe v

variable {V : Type v} [SetTheory V]

/-- The domain `Type`. -/
def dom : CVal := .sort fun _ => 1

/-- The binder type `Prop`. -/
def other : CVal := .sort fun _ => 0

/-- The λ type of `λ x : Type. x`, with body node `b`. -/
def lamTy (b : Std.U32) : CVal := .lamType dom (.mk id []) b

theorem instantiated {W : World} {Δ : Ctx} {b : Std.U32} (hb : W.node b = some (.Bound 0#u32))
    (A : CVal) : ∃ s, DerivesS W Δ (.inst (lamTy b) (.rigidVar 0 A) A) s := by
  have hc : ((CEnv.mk id []).push (CVal.rigidVar 0 A)).cell (0#u32 : Std.U32).val =
      some (CVal.rigidVar 0 A) :=
    CEnv.cell_push_zero _ _
  exact (Derives.instLamType (Derives.inferBound hb hc
    (Derives.vNeutral Derives.headRigid Derives.spineNil))).sized

theorem certified {W : World} {Δ : Ctx} {b : Std.U32} (hb : W.node b = some (.Bound 0#u32))
    (A : CVal) (hA : A.Below 0) (hl : ¬ A.IsLamType) :
    ∃ w, ViewCert.OK W Δ (.pi dom 0 A A .atom .atom) (lamTy b) w := by
  obtain ⟨_, hd⟩ := (Derives.domLamType (W := W) (Δ := Δ) (d := dom) (σ := .mk id []) (b := b)).sized
  obtain ⟨_, hi⟩ := instantiated (Δ := Δ) hb A
  exact ⟨_, .pi trivial hd (by simp [lamTy, dom, CVal.Below, CEnv.Below, CEnv.BelowCells]) hA hi
    (.atom fun h => h) (.atom hl)⟩

theorem means {W : World} {R : Reading V} {Δ : Ctx} {θ : Valuation V} {b : Std.U32} (u : Lvl) :
    Interp W R Δ (.pi dom 0 (.sort u) (.sort u) .atom .atom) θ (lamTy b)
      (piV (univ 1) fun _ => univ (u θ.φ)) :=
  ⟨.pi (lamTy b) (univ 1) fun _ => .atom (univ (u θ.φ)),
    .pi (DV := .atom (univ 1)) (.atom .sort) fun _ _ => .atom .sort, rfl⟩

/-- **Two recorded certificates of one λ type mean differently**: at its
domain `Type` and at binder type `Prop`. -/
theorem binder_type_changes_meaning {W : World} {R : Reading V} {Δ : Ctx} {θ : Valuation V}
    {b : Std.U32} (hb : W.node b = some (.Bound 0#u32)) :
    (∃ w, ViewCert.OK W Δ (.pi dom 0 dom dom .atom .atom) (lamTy b) w) ∧
      (∃ w, ViewCert.OK W Δ (.pi dom 0 other other .atom .atom) (lamTy b) w) ∧
      Interp W R Δ (.pi dom 0 dom dom .atom .atom) θ (lamTy b) (piV (univ 1) fun _ => univ 1) ∧
      Interp W R Δ (.pi dom 0 other other .atom .atom) θ (lamTy b) (piV (univ 1) fun _ => univ 0) ∧
      (piV (univ 1) fun _ => univ 1 : V) ≠ piV (univ 1) fun _ => univ 0 := by
  refine ⟨certified hb dom (by simp [dom, CVal.Below]) (fun h => h),
    certified hb other (by simp [other, CVal.Below]) (fun h => h), means (fun _ => 1), means (fun _ => 0), ?_⟩
  intro h
  have hf : lamV (univ 1) (fun _ => univ 0) ∈ˢ (piV (univ 1) fun _ => univ 1 : V) :=
    lamV_mem (fun _ _ => univ_mem_univ 0) fun _ _ => IsTy_univ 1
  rw [h] at hf
  have happ := app_mem_piV hf (univ_mem_univ 0)
  rw [app_lamV (univ_mem_univ 0)] at happ
  exact not_mem_self _ happ

end Kernel.Proof.Nbe.BinderTypeObstruction
