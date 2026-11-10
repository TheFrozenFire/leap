import Proof.Nbe.SemanticSpec
import Proof.Spec.RecursorIota
import Proof.Spec.BlockRecursorModel

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify

universe v
variable {V : Type v} [SetTheory V]
variable {r : BlockReading} {pre : (Name → Nat) → List Term} {minor : Nat → Nat → Nat}
  {recLeaf : Nat → (Name → Nat) → Term} {cval : Name → (Name → Nat) → V}

theorem spineFit_take_prefix : ∀ (n : Nat) {ρ : Nat → V} {Ds : List Term} {xs : List V},
    SpineFit ρ Ds xs → SpineFit ρ (Ds.take n) (xs.take n)
  | 0, _, _, _, _ => trivial
  | _ + 1, _, [], [], h => h
  | _ + 1, _, [], _ :: _, h => h.elim
  | _ + 1, _, _ :: _, [], h => h.elim
  | n + 1, _, _ :: _, _ :: _, h => ⟨h.1, spineFit_take_prefix n h.2⟩

theorem BlockReading.paramsFit (shape : r.Shape) (preParams : ∀ ψ, (pre ψ).take r.nP = r.params ψ)
    {ψ : Name → Nat} {ρ : Nat → V} {xs : List V} (hxs : SpineFit ρ (pre ψ) xs) :
    SpineFit ρ ((r.data (V := V)).params ψ) (xs.take r.nP) := by
  have h := spineFit_take_prefix r.nP hxs
  rwa [preParams ψ, ← BlockReading.data_params (V := V) shape] at h

/-- **A recursor fires on a constructor application**: at a prefix fitting the recursors' prefix and fields fitting the constructor's stored fields at its parameters, member `c`'s recursor leaf applied to the prefix, the constructor's result indices and the constructor applied to the parameters and fields is the minor applied to the fields and the induction hypotheses. -/
theorem BlockReading.recursorFires (shape : r.Shape) (iota : r.RecursorIota (V := V) pre minor recLeaf)
    (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    (preParams : ∀ ψ, (pre ψ).take r.nP = r.params ψ)
    {ψ : Name → Nat} {ρ : Nat → V} {c : Nat} (hc : c < r.names.length) {j : Nat} {cA : ConstantVal × Nat}
    (hcA : (r.ctors c)[j]? = some cA) {rfs : List RecursiveField} (hrfs : r.RecursiveFieldsOf ψ c j rfs)
    {xs fs : List V} (hxs : SpineFit ρ (pre ψ) xs)
    (hfs : SpineFit (consList (xs.take r.nP) ρ) (r.fields c j ψ) fs) :
    (xs ++ (r.results c j ψ).map (interp V (consList fs (consList (xs.take r.nP) ρ))) ++
        [(xs.take r.nP ++ fs).foldl app (cval cA.1.name ψ)]).foldl app (interp V ρ (recLeaf c ψ))
      = (fs ++ rfs.map (r.ihValue ψ ρ recLeaf xs fs)).foldl app
          (xs.getD (r.nP + r.names.length + minor c j) pt) := by
  have hj : j < (r.ctors c).length := (List.getElem?_eq_some_iff.mp hcA).1
  rw [model.ctor c hc j cA hcA ψ ρ (xs.take r.nP) fs (r.paramsFit shape preParams hxs)
    (by rwa [BlockReading.data_Fss shape hj])]
  exact iota ψ ρ c hc j hj rfs hrfs xs fs hxs hfs

/-- **A K-like recursor fires on every member**: when member `c` has one constructor without fields, at a prefix fitting the recursors' prefix and indices fitting the member's index telescope at its parameters, a member of the family at those indices is the constructor's injection, the indices are its result indices, and the recursor leaf applied to the prefix, the indices and the member is the minor applied to the induction hypotheses. -/
theorem BlockReading.recursorFires_k (shape : r.Shape) (iota : r.RecursorIota (V := V) pre minor recLeaf)
    (model : BlockModelAtValuation cval r.names (r.data (V := V)))
    (preParams : ∀ ψ, (pre ψ).take r.nP = r.params ψ)
    {ψ : Name → Nat} {ρ : Nat → V} {c : Nat} (hc : c < r.names.length) (hone : (r.ctors c).length = 1)
    (hnf : r.fields c 0 ψ = []) {rfs : List RecursiveField} (hrfs : r.RecursiveFieldsOf ψ c 0 rfs)
    {xs is : List V} {major : V} (hxs : SpineFit ρ (pre ψ) xs)
    (his : SpineFit (consList (xs.take r.nP) ρ) (r.indices c ψ) is)
    (hmaj : major ∈ˢ (xs.take r.nP ++ is).foldl app (cval (r.names.getD c .anonymous) ψ)) :
    (xs ++ is ++ [major]).foldl app (interp V ρ (recLeaf c ψ))
      = (rfs.map (r.ihValue ψ ρ recLeaf xs [])).foldl app
          (xs.getD (r.nP + r.names.length + minor c 0) pt) := by
  have hp := r.paramsFit shape preParams hxs
  have his' : SpineFit (consList (xs.take r.nP) ρ) ((r.data (V := V)).IdsM c ψ) is := by
    rwa [BlockReading.data_IdsM shape]
  have hs := (r.data (V := V)).satOfSpine hp
  change major ∈ˢ List.foldl app (cval ((r.data (V := V)).memberName c) ψ) _ at hmaj
  rw [model.leaf c hc ψ ρ _ _ hp his'] at hmaj
  have ht : (r.data (V := V)).tup ψ c is ∈ˢ (r.data (V := V)).idx ψ (consList (xs.take r.nP) ρ) c :=
    tupW_mem his'
  obtain ⟨j, fs, hfit, rfl⟩ := model.cases hs hc ht hmaj
  have hj0 : j = 0 := by have := hfit.1; change j < (r.ctors c).length at this; omega
  subst hj0
  have hj : 0 < (r.ctors c).length := by omega
  have hfs : fs = [] := by
    have h := hfit.2.1
    rw [BlockReading.data_Fss shape hj, hnf] at h
    cases fs with
    | nil => rfl
    | cons => exact h.elim
  subst hfs
  have hres := model.resIdxFit ψ _ hs c hc 0 hfit.1 [] (by rw [BlockReading.data_Fss shape hj, hnf]; trivial)
  have hidx : (r.results c 0 ψ).map (interp V (consList [] (consList (xs.take r.nP) ρ))) = is := by
    rw [BlockReading.data_Ess hj] at hres
    have hlen₁ := hres.length_eq
    have hlen₂ := his'.length_eq
    rw [List.length_map] at hlen₁
    apply List.ext_getElem (by rw [List.length_map]; omega)
    intro l hl₁ hl₂
    have hl : l < ((r.data (V := V)).IdsM c ψ).length := by rw [List.length_map] at hl₁; omega
    have h := hfit.2.2 l hl
    unfold ConLeche.Model.BlockData.tup at h
    rw [BlockReading.data_Ess hj, projS_tupW (model.idxOk ψ _ hs c hc) his' hl] at h
    rw [List.getElem_map, ← List.getD_eq_getElem (d := default), h, List.getD_eq_getElem]
  have h := iota ψ ρ c hc 0 hj rfs hrfs xs [] hxs (by rw [hnf]; trivial)
  rw [hidx] at h
  simpa using h

end Kernel.Proof.ModelConstruction
