import Proof.Nbe.FrameStoreInvariantBE
import Proof.Nbe.MaskedEnvironmentBE
import Proof.Nbe.PruneMaskBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Related lists have related entries at every occupied index. -/
theorem forall₂_lookup {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) {i : Nat} {x : α} (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ P x y := by
  induction h generalizing i with
  | nil => simp at hx
  | cons hp hs ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero] at hx; cases hx; exact ⟨_, rfl, hp⟩
    | succ i => exact ih hx

/-- Selected indices have their mask rank as their enumeration position. -/
theorem maskIndices_rank {width mask j i : Nat} (h : (maskIndices width mask)[j]? = some i) :
    bitsBelow mask i = j := by
  have hi := List.mem_filter.mp (List.mem_of_getElem? h)
  have atIndex := maskIndices_at (List.mem_range.mp hi.1) hi.2
  apply (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp atIndex).1
    (List.nodup_range.filter _)).mp
  exact atIndex.trans h.symm

/-- Copied mask-selected handles denote exactly their source captures. -/
theorem copied_mask_cell {R : Rd} {env : nbe.EnvId} {σ : CEnv} {width mask : Nat} {values : List nbe.V} {i : Nat}
    (source : EnvRep R env σ)
    (copied : List.Forall₂ (EnvCell R env) (maskIndices width mask) values)
    (hi : i < width) (bit : mask.testBit i = true) :
    ∃ v a, values[bitsBelow mask i]? = some v ∧ σ.cell i = some a ∧ ReadsVal R v a := by
  obtain ⟨v, hv, hc⟩ := forall₂_lookup copied (maskIndices_at hi bit)
  obtain ⟨a, ha, hr⟩ := hc.read source
  exact ⟨v, a, hv, ha, hr⟩

/-- A packed frame whose rank lookups are the copied handles represents the exact masked environment. -/
theorem masked_frame_rep {R R' : Rd} {env : nbe.EnvId} {σ : CEnv} {width mask : Nat}
    {values : List nbe.V} {target : nbe.EnvId} {node : Rd.EnvCore} {fr : nbe.Frame}
    (source : EnvRep R env σ) (growth : StoreExtends R R')
    (copied : List.Forall₂ (EnvCell R env) (maskIndices width mask) values)
    (raw : R'.envAt target = some node) (framed : node.frame ≠ nbe.NONE)
    (frame : R'.s.frames.val[node.frame.val]? = some fr)
    (len : node.len.val = width) (bits : fr.mask.val = mask) (bound : mask < 2^width)
    (subst : R'.SubstReads node.subst σ.subst)
    (lookup : ∀ i v, values[bitsBelow mask i]? = some v → frameValue R'.s fr i = some v) :
    EnvRep R' target (σ.masked width mask) := by
  let cells := (σ.masked width mask).cells
  have length : cells.length = width := by simp [cells, CEnv.masked, CEnv.cells]
  have get : ∀ i, i < width → cells[i]? = some (if mask.testBit i then σ.cell i else none) := by
    intro i hi
    simp [cells, CEnv.masked, CEnv.cells, hi]
  change Reads R' .env target (.mk σ.subst cells)
  apply Reads.frame (cells := cells) raw framed frame (by simpa only [bits, len] using bound) subst
    (by simpa only [len] using length)
  · intro i hi
    rw [length] at hi
    rw [get i hi, bits]
    cases hb : mask.testBit i with
    | false => simp
    | true =>
      obtain ⟨v, a, hv, ha, hr⟩ := copied_mask_cell source copied hi hb
      simp [ha]
  · intro i a hi
    have ib : i < width := by
      have h := (List.getElem?_eq_some_iff.mp hi).1
      simpa only [length] using h
    rw [get i ib] at hi
    have ha := Option.some.inj hi
    split at ha
    · rename_i hb
      obtain ⟨v, b, hv, hc, hr⟩ := copied_mask_cell source copied ib hb
      rw [lookup i v hv]
      rfl
    · cases ha
  · intro i a hi v hv
    have ib : i < width := by
      have h := (List.getElem?_eq_some_iff.mp hi).1
      simpa only [length] using h
    rw [get i ib] at hi
    have ha := Option.some.inj hi
    split at ha
    · rename_i hb
      obtain ⟨v', b, hv', hc, hr⟩ := copied_mask_cell source copied ib hb
      cases hc.symm.trans ha
      cases hv.symm.trans (lookup i v' hv')
      exact hr.mono growth
    · cases ha

/-- Every concrete value in a copied mask comes from an observed source cell. -/
theorem copied_mask_value {R : Rd} {env : nbe.EnvId} {width mask : Nat} {values : List nbe.V} {v : nbe.V}
    (copied : List.Forall₂ (EnvCell R env) (maskIndices width mask) values)
    (hv : v ∈ values) : ∃ i, i < width ∧ mask.testBit i = true ∧
      values[bitsBelow mask i]? = some v ∧ EnvCell R env i v := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨i, hi, hc⟩ := forall₂_lookup copied.flip hj
  have hm := List.mem_filter.mp (List.mem_of_getElem? hi)
  exact ⟨i, List.mem_range.mp hm.1, hm.2, (maskIndices_rank hi) ▸ hj, hc⟩

/-- Capture-origin joins describe exactly the contexts required by the selected handles. -/
def captureOrigin (H : Handles) : List nbe.V → LocalOrigin
  | [] => .independent
  | v :: vs => (H.val v).join (captureOrigin H vs)

/-- A copied environment is usable whenever all copied handles are usable. -/
theorem captureOrigin.allows {H : Handles} {values : List nbe.V} {Δ : Ctx}
    (h : ∀ v ∈ values, (H.val v).Allows Δ) : (captureOrigin H values).Allows Δ := by
  induction values with
  | nil => trivial
  | cons v vs ih => exact LocalOrigin.join_allows (h _ (.head _)) (ih (fun x hx => h x (.tail _ hx)))

/-- Joining selected origins preserves their refinement of the source environment. -/
theorem captureOrigin.refines {H : Handles} {values : List nbe.V} {o : LocalOrigin}
    (h : ∀ v ∈ values, (H.val v).Refines o) : (captureOrigin H values).Refines o := by
  induction values with
  | nil => exact LocalOrigin.Refines.independent o
  | cons v vs ih => exact LocalOrigin.Refines.join (h _ (.head _)) (ih (fun x hx => h x (.tail _ hx)))

/-- Every selected handle is usable wherever their joined origin is usable. -/
theorem captureOrigin.member {H : Handles} {values : List nbe.V} {Δ : Ctx}
    (h : ∀ v ∈ values, (H.val v).Allows Δ) {v : nbe.V} (hv : v ∈ values) :
    (H.val v).Refines (captureOrigin H values) := by
  induction values with
  | nil => cases hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact LocalOrigin.Refines.join_left _ _
    · exact (ih (fun y hy => h y (.tail _ hy)) hv).trans
        (LocalOrigin.Refines.join_right (h x (.head _)) (captureOrigin.allows (fun y hy => h y (.tail _ hy))))

end Kernel.Proof.Nbe
