import Proof.Nbe.Conversion

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Growing a checking frame preserves the local contexts an origin allows. -/
theorem FrameGrows.allows {Δ Δ'} (h : FrameGrows Δ Δ') (o : LocalOrigin)
    (ho : o.Allows Δ) : o.Allows Δ' := by
  cases o with
  | independent => trivial
  | dependent c => exact h.context.trans ho

/-- A usable existing value remains usable after an engine call. -/
theorem GhostExtends.usableVal {G G' Δ Δ' R v a} (h : GhostExtends G G' R)
    (hf : FrameGrows Δ Δ') (hr : ReadsVal R v a) (hu : G.UsableVal Δ v) :
    G'.UsableVal Δ' v := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Reads.isSome hr)
  unfold Ghost.UsableVal
  rw [h.vals v x hx]
  exact hf.allows _ hu

/-- The parameter and scope components of an origin judgment survive frame growth. -/
theorem AtOrigin.reframe {G o Δ Δ' P} (h : AtOrigin G o Δ P) (hf : FrameGrows Δ Δ') :
    AtOrigin G o Δ' P := by
  intro Δ'' hc ho hp hs
  exact h Δ'' hc ho (hp.trans hf.extends_.params) (hs.trans hf.scope)

/-- A false runtime type-or-literal test excludes exactly the corresponding codes. -/
theorem not_typeOrLit {names} {view : nbe.View} {v a}
    (ha : ReadsVal ⟨names, view.s⟩ v a)
    (hc : nbe.View.is_type_or_literal view v = ok false) : ¬ IsTypeOrLit a := by
  cases ha with
  | neutral | lam | unused => exact not_false
  | pi hs | lamType hs | sort hs | nat hs | str hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    have hv := view_val_of_slot view v slot hslot
    simp only [nbe.View.is_type_or_literal, hv, hval, bind_ok] at hc
    simp at hc

end Kernel.Proof.Nbe
