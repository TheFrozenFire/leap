import Proof.Nbe.Cache

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- A class that enables reduction is the class of a declaration the world holds. -/
theorem World.ClassIs.decl {W : World} {n c} (h : W.ClassIs n c) :
    ∃ d, W.decl n = some d ∧ classOf (some d) = c := by
  obtain ⟨hc, hne⟩ := h
  rcases hd : W.decl n with _ | d
  · simp [World.cls, hd, classOf] at hc; exact absurd hc.symm hne
  · exact ⟨d, rfl, by simpa [World.cls, hd] using hc⟩

/-- **The class gate.** A head reduction of a constant application fires only
when the constant's recorded class is its current class, which enables
reduction, and that class is the class of the declaration the world holds when
the reduction fires. A stale class recorded before the constant's declaration
is opaque, so it blocks every reduction and changes no result. -/
theorem step_class_gate {W Δ n us c es r}
    (h : Derives W Δ (.step (.neutral (.const n us c) es) r)) :
    W.ClassIs n c ∧ ∃ d, W.decl n = some d ∧ classOf (some d) = c := by
  have of_decl : ∀ {d : DeclInfo}, W.decl n = some d → classOf (some d) = c → c ≠ .Opaque →
      W.ClassIs n c ∧ ∃ d, W.decl n = some d ∧ classOf (some d) = c :=
    fun hd hc hne => ⟨⟨by simp [World.cls, hd, hc], hne⟩, _, hd, hc⟩
  cases h with
  | stepNative hc => exact ⟨hc, hc.decl⟩
  | stepDelta hd hk => exact of_decl hd (by simp [classOf, hk]) (by simp)
  | stepIota hd hk => exact of_decl hd (by simp [classOf, hk]) (by simp)
  | stepQuot _ hc => exact ⟨hc, hc.decl⟩

/-- A constant recorded as opaque never reduces. -/
theorem step_opaque {W Δ n us es r} :
    ¬ Derives W Δ (.step (.neutral (.const n us .Opaque) es) r) :=
  fun h => (step_class_gate h).1.2 rfl

/-- A recorded class that fits one world fits every later world. -/
theorem classFits_replay {W W' : World} (hx : WorldExtends W W') {n c} (h : W.ClassFits n c) :
    W'.ClassFits n c := hx.classFits h

end Kernel.Proof.Nbe
