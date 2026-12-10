import Layered.Check.WorkerEpilogue
import Layered.Check.InputNewWorld
import Layered.Check.WorkerCalls
import Layered.Builtins.Validate
import Layered.Check.CheckSoundness
import Layered.Check.DeclStreamSoundness
import Layered.Check.GenerateInner
import Layered.Nbe.Sound.NatOpEquations
import Layered.Check.KernelConsistent

/-!
# Checking-result conclusions and iterator facts for `parse.rs`

`DeclMetaleanSound`, the closed `Metalean` typing and `EnvWF` conclusion of a checked declaration, and `all_true`, the
`Iterator::all` fact the settlement code reads.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable denoteCoord ExprDenotes fixedSpellings
   litC litN)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- Closed `Metalean` typing and single-step `EnvWF` soundness conclusion for a checked declaration
`(d, value, thm)` at world `W` and generation context `g`. -/
abbrev DeclMetaleanSound (W : World) (g : GenContextC) (d : env.Decl)
    (value : Option U32) (thm : Bool) : Prop :=
  ∀ (L : LogicalWorld),
    WorldAgreesC W g (DeclInputNames W d value) L →
    L.ps = d.params.val → L.unsafe_ = false →
    ∃ (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes d.ty ty' ∧
      (L.E[.nil] ⊢ ty' : .sort lv) ∧
      (thm = true → lv = .zero) ∧
      EnvWF (L.E.snoc (.axiom ty')) ∧
      (∀ ty₂ : Expr L.ζ L.ps.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) d.ty ty₂ →
        L.E[.nil] ⊢ ty' ≡ ty₂ : .sort lv) ∧
      (∀ v, value = some v →
        ∃ v' : Expr L.ζ L.ps.length 0,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v' ∧
          ExprProjTeleOK L.E L.B L.nodes v v' ∧
          (L.E[.nil] ⊢ v' : ty') ∧
          EnvWF (L.E.snoc (.def ty' v')) ∧
          EnvWF (L.E.snoc (.opaque ty')) ∧
          (∀ v₂ : Expr L.ζ L.ps.length 0,
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) v v₂ →
            L.E[.nil] ⊢ v' ≡ v₂ : ty'))

/-- Dual of `Iter.any_false`: `StdModel.all` with a stateless predicate answering `true` only on
elements satisfying `Q` returns `true` only when every remaining element satisfies `Q`. -/
theorem all_true {I P T : Type} {it : core.iter.traits.iterator.Iterator I T} {rest : I → List T}
    (hit : NextPops it.next rest) {pred : core.ops.function.FnMut P T Bool} {Q : T → Prop} {p0 : P}
    (hq : ∀ x b p', pred.call_mut p0 x = Result.ok (b, p') → p' = p0 ∧ (b = true → Q x)) :
    ∀ (self : I) (p : P) (r : I), StdModel.all it pred self p = Result.ok (true, r) → p = p0 →
      ∀ x ∈ rest self, Q x := by
  partial_induct StdModel.all
  intro loop ih self p r h hp x hx
  subst hp
  beta_reduce at h
  obtain ⟨⟨item, self1⟩, hn, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := hit _ _ _ hn
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases hr : rest self with
  | nil => rw [hr] at hx; cases hx
  | cons y ys =>
    rw [hr] at ho hrest hx
    simp only [List.head?_cons] at ho
    subst ho
    simp only [List.tail_cons] at hrest
    dsimp only at h
    obtain ⟨⟨keep, p1⟩, hk, h⟩ := bind_eq_ok h
    obtain ⟨rfl, hQ⟩ := hq y keep p1 hk
    cases keep with
    | false => simp [Aeneas.Std.uncurry_apply_pair] at h
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hQ rfl
      · exact ih _ _ _ h rfl x (by rw [hrest]; exact hx)

end Layered.Check
