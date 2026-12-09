import Layered.Stateful.Native.Core

/-!
# Native Arithmetic Verifier Bridge — Primitive-Recursive Operations

Mechanical per-operation schema soundness theorems connecting `native.Verifier.{add, sub, beq,
ble, power, shift_left, shift_right}` (`Funs.lean:64227-64516`) to `Model.Native.{AddSchC,
SubSchC, BeqSchC, BleSchC, PowerSchC, ShlSchC, ShrSchC}` (`theory/Model/Native/PrimRec.lean`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Layered.Nbe Layered.Nbe.Physical
open Model.Native

namespace Layered.Stateful.Native

/-- `Verifier.base op rhs`: verifies `∀ x : Nat, op x 0 ≡ rhs(x) : Nat` (`rhs = none` means `x`,
`rhs = some k` means constant literal `k`). -/
theorem verifier_base_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {rhs : Option U32} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hcall : native.Verifier.base v op rhs = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      match rhs with
      | none => ClosedCheck L.E (tele1 P.N) P.N (ap₂ (Model.Native.w hOp) (Model.Native.v 0) P.Z) (Model.Native.v 0)
      | some k => ClosedCheck L.E (tele1 P.N) P.N (ap₂ (Model.Native.w hOp) (Model.Native.v 0) P.Z) (P.L k.val) := by
  sorry

/-- `Verifier.succ_succ op ty`: verifies `∀ a b : Nat, op (succ a) (succ b) ≡ op a b : ty`. -/
theorem verifier_succ_succ_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op ty : U32} {hOp tyE : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hty : VRead L v g K₀ List.nil .nil ty tyE)
    (hcall : native.Verifier.succ_succ v op ty = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (tele2 P.N P.N) (Model.Native.w tyE)
        (ap₂ (Model.Native.w hOp) (P.S (Model.Native.v 0)) (P.S (Model.Native.v 1)))
        (ap₂ (Model.Native.w hOp) (Model.Native.v 0) (Model.Native.v 1)) := by
  sorry

/-- `Verifier.add` (`native.rs:581-595`) yields `Model.Native.AddSchC P hOp`. -/
theorem verifier_add_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hcall : native.Verifier.add v op = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ AddSchC P hOp := by
  sorry

/-- `Verifier.sub` (`native.rs:598-621`) looks up `"Nat.pred"` in `c` and yields
`∃ hPred, SubSchC P hOp hPred`. -/
theorem verifier_sub_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v g K₀ c)
    (hcall : native.Verifier.sub v op c = Result.ok (some (), w)) :
    ∃ G' hPred, VState G' Δ w ∧ VExt v w ∧ SubSchC P hOp hPred := by
  sorry

/-- `Verifier.beq` (`native.rs:671-689`) yields `∃ B, Bl = some B ∧ BeqSchC P B hOp`. -/
theorem verifier_beq_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hcall : native.Verifier.beq v op = Result.ok (some (), w)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ BeqSchC P B hOp := by
  sorry

/-- `Verifier.ble` (`native.rs:692-707`) yields `∃ B, Bl = some B ∧ BleSchC P B hOp`. -/
theorem verifier_ble_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hcall : native.Verifier.ble v op = Result.ok (some (), w)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ BleSchC P B hOp := by
  sorry

/-- `Verifier.power` (`native.rs:625-637`) yields `PowerSchC P hOp hStep unit.val`
(`unit = 0` for `Mul` over `Add`, `unit = 1` for `Pow` over `Mul`). -/
theorem verifier_power_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op step unit : U32} {hOp hStep : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hfootStep : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ step)
    (hheadOp : DenotesHead L op 0 hOp) (hheadStep : DenotesHead L step 0 hStep)
    (hcall : native.Verifier.power v op step unit = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ PowerSchC P hOp hStep unit.val := by
  sorry

/-- `Verifier.shift_left` (`native.rs:640-652`) yields `ShlSchC P hOp hMul`. -/
theorem verifier_shift_left_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op mul : U32} {hOp hMul : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hfootMul : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ mul)
    (hheadOp : DenotesHead L op 0 hOp) (hheadMul : DenotesHead L mul 0 hMul)
    (hcall : native.Verifier.shift_left v op mul = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ ShlSchC P hOp hMul := by
  sorry

/-- `Verifier.shift_right` (`native.rs:655-668`) yields `ShrSchC P hOp hDiv`. -/
theorem verifier_shift_right_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op div : U32} {hOp hDiv : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hfootDiv : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ div)
    (hheadOp : DenotesHead L op 0 hOp) (hheadDiv : DenotesHead L div 0 hDiv)
    (hcall : native.Verifier.shift_right v op div = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ ShrSchC P hOp hDiv := by
  sorry

end Layered.Stateful.Native
