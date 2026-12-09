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
open Leap.Refinement.Fixpoint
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
  unfold native.Verifier.base at hcall
  obtain ⟨⟨nat, v1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨px, x⟩, v2⟩, hhole, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨zero, v3⟩, hzero, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨lhs, v4⟩, happ, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst1, hx1, hrN⟩ := v_nat (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, hpeq, -, hplt, hrX⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst1 hW1 ⟨List.nodup_nil, by simp⟩ hhole
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨hst3, hx3, hrZ⟩ :=
    v_zero (ps := [px]) (Γ := tele1 P.N) hst2 hW2 ⟨by simp, by simpa using hplt⟩ hzero
  have hW3 := hst2.vworld_mono hW2 hx3
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hrL⟩ :=
    v_app2 hst3 hW3 (cfootprint_of_vext hfoot hx13) hhead (hrX.mono hx3) hrZ happ
  have hW4 := hst3.vworld_mono hW3 hx4
  have hx24 := hx3.trans hx4
  have hplt4 : px.val < v4.next.val := Nat.lt_of_lt_of_le hplt hx24.nextLe
  have htele : VTeles L v4 g K₀ ([(px, nat)] : List (U32 × U32)) (tele1 P.N) :=
    VTeles.snoc VTeles.nil (by simp) hplt4 (hrN.mono ((hx2.trans hx3).trans hx4))
  have hty : VRead L v4 g K₀ ([px] : List U32) (tele1 P.N) nat P.N :=
    VRead.wk (hrN.mono ((hx2.trans hx3).trans hx4)) (by simp) hplt4
  have hxr : VRead L v4 g K₀ ([px] : List U32) (tele1 P.N) x (Model.Native.v (k := 1) 0) := hrX.mono hx24
  cases rhs with
  | none =>
    simp only [lift, bind_ok] at hcall
    obtain ⟨G', hst', hx', hcc⟩ := holds_closedCheck (Γ := tele1 P.N) (T := P.N)
      (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 1) 0) P.Z) (rhsE := Model.Native.v (k := 1) 0)
      hst4 hW4 (by exact htele) (by exact hty) (by exact hrL) (by exact hxr) hcall
    exact ⟨G', hst', ((((hx1.trans hx2).trans hx3).trans hx4).trans hx'), hcc⟩
  | some k =>
    simp only [lift, bind_ok] at hcall
    obtain ⟨⟨rhs1, v5⟩, hlit, hcall⟩ := bind_eq_ok hcall
    obtain ⟨hst5, hx5, hrK⟩ := v_lit (ps := [px]) (Γ := tele1 P.N) hst4 hW4 ⟨by simp, by simpa using hplt4⟩ hlit
    have hW5 := hst4.vworld_mono hW4 hx5
    obtain ⟨G', hst', hx', hcc⟩ := holds_closedCheck (Γ := tele1 P.N) (T := P.N)
      (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 1) 0) P.Z) (rhsE := P.L k.val)
      hst5 hW5 (by exact htele.mono hx5) (by exact hty.mono hx5) (by exact hrL.mono hx5)
      (by exact hrK) hcall
    exact ⟨G', hst', (((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx'), hcc⟩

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
  unfold native.Verifier.succ_succ at hcall
  obtain ⟨⟨nat, v1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨px, x⟩, v2⟩, hh1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨py, y⟩, v3⟩, hh2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨sx, v4⟩, hsx, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨sy, v5⟩, hsy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨lhs, v6⟩, hl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨rhs, v7⟩, hr, hcall⟩ := bind_eq_ok hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨hst1, hx1, hrN⟩ := v_nat (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, -, -, hplt, hrX⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst1 hW1 ⟨List.nodup_nil, by simp⟩ hh1
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨hst3, hx3, -, hpy, hplt2, hrY⟩ :=
    v_hole (ps := ([px] : List U32)) (Γ := tele1 P.N) (D := P.N) hst2 hW2 ⟨by simp, by simpa using hplt⟩ hh2
  have hW3 := hst2.vworld_mono hW2 hx3
  have hpx3 : px.val < v3.next.val := Nat.lt_of_lt_of_le hplt hx3.nextLe
  have hrX3 : VRead L v3 g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx3) hpy hplt2
  obtain ⟨hst4, hx4, hrSX⟩ := v_succ hst3 hW3 hrX3 hsx
  have hW4 := hst3.vworld_mono hW3 hx4
  obtain ⟨hst5, hx5, hrSY⟩ := v_succ hst4 hW4 (hrY.mono hx4) hsy
  have hW5 := hst4.vworld_mono hW4 hx5
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨hst6, hx6, hrL⟩ := v_app2 hst5 hW5 (cfootprint_of_vext hfoot hx15) hhead (hrSX.mono hx5) hrSY hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hrR⟩ := v_app2 hst6 hW6 (cfootprint_of_vext hfoot (hx15.trans hx6)) hhead
    ((hrX3.mono (hx4.trans hx5)).mono hx6) ((hrY.mono ((hx4.trans hx5).trans hx6))) hr
  have hW7 := hst6.vworld_mono hW6 hx7
  have hx37 := (((hx4.trans hx5).trans hx6).trans hx7)
  have hx27 := hx3.trans hx37
  have htele : VTeles L v7 g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) (Nat.lt_of_lt_of_le hplt hx27.nextLe)
      (hrN.mono (hx2.trans hx27))) (by simpa using hpy) (Nat.lt_of_lt_of_le hplt2 hx37.nextLe)
      (VRead.wk (hrN.mono (hx2.trans hx27)) (by simp) (Nat.lt_of_lt_of_le hplt hx27.nextLe))
  have hty7 := hty.mono (hx15.trans (hx6.trans hx7))
  have hpx7 : px.val < v7.next.val := Nat.lt_of_lt_of_le hplt hx27.nextLe
  have hpy7 : py.val < v7.next.val := Nat.lt_of_lt_of_le hplt2 hx37.nextLe
  have hty2 : VRead L v7 g K₀ ([px, py] : List U32) (tele2 P.N P.N) ty (Model.Native.w tyE) :=
    VRead.wk (VRead.wk hty7 (by simp) hpx7) (by simpa using hpy) hpy7
  have hrL7 := hrL.mono hx7
  obtain ⟨G', hst', hx', hcc⟩ := holds_closedCheck (Γ := tele2 P.N P.N) (T := Model.Native.w tyE)
    (lhsE := ap₂ (Model.Native.w hOp) (P.S (Model.Native.v (k := 2) 0)) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1))
    hst7 hW7 (by exact htele) (by exact hty2) (by exact hrL7) (by exact hrR) hcall
  exact ⟨G', hst', (hx15.trans (hx6.trans hx7)).trans hx', hcc⟩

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
