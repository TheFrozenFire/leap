import Proof.Nbe.ApplyBE
import Proof.Nbe.NatPrimitiveBE
import Proof.Nbe.NamedPrimitiveBE
import Proof.Nbe.NeutralPrimitiveBE
import Proof.Nbe.StringSupportBE
import Proof.Nbe.StructuralNames
import Proof.Nbe.NeedsBC
import Proof.Nbe.ReductionIotaChoices

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Numeral expansion constructs the zero head or a successor applied to the predecessor. -/
theorem NeedsBC.natConstructor_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.NatConstructorSpec W names := by
  intro self v out hc G Δ a hi hv hb hu
  unfold nbe.Engine.nat_constructor at hc
  obtain ⟨view, hview, hc⟩ := bind_eq_ok hc
  obtain ⟨o, ho, hc⟩ := bind_eq_ok hc
  have hnat := nat_value_spec hview hv ho
  cases o with
  | none => simp [core.option.Option.unwrap] at hc
  | some n =>
    have heq := hnat.1 n rfl
    subst a
    simp only [core.option.Option.unwrap, ofOption, bind_ok,
      num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone,
      num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero] at hc
    split at hc
    · rename_i hz
      have hz : n.val = 0 := of_decide_eq_true hz
      obtain ⟨r, hk, hc⟩ := bind_eq_ok hc
      cases r with
      | Err err =>
        cases Result.ok_injective hc
        exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h => by cases h⟩
      | Ok z =>
        simp only [lift, bind_ok] at hc
        obtain ⟨⟨result, en⟩, hn, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        have hknown := hi.world.string_known hview hk
        rw [← hi.world.known] at hknown
        obtain ⟨G1, Δ1, hg, hf, hi1, hx, hq⟩ := NeedsBE.named_spec W names self z _ result en hn
          G Δ [] hi (hi.world.declaredName hknown.2) .nil
        refine ⟨G1, Δ1, hg, hf, hi1, hx, fun r hr => ?_⟩
        cases hr
        obtain ⟨code, hcode, hclosed, horigin, hnamed⟩ := hq result rfl
        refine ⟨code, hcode, fun k _ => hclosed k, ?_, fun _ _ _ _ _ => ?_⟩
        · rw [horigin]; exact .independent _
        · simpa only [hz, NatCtor] using (show ∃ z, W.Known W.known.nat_zero z ∧ W.Named z [] code from ⟨z, hknown, hnamed⟩)
    · rename_i hnz
      have hnz : n.val ≠ 0 := by simpa using hnz
      have hpos : 1 ≤ n.val := by omega
      obtain ⟨r, hk, hc⟩ := bind_eq_ok hc
      cases r with
      | Err err =>
        cases Result.ok_injective hc
        exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h => by cases h⟩
      | Ok s =>
        simp only [lift, bind_ok] at hc
        obtain ⟨⟨succ, en1⟩, hs, hc⟩ := bind_eq_ok hc
        simp only [num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one,
          num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub_spec, hpos, ite_true, bind_ok] at hc
        obtain ⟨⟨pred, en2⟩, hp, hc⟩ := bind_eq_ok hc
        obtain ⟨⟨result, en3⟩, ha, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        have hknown := hi.world.string_known hview hk
        rw [← hi.world.known] at hknown
        obtain ⟨G1, Δ1, hg1, hf1, hi1, hx1, hq1⟩ := NeedsBE.named_spec W names self s _ succ en1 hs
          G Δ [] hi (hi.world.declaredName hknown.2) .nil
        obtain ⟨scode, hscode, hclosed, hsorigin, cls, hfit, hshape⟩ := hq1 succ rfl
        subst scode
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩ := NeedsBE.nat_spec W names en1 _ pred en2 hp G1 Δ1 hi1
        obtain ⟨hpred, hporigin⟩ := hq2 pred rfl
        have hso : G2.handles.val succ = .independent := by
          rw [hg2.val_of_reads hscode]; exact hsorigin
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hx3, hq3⟩ := NeedsBE.neutralApp_spec W names en2 succ (.App pred) result en3 ha
          G2 Δ2 (.const s [] cls) [] (.app (.nat (n.val - 1))) .independent hi2
          (hscode.mono hx2) (.app hpred) trivial (by rw [hso]; exact .refl _)
          (fun av hav => by cases hav; rw [hporigin]; exact .refl _)
        refine ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hx2) hx1, hf1.trans (hf2.trans hf3), hi3,
          hx1.trans (hx2.trans hx3), fun r hr => ?_⟩
        cases hr
        obtain ⟨hresult, horigin⟩ := hq3 result rfl
        refine ⟨_, hresult, fun _ _ => by simp [CVal.Below, CHead.Below, CElim.BelowAll],
          horigin.trans (.independent _), fun _ _ _ _ _ => ?_⟩
        obtain ⟨k, hnk⟩ := Nat.exists_eq_succ_of_ne_zero hnz
        exact hnk ▸ ⟨s, cls, hknown, hfit, by simp⟩

end Kernel.Proof.Nbe
