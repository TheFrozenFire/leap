import Proof.Nbe.ConversionEffects
import Proof.Nbe.NeedsBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A positive runtime Π test identifies a Π code. -/
theorem isPi_of_test {names} {view : nbe.View} {p P}
    (hr : ReadsVal ⟨names, view.s⟩ p P)
    (h : nbe.View.is_pi view p = ok true) : IsPi P := by
  cases hr with
  | pi | lamType => trivial
  | neutral hs | lam hs | sort hs | nat hs | str hs | unused hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hs
    simp only [nbe.View.is_pi, view_val_of_slot view p slot hslot, hval, bind_ok] at h
    simp at h

/-- A one-bit signature update marks precisely its argument index. -/
theorem signature_shift_bit {k : U32} {bit : U64} (hk : k.val < 64)
    (h : 1#u64 <<< k = ok bit) (i : Nat) : bit.val.testBit i = true → i = k.val := by
  have hs := U64.ShiftLeft_spec 1#u64 k hk
  rw [h, WP.spec_ok] at hs
  have hv : bit.val = 2 ^ k.val := by
    rw [hs.1, show (1#u64 : U64).val = 1 from rfl, Nat.one_shiftLeft,
      show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits],
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)]
  intro hi
  have he : k.val = i := by simpa [hv, Nat.testBit_two_pow] using hi
  exact he.symm

/-- Telescope scanning derives a certificate for every proof-argument bit;
 the binder and zero-level comparison supply their primitive specifications. -/
theorem telescope_signature_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hZero : NeedsBC.LevelEqZeroSpec W names)
    (hUnder : NeedsBC.TelescopeBinderSpec W names fs) :
    Contract.telescope_signature W names (Proof.Core.body fs) := by
  intro self t k out h G Δ T hi ht hb hu
  dsimp only [Proof.Core.telescope_signature, Proof.Core.body] at h
  simp only [nbe.Signature.Insts.CoreDefaultDefault.default,
    core.default.DefaultU64.default, bind_ok] at h
  split at h
  · cases Result.ok_injective h
    refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, StoreExtends.refl _, ?_⟩
    intro sig hr i hlt hbit
    cases hr
    change (0 : Nat).testBit i = true at hbit
    simp at hbit
  · rename_i hk
    have hk64 : k.val < 64 := by scalar_tac
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.type_level self t _ hc1 G Δ T hi ht hb hu
    cases r1 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
    | Ok lev =>
      obtain ⟨u, hlu, -⟩ := hq1 lev rfl
      obtain ⟨⟨b, en2⟩, hc2, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, -⟩ := hZero en1 lev b en2 hc2 G1 Δ1 u hi1 hlu
      have hg02 := hg1.trans hg2 hs1
      have hf02 := hf1.trans hf2
      have hs02 := hs1.trans hs2
      obtain ⟨⟨en3, sig1⟩, hpre, h⟩ := bind_eq_ok h
      have hpre' : en3 = en2 ∧ sig1.argument_props = 0#u64 := by
        split at hpre
        · obtain ⟨bit, -, hpre⟩ := bind_eq_ok hpre
          obtain ⟨known, -, hpre⟩ := bind_eq_ok hpre
          obtain ⟨proofs, -, hpre⟩ := bind_eq_ok hpre
          cases Result.ok_injective hpre
          exact ⟨rfl, rfl⟩
        · obtain ⟨positive, -, hpre⟩ := bind_eq_ok hpre
          obtain ⟨sig', hp, hpre⟩ := bind_eq_ok hpre
          cases Result.ok_injective hpre
          refine ⟨rfl, ?_⟩
          split at hp
          · obtain ⟨bit, -, hp⟩ := bind_eq_ok hp
            obtain ⟨known, -, hp⟩ := bind_eq_ok hp
            cases Result.ok_injective hp
            rfl
          · cases Result.ok_injective hp
            rfl
      obtain ⟨hen3, hsig1⟩ := hpre'
      subst en3
      obtain ⟨⟨r4, en4⟩, hc4, h⟩ := bind_eq_ok h
      obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := ih.whnf en2 t _ hc4 G2 Δ2 T hi2
        (ht.mono hs02) (by rw [hf02.depth]; exact hb) (hg02.usableVal hf02 ht hu)
      have hg04 := hg02.trans hg4 hs02
      have hf04 := hf02.trans hf4
      have hs04 := hs02.trans hs4
      cases r4 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G4, Δ4, hg04, hf04, hi4, hs04, fun _ hr => by cases hr⟩
      | Ok p =>
        obtain ⟨P, hp, hscP, huP, hatP⟩ := hq4 p rfl
        obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (Reads.isSome ht)
        rw [hg02.vals t tv htv] at huP hatP
        obtain ⟨view, hv, h⟩ := bind_eq_ok h
        cases Result.ok_injective hv
        obtain ⟨isPi, hcPi, h⟩ := bind_eq_ok h
        cases isPi with
        | false =>
          cases Result.ok_injective h
          refine ⟨G4, Δ4, hg04, hf04, hi4, hs04, ?_⟩
          intro sig hr i hlt hbit
          cases hr
          rw [hsig1] at hbit
          change (0 : Nat).testBit i = true at hbit
          simp at hbit
        | true =>
          have hpi : IsPi P := isPi_of_test hp hcPi
          obtain ⟨⟨r5, en5⟩, hc5, h⟩ := bind_eq_ok h
          obtain ⟨G5, Δ5, hg5, hf5, hi5, hs5, hq5⟩ := ih.lam_domain en4 p _ hc5 G4 Δ4 P hi4 hp
            (by rw [hf04.depth]; exact hscP Δ.depth hb) (huP Δ4 (hf04.allows _ hu))
          have hg05 := hg04.trans hg5 hs04
          have hf05 := hf04.trans hf5
          have hs05 := hs04.trans hs5
          cases r5 with
          | Err err =>
            cases Result.ok_injective h
            exact ⟨G5, Δ5, hg05, hf05, hi5, hs05, fun _ hr => by cases hr⟩
          | Ok dom =>
            obtain ⟨D, hd, hscD, huD, hatD⟩ := hq5 dom rfl
            obtain ⟨⟨r6, en6⟩, hc6, h⟩ := bind_eq_ok h
            obtain ⟨G6, Δ6, hg6, hf6, hi6, hs6, hq6⟩ := ih.type_level en5 dom _ hc6 G5 Δ5 D hi5 hd
              (by rw [hf5.depth, hf04.depth]; exact hscD Δ.depth (hscP Δ.depth hb))
              (huD Δ5 (hf5.allows _ (huP Δ4 (hf04.allows _ hu))))
            have hg06 := hg05.trans hg6 hs05
            have hf06 := hf05.trans hf6
            have hs06 := hs05.trans hs6
            cases r6 with
            | Err err =>
              cases Result.ok_injective h
              exact ⟨G6, Δ6, hg06, hf06, hi6, hs06, fun _ hr => by cases hr⟩
            | Ok dl =>
              obtain ⟨ud, hld, hatL⟩ := hq6 dl rfl
              obtain ⟨⟨isProp, en7⟩, hc7, h⟩ := bind_eq_ok h
              obtain ⟨G7, Δ7, hg7, hf7, hi7, hs7, hq7⟩ := hZero en6 dl isProp en7 hc7 G6 Δ6 ud hi6 hld
              have hg07 := hg06.trans hg7 hs06
              have hf07 := hf06.trans hf7
              have hs07 := hs06.trans hs7
              obtain ⟨sig2, hcSig, h⟩ := bind_eq_ok h
              have hsig2 : ∀ i, sig2.argument_props.val.testBit i = true → isProp = true ∧ i = k.val := by
                split at hcSig
                · rename_i heq
                  obtain ⟨bit, hbit, hcSig⟩ := bind_eq_ok hcSig
                  obtain ⟨props, hprops, hcSig⟩ := bind_eq_ok hcSig
                  cases Result.ok_injective hcSig
                  simp only [lift] at hprops
                  cases Result.ok_injective hprops
                  intro i hb
                  rw [hsig1, UScalar.val_or] at hb
                  simp only [show (0#u64 : U64).val = 0 from rfl, Nat.zero_or] at hb
                  exact ⟨heq, signature_shift_bit hk64 hbit i hb⟩
                · cases Result.ok_injective hcSig
                  intro i hb
                  rw [hsig1] at hb
                  change (0 : Nat).testBit i = true at hb
                  simp at hb
              obtain ⟨⟨r8, en8⟩, hc8, h⟩ := bind_eq_ok h
              have hs47 := hs5.trans (hs6.trans hs7)
              have hg47 := hg5.trans (hg6.trans hg7 hs6) hs5
              have hf47 := hf5.trans (hf6.trans hf7)
              have hg57 := hg6.trans hg7 hs6
              obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hp)
              obtain ⟨dv, hdv⟩ := Option.isSome_iff_exists.mp (Reads.isSome hd)
              have huP7 : UsableBy (G.handles.val t) (G7.handles.val p) := by
                rw [hg47.vals p pv hpv]; exact huP
              have huD7 : UsableBy (G.handles.val t) (G7.handles.val dom) := by
                rw [hg57.vals dom dv hdv]; exact huD.trans huP
              have hpair : (G7.pairOrigin p dom).Refines (G.handles.val t) :=
                LocalOrigin.Refines.join huP7 huD7
              obtain ⟨G8, Δ8, hg8, hf8, hi8, hs8, hq8⟩ :=
                hUnder ih.telescope_signature_closure_call_once en7 dom p k _ hc8 G7 Δ7 P D hi7
                  (hp.mono hs47) (hd.mono (hs6.trans hs7))
                  (by rw [hf07.depth]; exact hscP Δ.depth hb)
                  (by rw [hf07.depth]; exact hscD Δ.depth (hscP Δ.depth hb))
                  (huP7 Δ7 (hf07.allows _ hu)) (huD7 Δ7 (hf07.allows _ hu))
              have hg08 := hg07.trans hg8 hs07
              have hf08 := hf07.trans hf8
              have hs08 := hs07.trans hs8
              cases r8 with
              | Err err =>
                cases Result.ok_injective h
                exact ⟨G8, Δ8, hg08, hf08, hi8, hs08, fun _ hr => by cases hr⟩
              | Ok tail =>
                obtain ⟨props, hprops, h⟩ := bind_eq_ok h
                obtain ⟨known, -, h⟩ := bind_eq_ok h
                obtain ⟨proofs, -, h⟩ := bind_eq_ok h
                cases Result.ok_injective h
                simp only [lift] at hprops
                cases Result.ok_injective hprops
                refine ⟨G8, Δ8, hg08, hf08, hi8, hs08, ?_⟩
                intro sig hr i hlt hbit Δ'' hcur ho
                cases hr
                simp only [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true] at hbit
                have hP := ((hatP.evidence trivial).grow hg47.locals).grow hg8.locals
                have hD := (((hatD.evidence trivial).grow hg57.locals).grow hg8.locals).restrict huP
                rcases hbit with hhere | htail
                · obtain ⟨hprop, rfl⟩ := hsig2 i hhere
                  have hzero := hq7 isProp rfl hprop
                  have hlevel := (((hatL.evidence trivial).grow hg7.locals).grow hg8.locals).restrict
                    (huD.trans huP)
                  exact .teleHere (hP Δ'' hcur ho) hpi (hD Δ'' hcur ho) (hlevel Δ'' hcur ho) hzero
                · obtain ⟨x, B, hpf, hdf, hinst, htele⟩ := hq8 tail rfl i hlt htail Δ'' hcur (hpair Δ'' ho)
                  exact .teleNext (hP Δ'' hcur ho) hpi (hD Δ'' hcur ho) hpf hdf hinst htele

end Kernel.Proof.Nbe
