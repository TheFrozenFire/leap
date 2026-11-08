import Proof.Nbe.ApplyBE
import Proof.Nbe.PrefixSupportBE
import Proof.Nbe.FootprintNeedsBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Concatenating elimination lists preserves their common local prefix. -/
theorem CElim.LocalPrefixAll.append {W n xs ys} (hx : CElim.LocalPrefixAll W n xs)
    (hy : CElim.LocalPrefixAll W n ys) : CElim.LocalPrefixAll W n (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih => cases x with
    | app a => exact ⟨hx.1, ih hx.2⟩
    | proj k i => exact ih hx

/-- Single application preserves the local prefix through beta reduction and neutral interning. -/
theorem apply_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hnat : NeedsBE.NatSpec W names) (hneutral : NeedsBE.NeutralAppSpec W names)
    (hnatfp : NeedsBE.NatFootprintSpec) (hneutralfp : NeedsBE.NeutralAppFootprintSpec) :
    Contract.apply_footprint W names (Proof.Core.body fs) := by
  intro self f arg out h G Δ a b hinv ha hb hba hbb huf hub n hp hap hbp
  let o := G.pairOrigin f arg
  have huo : o.Allows Δ := LocalOrigin.join_allows huf hub
  have hof : (G.handles.val f).Refines o := LocalOrigin.Refines.join_left _ _
  have hoa : (G.handles.val arg).Refines o := LocalOrigin.Refines.join_right huf hub
  dsimp only [Proof.Core.apply, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hslot := view_val_slot (names := names) hv hn
  have neutral : ∀ hd sp, node = .Neutral hd sp →
      (do let (v, self1) ← nbe.Engine.neutral_app self f (.App arg)
          ok (core.result.Result.Ok v, self1)) = ok out → PrefixPost W names n self out := by
    intro hd sp he hcall
    subst node
    obtain ⟨ch, es, rfl, hhead, hsp⟩ := ha.neutral_inv hslot
    obtain ⟨⟨v, self1⟩, happ, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    obtain ⟨G1, Δ1, hg, hf, hinv1, hx, hq⟩ :=
      hneutral self f (.App arg) v self1 happ G Δ ch es (.app b) o hinv ha (.app hb)
        huo hof (by intro v he; cases he; exact hoa)
    obtain ⟨hr, hu⟩ := hq v rfl
    exact ⟨(hneutralfp _ _ _ _ _ happ).mono (Nat.zero_le n), hinv1.prefixes,
      fun r he => by cases he; exact ⟨_, hr, hap.1, hap.2.append ⟨hbp, trivial⟩⟩⟩
  cases node with
  | Neutral hd sp =>
    dsimp only at h
    cases hd with
    | Const k levels cls =>
      dsimp only at h
      by_cases hsp0 : sp = 0#u32
      · subst sp
        simp only at h
        cases cls with
        | Constructor =>
          obtain ⟨isSucc, hsucc, h⟩ := bind_eq_ok h
          cases isSucc with
          | false => exact neutral _ _ rfl h
          | true =>
            obtain ⟨view2, hv2, h⟩ := bind_eq_ok h
            obtain ⟨nat, hvalue, h⟩ := bind_eq_ok h
            cases nat with
            | none => exact neutral _ _ rfl h
            | some num =>
              obtain ⟨nat2, hvalue2, h⟩ := bind_eq_ok h
              have heq : nat2 = some num := by rw [hvalue] at hvalue2; exact Result.ok_injective hvalue2.symm
              subst nat2
              obtain ⟨num2, hunwrap, h⟩ := bind_eq_ok h
              cases Result.ok_injective hunwrap
              obtain ⟨one, hone, h⟩ := bind_eq_ok h
              cases Result.ok_injective hone
              obtain ⟨sum, hsum, h⟩ := bind_eq_ok h
              cases Result.ok_injective hsum
              obtain ⟨⟨v, self1⟩, hmake, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              obtain ⟨G1, Δ1, hg, hf, hinv1, hx, hq⟩ := hnat _ _ _ _ hmake G Δ hinv
              obtain ⟨hr, hu⟩ := hq v rfl
              exact ⟨(hnatfp _ _ _ _ hmake).mono (Nat.zero_le n), hinv1.prefixes,
                fun r he => by cases he; exact ⟨_, hr, trivial⟩⟩
        | _ => exact neutral _ _ rfl h
      · simp only [hsp0] at h
        split at h
        · contradiction
        · exact neutral _ _ rfl h
    | _ => exact neutral _ _ rfl h
  | Lam d env body =>
    obtain ⟨τ, rfl, henv⟩ := ha.lam_inv hslot
    obtain ⟨hdp, hτp, hbodyp⟩ := hap
    obtain ⟨hol, hfree⟩ := hinv.handles.lam_parts hslot
    obtain ⟨⟨env1, self1⟩, hext, h⟩ := bind_eq_ok h
    obtain ⟨hx1, hok1, hr1, -, -, envs, ext, rfl, hold, hnew, hext1, hret⟩ :=
      extend_spec names self env arg env1 self1 τ b hinv.store.extended hext henv hb
    obtain ⟨G1, hinv1, hg1, -, -, -, huenv1, href1⟩ :=
      hinv.extend hx1 hok1 ((extend_clearable hinv.clearable hext).extended) hold hnew hext1 hret henv.isSome hb.isSome (hol _ huf) hub
    exact ih.eval_footprint _ env1 body out h G1 Δ (τ.push b) hinv1 hr1 (hba.push hbb) huenv1
      ((hinv.termScopes.closures f _ hslot huf).2) n (hp.transfer hx1 rfl rfl) hbodyp (hτp.push hbp)
  | _ =>
    obtain ⟨err, herr, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨.refl _ _, hp, fun _ h => by cases h⟩

end Kernel.Proof.Nbe
