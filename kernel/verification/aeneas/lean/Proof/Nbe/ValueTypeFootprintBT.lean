import Proof.Nbe.StringTypeFootprintBT
import Proof.Nbe.SpineFootprintBT
import Proof.Nbe.TypeLevelFootprintBT
import Proof.Nbe.PrefixOrigin
import Proof.Nbe.NeedsBE
import Proof.Nbe.NamedPrimitiveBE
import Proof.Nbe.SortPrimitiveBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem value_type_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hnamed : NamedEmptyBT W names)
    (memos : ∀ G Δ en, Inv W G Δ names en → MemoPrefixes W (Rd.ofEngine names en))
    (spine : SpineTypeFootprintContractBT W names false (fun self h sp =>
      Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once fs (h, sp) self))
    (level : ScalarFootprintContract W names (Proof.Core.type_level fs))
    (string : StringTypeFootprintContractBT W names (Proof.Core.string_type fs)) :
    ValFootprintContract W names (Proof.Core.value_type (Proof.Core.body fs)) := by
  intro self v out h G Δ a hinv ha hb hu n prefixes within
  dsimp only [Proof.Core.value_type, Proof.Core.body] at h
  obtain ⟨view0, hview0, h⟩ := bind_eq_ok h
  obtain ⟨slot, hslot, h⟩ := bind_eq_ok h
  have ha0 := ha
  cases ha with
  | @neutral _ hhead sp ch es hv hh hsp =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    dsimp only at h
    split at h
    ·
      have he := Reads.functional hsp Reads.nil
      subst es
      exact ih.head_type_footprint self hhead out h G Δ ch v hinv hh hb (hinv.slotOriginsBT hv).2.2 hu n prefixes within.1
    · obtain ⟨found, hget, h⟩ := bind_eq_ok h
      have hlookup := get_valueBT hget
      cases found with
      | some t =>
        cases Result.ok_injective h
        exact ⟨.refl _ _, prefixes, fun _ he => by cases he; exact ((memos G Δ self hinv).types v t hlookup).replay ha0 within⟩
      | none =>
        obtain ⟨⟨r, en⟩, hguard, h⟩ := bind_eq_ok h
        have safeGuard : PrefixPost W names n self (r, en) := by
          unfold nbe.Engine.guarded at hguard
          obtain ⟨depth, _, guarded⟩ := bind_eq_ok hguard
          split at guarded
          · obtain ⟨_, _, guarded⟩ := bind_eq_ok guarded
            obtain ⟨_, _, guarded⟩ := bind_eq_ok guarded
            obtain ⟨_, _, guarded⟩ := bind_eq_ok guarded
            cases Result.ok_injective guarded
            exact ⟨.refl _ _, prefixes, fun _ he => by cases he⟩
          · obtain ⟨⟨result, engine⟩, callback, guarded⟩ := bind_eq_ok guarded
            obtain ⟨_, _, guarded⟩ := bind_eq_ok guarded
            cases Result.ok_injective guarded
            exact spine _ hhead sp _ callback G Δ v ch es (hinv.recursionDepth depth) hv hh hsp hb hu n prefixes within
        have hpost : EnginePost W names G Δ self (r, en) (fun Δ' G' =>
            ValOut (CVal.neutral ch es).Below (G.handles.val v)
              (fun Δ'' T => VTypeD W Δ'' .io (.neutral ch es) T) Δ' G') := by
          apply guarded_postBT hinv hguard
          intro depth out hc
          exact (ih.value_type_closure_call_once.exact) _ hhead sp out hc G Δ v ch es
            (hinv.setDepthBT depth) hv hh hsp hb hu
        obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hpost
        cases r with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨safeGuard.1, safeGuard.2.1, fun _ h => by cases h⟩
        | Ok t =>
          obtain ⟨T, hT, hsc, huse, hat⟩ := hq1 t rfl
          obtain ⟨⟨old, types⟩, hins, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hs2 := types_store_extendsBT (Rd.ofEngine names en) types
          exact ⟨safeGuard.1, safeGuard.2.1.transfer hs2 rfl rfl, fun r hr => (safeGuard.2.2 r hr).mono hs2⟩
  | @lam _ dom env body σ hv henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨henvSome, hrefenv, hfree⟩ := hinv.slotOriginsBT hv
    obtain ⟨⟨r, en1⟩, hdom, h⟩ := bind_eq_ok h
    obtain ⟨foot1, prefixes1, result1⟩ := ih.lam_domain_footprint self v _ hdom G Δ _ hinv ha0 hb hu n prefixes within
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.lam_domain self v _ hdom G Δ _ hinv ha0 hb hu
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | Ok d =>
      obtain ⟨D, hD, hscD, huD, hatD⟩ := hq1 d rfl
      obtain ⟨D', hD', withinD⟩ := result1 d rfl
      cases Reads.functional hD' hD
      have henv1 := henv.mono hs1.toStoreExtends
      have hrefenv1 : (G1.handles.env env).Refines (G.handles.val v) := by
        rw [hg1.envBT henv]
        exact hrefenv
      have hud : G1.UsableVal Δ1 d := huD _ (LocalOrigin.allows_frameBT hu hf1)
      have hue : G1.UsableEnv Δ1 env := hrefenv1 _ (LocalOrigin.allows_frameBT hu hf1)
      obtain ⟨⟨t, en2⟩, hp, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := pushLamType_of_invBT W names en1 d env body t en2 G1 Δ1 D σ hp hi1
        hD henv1 (hscD _ (hf1.depth ▸ hb)) (hf1.depth ▸ hb) hud hue (by rw [hf1.termLocals]; exact (hinv.termScopes.closures v _ hv hu).2) (hinv.termRoots.slots v _ hv).2
      obtain ⟨T, hT, hscT, huT, hatT⟩ := hq2 t rfl
      have ho : (((G1.handles.val d).join (G1.handles.env env)).join (termOrigin W Δ1 body)).Refines
          (G.handles.val v) := LocalOrigin.Refines.join
        (LocalOrigin.Refines.join huD hrefenv1)
        (termOrigin_refines (LocalOrigin.allows_frameBT hu hf1) (fun hf => hfree (Or.inr hf)))
      have he := (hatT.restrict ho).here hi2.current (LocalOrigin.allows_frameBT hu (hf1.trans hf2))
      subst T
      obtain ⟨_, _, _, rfl⟩ := push_structure hp
      exact ⟨foot1, hi2.prefixes, fun r hr => by cases hr; exact ⟨_, hT, withinD, within.2.1, within.2.2⟩⟩
  | sort hv hl =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨⟨l, u'⟩, hsucc, h⟩ := bind_eq_ok h
    obtain ⟨hi1, hs1, hlu⟩ := (universeConstructors_of_invBT W names).1 self _ l u' G Δ _ hsucc hinv hl
    obtain ⟨⟨t, en⟩, hs, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have noLocals := (NeedsBE.sort_spec W names) _ l t en hs G Δ _ hi1 hlu
    obtain ⟨G1, Δ1, hg1, hf1, hi2, hs2, hq2⟩ := sortValue_of_invBT W names _ l t en G Δ _ hs hi1 hlu
    obtain ⟨T, hT, hscT, huT, hatT⟩ := hq2 t rfl
    have he := hatT.here hi2.current trivial
    subst T
    exact ⟨(LocalFootprint.of_eq rfl).trans (noLocals.2.mono (Nat.zero_le n)), hi2.prefixes,
      fun r hr => by cases hr; exact ⟨_, hT, trivial⟩⟩
  | nat hv hn =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨r, hk, h⟩ := bind_eq_ok h
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩
    | Ok constant =>
      have hkn := (knownConstant_of_worldBT W names) self view self.known.nat _ constant G Δ hv1 hk hinv
      have hkn' : W.Known W.known.nat constant := by simpa only [hinv.world.known] using hkn
      obtain ⟨levels, he, h⟩ := bind_eq_ok h
      have hempty : levels.val = [] := by
        simp only [lift, Array.to_slice, Std.Array.empty] at he
        cases Result.ok_injective he
        rfl
      obtain ⟨⟨t, en⟩, hnamedCall, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have noLocals := NeedsBE.namedFootprint_spec self constant levels t en hnamedCall
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hnamed self constant levels t en G Δ hnamedCall hempty hinv (hinv.world.declaredName hkn'.2)
      obtain ⟨T, hT, hsc, hut, hat⟩ := hq1 t rfl
      exact ⟨noLocals.mono (Nat.zero_le n), hi1.prefixes, fun r hr => by
        cases hr
        exact ⟨T, hT, hT.independentPrefix hi1.handles (LocalOrigin.refines_independentBT Δ1 hut) n⟩⟩
  | str hv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    exact string false self v out h G Δ _ hinv ha0 hu n prefixes
  | unused hv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨err, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩
  | pi hv henv | lamType hv hd henv =>
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    have he := Result.ok_injective (hview0.symm.trans hv1)
    subst view0
    have he := Result.ok_injective (hslot.symm.trans hv2)
    subst slot
    obtain ⟨⟨r, en1⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨foot1, prefixes1⟩ := level self v _ hl G Δ _ hinv ha0 hb hu n prefixes within
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.type_level self v _ hl G Δ _ hinv ha0 hb hu
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | Ok l =>
      obtain ⟨u, hlu, hatu⟩ := hq1 l rfl
      obtain ⟨⟨t, en2⟩, hs, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have noLocals := (NeedsBE.sort_spec W names) en1 l t en2 hs G1 Δ1 u hi1 hlu
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := sortValue_of_invBT W names en1 l t en2 G1 Δ1 u hs hi1 hlu
      obtain ⟨T, hT, hsc, hut, hat⟩ := hq2 t rfl
      have he := hat.here hi2.current trivial
      subst T
      exact ⟨foot1.trans (noLocals.2.mono (Nat.zero_le n)), hi2.prefixes, fun r hr => by cases hr; exact ⟨_, hT, trivial⟩⟩

end Kernel.Proof.Nbe
