import Proof.Nbe.ConversionEffects
import Proof.Nbe.NeedsBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

mutual
/-- Scope bounds persist when the binder depth grows. -/
theorem CVal.Below.mono {k j : Nat} (hj : k ≤ j) : ∀ {a : CVal}, a.Below k → a.Below j
  | .neutral _ _, ⟨hh, hs⟩ => ⟨CHead.Below.mono hj hh, CElim.BelowAll.mono hj hs⟩
  | .lam _ _ _, h | .pi _ _ _, h => CEnv.Below.mono hj h
  | .lamType _ _ _, ⟨hd, hs⟩ => ⟨CVal.Below.mono hj hd, CEnv.Below.mono hj hs⟩
  | .sort _, _ | .nat _, _ | .str _, _ | .unused, _ => trivial

theorem CHead.Below.mono {k j : Nat} (hj : k ≤ j) : ∀ {h : CHead}, h.Below k → h.Below j
  | .rigid _ _, ⟨hl, ht⟩ => ⟨lt_of_lt_of_le hl hj, CVal.Below.mono hj ht⟩
  | .loc _ _ _ _, ht => CVal.Below.mono hj ht
  | .const .., _ => trivial

theorem CElim.BelowAll.mono {k j : Nat} (hj : k ≤ j) : ∀ {es : List CElim},
    CElim.BelowAll k es → CElim.BelowAll j es
  | [], _ => trivial
  | .app _ :: _, ⟨ha, hs⟩ => ⟨CVal.Below.mono hj ha, CElim.BelowAll.mono hj hs⟩
  | .proj .. :: es, h => CElim.BelowAll.mono (es := es) hj h

theorem CEnv.Below.mono {k j : Nat} (hj : k ≤ j) : ∀ {σ : CEnv}, σ.Below k → σ.Below j
  | .mk _ _, h => CEnv.BelowCells.mono hj h

theorem CEnv.BelowCells.mono {k j : Nat} (hj : k ≤ j) : ∀ {cs : List (Option CVal)},
    CEnv.BelowCells k cs → CEnv.BelowCells j cs
  | [], _ => trivial
  | none :: cs, h => CEnv.BelowCells.mono (cs := cs) hj h
  | some _ :: _, ⟨ha, hs⟩ => ⟨CVal.Below.mono hj ha, CEnv.BelowCells.mono hj hs⟩
end

/-- Changing binder depth preserves the local contexts an origin allows. -/
theorem LocalOrigin.allows_depth (o : LocalOrigin) (Δ : Ctx) (d : Nat) :
    o.Allows {Δ with depth := d} ↔ o.Allows Δ := by cases o <;> rfl

/-- Binder depth can change independently of locals, checking scope and caches. -/
theorem Inv.withDepth {W G Δ names} {en : nbe.Engine} (h : Inv W G Δ names en) (d : U32) :
    Inv W G {Δ with depth := d.val} names {en with d} := by
  refine ⟨⟨rfl, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree, h.frame.created⟩,
    h.current, h.scope,
    ⟨h.world.nameKeys, h.world.terms, h.world.levels, h.world.decls,
      h.world.installer, h.world.known, h.world.natOp, h.world.authorized⟩,
    h.store, h.cache, h.handles, h.termStore⟩
  intro i l hl
  obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
  exact ⟨info, term, ht, hi, hidx, hv, hr, he.unscoped trivial (fun _ _ hh => hh)⟩

/-- The congruence binder allocates one fresh variable, runs its continuation
 one level deeper and restores the caller's binder depth. -/
theorem under01Boolcongruent_stepclosure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hFresh : NeedsBC.FreshSpec W names) :
    Contract.under01Boolcongruent_stepclosure W names (Proof.Core.body fs) := by
  intro self dom useApply p q budget out h G Δ P Q D hi hp hq hd hbP hbQ hbD hup huq hud
  dsimp only [Proof.Core.under01Boolcongruent_stepclosure, Proof.Core.body] at h
  obtain ⟨⟨v, en1⟩, hfresh, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hFresh self self.d dom v en1 hfresh G Δ D hi hd
  obtain ⟨hv, huv⟩ := hq1 v rfl
  obtain ⟨up, hupCall, h⟩ := bind_eq_ok h
  have hupVal : up.val = Δ.depth + 1 := by
    have hs := UScalar.add_equiv en1.d 1#u32
    rw [hupCall] at hs
    simpa only [← hi1.frame.depth, hf1.depth, UScalar.ofNatCore_val_eq] using hs.2.1
  let Δup := {Δ1 with depth := up.val}
  have hiup : Inv W G1 Δup names {en1 with d := up} := hi1.withDepth up
  have hv' : ReadsVal (Rd.ofEngine names en1) v (.rigidVar Δ.depth D) := by
    simpa only [← hi.frame.depth] using hv
  obtain ⟨⟨result, en2, capture⟩, hcall, h⟩ := bind_eq_ok h
  obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
    ih.congruent_step_closure_call_once useApply p q budget {en1 with d := up} v _ hcall
      G1 Δup P Q (.rigidVar Δ.depth D) hiup (hp.mono hs1) (hq.mono hs1) hv'
      (hbP.mono (by dsimp [Δup]; omega)) (hbQ.mono (by dsimp [Δup]; omega))
      (by change (Δ.depth < up.val ∧ D.Below up.val) ∧ True; exact ⟨⟨by omega, hbD.mono (by omega)⟩, trivial⟩)
      (by simpa only [Ghost.UsableVal, Δup, LocalOrigin.allows_depth] using hg1.usableVal hf1 hp hup)
      (by simpa only [Ghost.UsableVal, Δup, LocalOrigin.allows_depth] using hg1.usableVal hf1 hq huq)
      (huv _ (by simpa only [Δup, LocalOrigin.allows_depth] using hf1.allows _ hud))
  obtain ⟨down, hdownCall, h⟩ := bind_eq_ok h
  cases capture with
  | mk useApply' rest =>
    obtain ⟨p', q', budget'⟩ := rest
    cases Result.ok_injective h
    have hdownVal : down.val = Δ.depth := by
      have hs := UScalar.sub_equiv en2.d 1#u32
      rw [hdownCall] at hs
      have hd2 := hi2.frame.depth
      change Δ2.depth = en2.d.val at hd2
      have hdepth := hf2.depth
      change Δ2.depth = up.val at hdepth
      have hone : (1#u32 : U32).val = 1 := rfl
      rw [hone] at hs
      have heq : en2.d.val = down.val + 1 := hs.2.1
      omega
    let Δout := {Δ2 with depth := down.val}
    have hfout : FrameGrows Δ Δout :=
      ⟨hdownVal, hf2.scope.trans hf1.scope, hf2.context.trans hf1.context,
        ⟨hf2.extends_.params.trans hf1.extends_.params,
          fun i l hl => hf2.extends_.locals i l (hf1.extends_.locals i l hl)⟩⟩
    refine ⟨G2, Δout, hg1.trans hg2 hs1, hfout, hi2.withDepth down, hs1.trans hs2, ?_⟩
    intro verdict hr ht
    have hbody := hq2 verdict hr ht
    have hpair : G1.pairOrigin p q = G.pairOrigin p q := by
      obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp (Reads.isSome hp)
      obtain ⟨qs, hqs⟩ := Option.isSome_iff_exists.mp (Reads.isSome hq)
      simp only [Ghost.pairOrigin, hg1.vals p ps hps, hg1.vals q qs hqs]
    have href : ((G1.pairOrigin p q).join (G1.handles.val v)).Refines
        ((G.pairOrigin p q).join (G.handles.val dom)) := by
      apply LocalOrigin.Refines.join
      · rw [hpair]; exact LocalOrigin.Refines.join_left _ _
      · exact huv.trans (LocalOrigin.Refines.join_right (LocalOrigin.join_allows hup huq) hud)
    intro Δ' hc ho hp hs
    exact hbody Δ' hc (href _ ho) hp hs

end Kernel.Proof.Nbe
