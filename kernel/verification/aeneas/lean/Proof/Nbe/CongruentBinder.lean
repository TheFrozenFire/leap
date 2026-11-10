import Proof.Nbe.ConversionEffects
import Proof.Nbe.NeedsBC
import Proof.Nbe.Scope
import Proof.Nbe.Fresh

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Changing binder depth preserves the local contexts an origin allows. -/
theorem LocalOrigin.allows_depth (o : LocalOrigin) (Δ : Ctx) (d : Nat) :
    o.Allows {Δ with depth := d} ↔ o.Allows Δ := by cases o <;> rfl

/-- Binder depth can change independently of locals, checking scope and caches. -/
theorem Inv.withDepth {W G Δ names} {en : nbe.Engine} (h : Inv W G Δ names en) (d : U32) :
    Inv W G {Δ with depth := d.val} names {en with d} := by
  refine ⟨⟨rfl, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree, h.frame.created, h.frame.termLocals, h.frame.recorded⟩,
    h.current, h.scope,
    ⟨h.world.nameKeys, h.world.terms, h.world.levels, h.world.decls,
      h.world.installer, h.world.known, h.world.natOp, h.world.authorized, h.world.levelsComplete, h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩,
    h.store, h.cache, h.handles,
    ⟨h.termScopes.declarations, fun v val hv hu => h.termScopes.closures v val hv (by
      simpa only [Ghost.UsableVal, LocalOrigin.allows_depth] using hu), fun v lid sp hv hu => h.termScopes.localHeads v lid sp hv (by
      simpa only [Ghost.UsableVal, LocalOrigin.allows_depth] using hu)⟩,
    h.prefixes, h.termStore, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with }, (by first | exact h.memoPrefixes | exact h.memoPrefixes.of_eq (by assumption) rfl rfl rfl rfl), h.localFresh⟩
  intro i l hl
  obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
  exact ⟨info, term, ht, hi, hidx, hv, hr, he.unscoped trivial (fun _ _ hh => hh)⟩

/-- The congruence binder allocates one fresh variable, runs its continuation
 one level deeper and restores the caller's binder depth. -/
theorem under01Boolcongruent_stepclosure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.under01Boolcongruent_stepclosure W names (Proof.Core.body fs) := by
  intro self dom useApply p q budget out h G Δ P Q D hi hp hq hd hbP hbQ hbD hup huq hud
  dsimp only [Proof.Core.under01Boolcongruent_stepclosure, Proof.Core.body] at h
  obtain ⟨⟨v, en1⟩, hfresh, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := fresh_spec W names self self.d dom v en1 hfresh G Δ D hi hd hud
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
      (huv _ (by simpa only [Δup, LocalOrigin.allows_depth] using hf1.allows hud))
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
          fun i l hl => hf2.extends_.locals i l (hf1.extends_.locals i l hl)⟩,
        hf2.termLocals.trans hf1.termLocals⟩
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
