import Layered.Check.InductiveSoundness

/-!
# Reading Π Telescopes Under Rigid Binders

The inference of a Π type checks each domain in an environment that holds rigid variables for the earlier
binders. Reading such a domain into `Metalean` needs a frame in which those rigid variables stand for
variables of a context. This module extends such a frame by one binder whose domain inference, sort and
evaluation are certified, the step `sound_inferPi` takes for its body.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement (LocalTele ExprDenotes arenaCell liftFree)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- One rigid binder: a domain whose inference, sort and evaluation are certified denotes a type in the
frame, and the frame extends by it, with the binder's rigid variable standing for the new last variable. -/
theorem rigidBinder_step {W : World} {g : GenContextC} {Δ : Ctx} {σ : CEnv} {dom : U32} {dt d : CVal}
    {u₁ : Lvl} {k : Nat}
    (hkm : GenKnownMatch W g)
    (hInf : Derives W Δ (.infer .full σ dom dt)) (hWh : Derives W Δ (.whnf dt (.sort u₁)))
    (hEv : Derives W Δ (.eval σ dom d)) (hdBk : d.Below k)
    (hu : Δ.unsafe_ = false) (L : LogicalWorld)
    (hLI : WorldAgreesC W g (Form.inputNames W Δ (.infer .full σ dom dt)) L)
    (hLW : WorldAgreesC W g (Form.inputNames W Δ (.whnf dt (.sort u₁))) L)
    (hLE : WorldAgreesC W g (Form.inputNames W Δ (.eval σ dom d)) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    {n len : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : LocalTele L.ζ L.ps.length len n) (φ : U32 → Option (Var len))
    (sub : Subst L.ζ L.ps.length len n)
    (hΓ : L.E[Γ] ⊢ ok) (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hρ : RigidDomBelow ρ.rigid k) (hloc : LocalsOK W L Γ ρ Δ.locals) (hσB : σ.Below k)
    (hσid : σ.noSubst = true) (hfm : FreeMapAgrees ρ.loc φ sub)
    (hσ : CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => ¬ Avoids W dom i)) :
    ∃ (d' : Expr L.ζ L.ps.length len) (D' : Expr L.ζ L.ps.length n) (lv₁ : Level L.ps.length),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ dom d' ∧
      ExprProjTeleOK L.E L.B L.nodes dom d' ∧ LvlDenotes L.ps u₁ lv₁ ∧
      (L.E[Γ] ⊢ d'.subst sub : .sort lv₁) ∧ (L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort lv₁) ∧
      RepC W L Γ ρ d D' ∧
      (∀ d₂ : Expr L.ζ L.ps.length len, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ dom d₂ →
        L.E[Γ] ⊢ d'.subst sub ≡ d₂.subst sub : .sort lv₁) ∧
      (L.E[Γ.snoc D'] ⊢ ok) ∧ CtxEquiv L.E (Ξ.snocVar d').toCtx (Γ.snoc D') ∧
      SubstEquiv L.E (Γ.snoc D') sub.lift (Ξ.snocVar d').letSubst ∧
      RigidDomBelow ((ρ.restrictRigid k).extendRigid k).rigid (k + 1) ∧
      LocalsOK W L (Γ.snoc D') ((ρ.restrictRigid k).extendRigid k) Δ.locals ∧
      FreeMapAgrees ((ρ.restrictRigid k).extendRigid k).loc (liftFree φ) sub.lift ∧
      ∀ (sup : Nat → Prop),
        CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => sup (i + 1)) →
        CEnvRepOn W L (Γ.snoc D') ((ρ.restrictRigid k).extendRigid k) (σ.push (.rigidVar k d)) L.ps L.hnodup
          (len + 1) Level.param sub.lift sup := by
  have ihDom : MotiveInferFull W g Δ σ dom dt := derives_sound hkm hInf
  have ihDtW : MotiveWhnf W g Δ dt (.sort u₁) := derives_sound hkm hWh
  have ihEvD : MotiveEval W g Δ σ dom d := derives_sound hkm hEv
  obtain ⟨hdtB, d', dt', hdDen, hdpt, hdtRep, hdTy, hdAlt⟩ :=
    ihDom.2 hu L hLI hLps hLu k Γ ρ Ξ φ sub hΓ hctx hsubEq hρ hloc hσB hσid hfm hσ
  obtain ⟨uDt, hdtSort⟩ := hdTy.regular
  obtain ⟨_, su₁', hsu₁Rep, hdtW⟩ := ihDtW.2 L hLW k Γ ρ dt' hΓ hρ hloc.2 hdtB hdtRep ⟨.sort uDt, hdtSort⟩
  cases hsu₁Rep with
  | @sort _ lv₁ hlv₁ =>
    have hdLv₁ : L.E[Γ] ⊢ d'.subst sub : .sort lv₁ := Defeq.defeqDF (hdtW (.sort uDt) hdtSort) hdTy
    have hdLv₁_instL : L.E[Γ] ⊢ (d'{Level.param (ℓ := L.ps.length)}).subst sub : .sort lv₁ := by simpa using hdLv₁
    obtain ⟨_, D', hDRep, hDEq⟩ :=
      ihEvD.2 L hLE k Γ ρ L.ps L.hnodup len Ξ φ Level.param sub d' hΓ hρ hloc.2 hσB hfm.1 hσ hdDen hdpt
        ⟨.sort lv₁, hdLv₁_instL⟩
    have hDEq' : L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort lv₁ := by simpa using hDEq (.sort lv₁) hdLv₁_instL
    have hΓD' : L.E[Γ.snoc D'] ⊢ ok := hΓ.snoc ⟨lv₁, hDEq'.right⟩
    have hDsubXi : L.E[Γ] ⊢ d'.subst sub ≡ d'.subst Ξ.letSubst : .sort lv₁ :=
      Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsubEq hdLv₁
    have hctx' : CtxEquiv L.E (Ξ.snocVar d').toCtx (Γ.snoc D') :=
      .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx (hDsubXi.symm.trans hDEq')))
    have hsubEq' : SubstEquiv L.E (Γ.snoc D') sub.lift (Ξ.snocVar d').letSubst := substEquiv_lift hsubEq
    let ρr := ρ.restrictRigid k
    let ρ' := ρr.extendRigid k
    have hloc' : LocalsOK W L (Γ.snoc D') ρ' Δ.locals := (hloc.restrictRigid (k := k)).extendRigid
    have hDRep_r := repC_frame L k Γ ρ ρr d D' hdBk rfl (restrictRigid_agree ρ.rigid k) hDRep
    have hRigidRep : RepC W L (Γ.snoc D') ρ' (.rigidVar k d) (.var (Fin.last n)) :=
      RepC.rigidVar hdBk hDRep_r
    refine ⟨d', D', lv₁, hdDen, hdpt, hlv₁, hdLv₁, hDEq', hDRep,
      fun d₂ hd₂ => Defeq.defeqDF (hdtW (.sort uDt) hdtSort) (hdAlt d₂ hd₂), hΓD', hctx', hsubEq',
      RigidDomBelow.restrict.extend, hloc', hfm.lift, fun sup hσsup => ?_⟩
    have hσB_w := cEnvRepOn_wk_extendRigid hσB (D := D')
      (cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) hσB rfl (restrictRigid_agree ρ.rigid k) hσsup)
    have h1 := hσB_w.push (sup := sup) hRigidRep
      ⟨D'.wk, by simpa [Metalean.Ctx.get_last] using hΓD'.var (Fin.last n)⟩
    rwa [subst_wk_extend_last] at h1

#print axioms rigidBinder_step

/-- A binder whose rigid variable the rest of the telescope never reads: the frame takes it as a let-bound
variable with a placeholder value, leaving the context unchanged. -/
theorem rigidBinder_skip {W : World} {L : LogicalWorld} {σ : CEnv} {k n len : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : LocalTele L.ζ L.ps.length len n) (φ : U32 → Option (Var len))
    (sub : Subst L.ζ L.ps.length len n) (A : Expr L.ζ L.ps.length len) (a : CVal)
    (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hρ : RigidDomBelow ρ.rigid k) (hfm : FreeMapAgrees ρ.loc φ sub) :
    CtxEquiv L.E (Ξ.snocLet A (.sort .zero)).toCtx Γ ∧
      SubstEquiv L.E Γ (sub.extend (.sort .zero)) (Ξ.snocLet A (.sort .zero)).letSubst ∧
      RigidDomBelow ρ.rigid (k + 1) ∧ FreeMapAgrees ρ.loc (liftFree φ) (sub.extend (.sort .zero)) ∧
      ∀ (sup : Nat → Prop), ¬ sup 0 →
        CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => sup (i + 1)) →
        CEnvRepOn W L Γ ρ (σ.push a) L.ps L.hnodup (len + 1) Level.param (sub.extend (.sort .zero)) sup := by
  refine ⟨hctx, fun i => ?_, hρ.mono (Nat.le_succ k), hfm.extend _, fun sup h0 hσ =>
    hσ.push_unused h0 ⟨.sort (.succ .zero), .sortDF⟩⟩
  cases i using Fin.lastCases with
  | last => exact .inl (by simp [LocalTele.letSubst, Subst.extend_last, Expr.subst])
  | cast w =>
    simp only [LocalTele.letSubst, Subst.extend_castSucc]
    exact hsubEq w

#print axioms rigidBinder_skip

end Layered.Check
