import Layered.Check.InductiveBridge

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
theorem rigidBinder_skip {W : World} {L : LogicalWorld} {σ : CEnv} {n len : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : LocalTele L.ζ L.ps.length len n) (φ : U32 → Option (Var len))
    (sub : Subst L.ζ L.ps.length len n) (A : Expr L.ζ L.ps.length len) (a : CVal)
    (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hfm : FreeMapAgrees ρ.loc φ sub) :
    CtxEquiv L.E (Ξ.snocLet A (.sort .zero)).toCtx Γ ∧
      SubstEquiv L.E Γ (sub.extend (.sort .zero)) (Ξ.snocLet A (.sort .zero)).letSubst ∧
      FreeMapAgrees ρ.loc (liftFree φ) (sub.extend (.sort .zero)) ∧
      ∀ (sup : Nat → Prop), ¬ sup 0 →
        CEnvRepOn W L Γ ρ σ L.ps L.hnodup len Level.param sub (fun i => sup (i + 1)) →
        CEnvRepOn W L Γ ρ (σ.push a) L.ps L.hnodup (len + 1) Level.param (sub.extend (.sort .zero)) sup := by
  refine ⟨hctx, fun i => ?_, hfm.extend _, fun sup h0 hσ =>
    hσ.push_unused h0 ⟨.sort (.succ .zero), .sortDF⟩⟩
  cases i using Fin.lastCases with
  | last => exact .inl (by simp [LocalTele.letSubst, Subst.extend_last, Expr.subst])
  | cast w =>
    simp only [LocalTele.letSubst, Subst.extend_castSucc]
    exact hsubEq w

#print axioms rigidBinder_skip

/-- The names of a masked environment avoid the mask. -/
theorem cEnvNames_maskEnv_clean {W : World} {S : U32 → Bool} {F : Nat → Prop} {c : U32} :
    ∀ {σ : CEnv}, CEnvNames W.node (maskEnv W S F σ) c → S c = false
  | .mk s cs, h => by
    have key : ∀ (cs : List (Option CVal)) a, some a ∈ maskCells W S F cs →
        ∃ b, CleanVal W S F b ∧ a = maskVal W S F b := by
      intro cs
      induction cs with
      | nil => intro a h; simp [maskCells] at h
      | cons o cs ih =>
        intro a h
        cases o with
        | none =>
          simp only [maskCells, List.mem_cons] at h
          rcases h with h | h
          · cases h
          · exact ih a h
        | some b =>
          simp only [maskCells, List.mem_cons] at h
          rcases h with h | h
          · split at h
            · rename_i hb
              cases h
              exact ⟨b, @of_decide_eq_true _ (Classical.propDecidable _) hb, rfl⟩
            · cases h
          · exact ih a h
    cases h with
    | cell hmem hnm =>
      obtain ⟨b, hb, rfl⟩ := key cs _ hmem
      exact cValNames_maskVal_clean hb hnm

/-- One kept Π binder of an inference in the world `W`: its domain's certificates strengthen into the world
`W₀` with `S` masked, the domain reads in the frame, and the frame extends by it for the body, whose inference
the peel exposes. -/
theorem rigidPi_keep {W₀ W : World} {S : U32 → Bool} {F : Nat → Prop} {g : GenContextC} {Δ Δ₀ : Ctx}
    (hSub : WorldSubClosed W₀ W S) (hKnown : KnownClean W₀ S) (hLocSub : LocalsSubClosed W₀ S F Δ₀ Δ)
    (hkm : GenKnownMatch W₀ g) (hu : Δ₀.unsafe_ = false) (L : LogicalWorld)
    (hL : WorldAgreesC W₀ g (fun c => S c = false) L) (hLps : L.ps = Δ₀.params) (hLu : L.unsafe_ = false)
    (hCtx : ∀ c, CCtxNames W₀.node Δ₀ c → S c = false)
    {σ : CEnv} {e dom body : U32} {τ : CVal}
    (hInf : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Pi dom body))
    (hdomC : CleanTerm W₀ S F dom) (hσC : CleanEnvFor W₀ S F dom σ)
    {n len : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : LocalTele L.ζ L.ps.length len n) (φ : U32 → Option (Var len))
    (sub : Subst L.ζ L.ps.length len n)
    (hΓ : L.E[Γ] ⊢ ok) (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hloc : LocalsOK W₀ L Γ ρ Δ₀.locals) (hσid : σ.noSubst = true) (hfm : FreeMapAgrees ρ.loc φ sub)
    (hσRep : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ) L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ e i)) :
    ∃ (σ' : CEnv) (k : Nat) (d bt : CVal) (u₁ u₂ : Lvl) (d' : Expr L.ζ L.ps.length len)
      (D' : Expr L.ζ L.ps.length n) (lv₁ : Level L.ps.length) (ρ' : VarMap L.ζ L.ps.length (n + 1)),
      Agree W e σ' σ ∧ σ'.Restricts σ ∧ CleanVal W₀ S F d ∧
      Derives W Δ (.infer .full (σ'.push (.rigidVar k d)) body bt) ∧ Derives W Δ (.whnf bt (.sort u₂)) ∧
      τ = .sort (u₁.imax u₂) ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ dom d' ∧
      ExprProjTeleOK L.E L.B L.nodes dom d' ∧ LvlDenotes L.ps u₁ lv₁ ∧
      (L.E[Γ] ⊢ d'.subst sub : .sort lv₁) ∧ (L.E[Γ] ⊢ d'.subst sub ≡ D' : .sort lv₁) ∧
      (∀ d₂ : Expr L.ζ L.ps.length len, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ dom d₂ →
        L.E[Γ] ⊢ d'.subst sub ≡ d₂.subst sub : .sort lv₁) ∧
      (L.E[Γ.snoc D'] ⊢ ok) ∧ CtxEquiv L.E (Ξ.snocVar d').toCtx (Γ.snoc D') ∧
      SubstEquiv L.E (Γ.snoc D') sub.lift (Ξ.snocVar d').letSubst ∧
      LocalsOK W₀ L (Γ.snoc D') ρ' Δ₀.locals ∧ FreeMapAgrees ρ'.loc (liftFree φ) sub.lift ∧
      CEnvRepOn W₀ L (Γ.snoc D') ρ' (maskEnv W₀ S F (σ'.push (.rigidVar k d))) L.ps L.hnodup (len + 1)
        Level.param sub.lift (fun i => ¬ Avoids W₀ body i) := by
  obtain ⟨σ', dt, u₁, d, k, bt, u₂, hag, hres, hDomInf, hDtWh, hEvD, hσ'B, hdB, hBodyInf, hBtWh, hτ⟩ :=
    derives_inferFull_pi_inv hInf hnd
  have hσ'C : CleanEnvFor W₀ S F dom σ' := cleanEnvFor_restricts hres hσC
  obtain ⟨cdt, hDomInf₀⟩ := derives_strengthen_stage1 hSub hKnown hDomInf hLocSub ⟨hσ'C, hdomC⟩
  obtain ⟨_, hDtWh₀⟩ := derives_strengthen_stage1 hSub hKnown hDtWh hLocSub cdt
  obtain ⟨cd, hEvD₀⟩ := derives_strengthen_stage1 hSub hKnown hEvD hLocSub ⟨hσ'C, hdomC⟩
  have hnd₀ : W₀.node e = some (.Pi dom body) := by rw [hSub.node_eq]; exact hnd
  have hσ'Rep : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ') L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ e i) :=
    cEnvRepOn_of_agree_restricts (maskEnv_agree hSub.node_eq hag) (maskEnv_restricts hres) hσRep
  have hσ'D : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ') L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ dom i) := hσ'Rep.mono (fun _ hi hav => hi (avoids_pi_dom' hnd₀ hav))
  let ρr := ρ.restrictRigid k
  have hσ'Dr : CEnvRepOn W₀ L Γ ρr (maskEnv W₀ S F σ') L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ dom i) :=
    cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) ((mask_below).2.2 hσ'B) rfl (restrictRigid_agree ρ.rigid k) hσ'D
  have hNames : ∀ c, CEnvNames W₀.node (maskEnv W₀ S F σ') c ∨ CTermNames W₀.node dom c → S c = false :=
    fun c hc => hc.elim cEnvNames_maskEnv_clean (hdomC.1 c)
  have hLI : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀
      (.infer .full (maskEnv W₀ S F σ') dom (maskVal W₀ S F dt))) L :=
    hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => hNames c h)
  have hLW : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.whnf (maskVal W₀ S F dt) (.sort u₁))) L :=
    hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => cValNames_maskVal_clean cdt h)
  have hLE : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.eval (maskEnv W₀ S F σ') dom (maskVal W₀ S F d))) L :=
    hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => hNames c h)
  obtain ⟨d', D', lv₁, hdDen, hdpt, hlv₁, hdTy, hDEq, _, hdAlt, hΓD', hctx', hsubEq', _, hloc', hfm', hpush⟩ :=
    rigidBinder_step hkm hDomInf₀ hDtWh₀ hEvD₀ ((mask_below).1 hdB) hu L hLI hLW hLE hLps hLu Γ ρr Ξ φ sub
      hΓ hctx hsubEq RigidDomBelow.restrict (hloc.restrictRigid (k := k)) ((mask_below).2.2 hσ'B)
      (by rw [maskEnv_noSubst]; simp only [CEnv.noSubst, hres.1]; exact hσid) hfm hσ'Dr
  refine ⟨σ', k, d, bt, u₁, u₂, d', D', lv₁, _, hag, hres, cd, hBodyInf, hBtWh, hτ, hdDen, hdpt, hlv₁, hdTy, hDEq,
    hdAlt, hΓD', hctx', hsubEq', hloc', hfm', ?_⟩
  rw [maskEnv_push_clean (a := .rigidVar _ _) ⟨cd, trivial⟩]
  exact hpush _ (cEnvRepOn_frame (ρ₁ := ρ) (ρ₂ := ρr) ((mask_below).2.2 hσ'B) rfl (restrictRigid_agree ρ.rigid k)
    (hσ'Rep.mono (fun _ hi hav => hi (avoids_pi_body' hnd₀ hav))))

#print axioms rigidPi_keep

/-- A frame represents an environment extended at the front by a cell that its support never reads. -/
theorem cEnvRepOn_cons_unused {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {σ : CEnv} {k : Nat} {sub : Subst L.ζ L.ps.length k n} {sup : Nat → Prop} (o : Option CVal)
    {a' : Expr L.ζ L.ps.length n} (h0 : ¬ sup 0)
    (hσ : CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => sup (i + 1)))
    (hty : ∃ T, L.E[Γ] ⊢ a' : T) :
    CEnvRepOn W L Γ ρ (.mk σ.substOpt (o :: σ.cells)) L.ps L.hnodup (k + 1) Level.param (sub.extend a') sup := by
  refine ⟨hσ.1, ?_, ?_, ?_⟩
  · intro v
    cases v using Fin.lastCases with
    | last => simpa [Subst.extend] using hty
    | cast w => simpa [Subst.extend] using hσ.2.1 w
  · intro j v hc
    cases j with
    | zero => exact Nat.zero_lt_succ k
    | succ j' => exact Nat.succ_lt_succ (hσ.2.2.1 j' v hc)
  · intro i hi hs
    cases i with
    | zero => exact (h0 hs).elim
    | succ j =>
      obtain ⟨v, hcell, hrep⟩ := hσ.2.2.2 j (Nat.lt_of_succ_lt_succ hi) hs
      refine ⟨v, hcell, ?_⟩
      have hidx : (⟨k + 1 - 1 - (j + 1), by omega⟩ : Fin (k + 1)) =
          Fin.castSucc ⟨k - 1 - j, by omega⟩ := by ext; simp; omega
      rw [hidx, Subst.extend_castSucc]
      exact hrep

theorem maskEnv_push (W₀ : World) (S : U32 → Bool) (F : Nat → Prop) (σ : CEnv) (a : CVal) :
    ∃ o, maskEnv W₀ S F (σ.push a) = .mk (maskEnv W₀ S F σ).substOpt (o :: (maskEnv W₀ S F σ).cells) := by
  cases σ with
  | mk s cs => exact ⟨_, by simp only [CEnv.push, maskEnv, maskCells]; rfl⟩

/-- One skipped Π binder of an inference: the body never reads the binder, so the frame takes it as a
placeholder let without reading its domain. -/
theorem rigidPi_skip {W₀ W : World} {S : U32 → Bool} {F : Nat → Prop} {Δ : Ctx}
    (hSub : WorldSubClosed W₀ W S) (L : LogicalWorld)
    {σ : CEnv} {e dom body : U32} {τ : CVal}
    (hInf : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Pi dom body))
    (hav0 : Avoids W body 0)
    {n len : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : LocalTele L.ζ L.ps.length len n) (φ : U32 → Option (Var len))
    (sub : Subst L.ζ L.ps.length len n)
    (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsubEq : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hfm : FreeMapAgrees ρ.loc φ sub)
    (hσRep : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ) L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ e i)) :
    ∃ (σ' : CEnv) (k : Nat) (d bt : CVal) (u₁ u₂ : Lvl),
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      Derives W Δ (.infer .full (σ'.push (.rigidVar k d)) body bt) ∧ Derives W Δ (.whnf bt (.sort u₂)) ∧
      τ = .sort (u₁.imax u₂) ∧
      CtxEquiv L.E (Ξ.snocLet (.sort .zero) (.sort .zero)).toCtx Γ ∧
      SubstEquiv L.E Γ (sub.extend (.sort .zero)) (Ξ.snocLet (.sort .zero) (.sort .zero)).letSubst ∧
      FreeMapAgrees ρ.loc (liftFree φ) (sub.extend (.sort .zero)) ∧
      CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F (σ'.push (.rigidVar k d))) L.ps L.hnodup (len + 1)
        Level.param (sub.extend (.sort .zero)) (fun i => ¬ Avoids W₀ body i) := by
  obtain ⟨σ', _, u₁, d, k, bt, u₂, hag, hres, _, _, _, _, _, hBodyInf, hBtWh, hτ⟩ :=
    derives_inferFull_pi_inv hInf hnd
  have hnd₀ : W₀.node e = some (.Pi dom body) := by rw [hSub.node_eq]; exact hnd
  have hav0₀ : Avoids W₀ body 0 := (avoids_world_eq hSub.node_eq).mpr hav0
  have hσ'Rep : CEnvRepOn W₀ L Γ ρ (maskEnv W₀ S F σ') L.ps L.hnodup len Level.param sub
      (fun i => ¬ Avoids W₀ e i) :=
    cEnvRepOn_of_agree_restricts (maskEnv_agree hSub.node_eq hag) (maskEnv_restricts hres) hσRep
  obtain ⟨hctx', hsubEq', hfm', _⟩ :=
    rigidBinder_skip (W := W₀) (σ := maskEnv W₀ S F σ') Γ ρ Ξ φ sub (.sort .zero) .unused hctx hsubEq hfm
  refine ⟨σ', k, d, bt, u₁, u₂, hag, hres, hBodyInf, hBtWh, hτ, hctx', hsubEq', hfm', ?_⟩
  obtain ⟨o, ho⟩ := maskEnv_push W₀ S F σ' (.rigidVar k d)
  rw [ho]
  exact cEnvRepOn_cons_unused o (fun h => h hav0₀)
    (hσ'Rep.mono (fun _ hi hav => hi (avoids_pi_body' hnd₀ hav))) ⟨.sort (.succ .zero), .sortDF⟩

#print axioms rigidPi_skip

end Layered.Check
