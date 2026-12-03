import Layered.Check.InductiveBridge

/-!
# Constructor Fields Read Before Admission

`check_ctors` checks a constructor's fields in the checker of phase 2, where the block's formers are
declared but its constructors and recursors are not. The objects inductive admission needs about the
fields (ordinary field types, recursive-field telescopes and indices, target indices) avoid the block's
names, so their certificates strengthen into the world without the formers, which agrees with the
predecessor logical world. This module reads them there.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-! ### Readings depend on the world only through its nodes -/

mutual
theorem cHeadRep_node_congr {W₁ W₂ : World} (hn : W₁.node = W₂.node)
    {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} :
    ∀ {h : CHead} {t : Expr L.ζ L.ps.length n}, CHeadRep W₁ L Γ ρ h t → CHeadRep W₂ L Γ ρ h t
  | _, _, .rigid hrig hty => .rigid hrig (repC_node_congr hn hty)
  | _, _, .loc hloc hty he => .loc hloc (repC_node_congr hn hty) he
  | _, _, .const hres hco hls hden => .const hres hco hls hden
  | _, _, .proj hres hco hdec huniq hlt hfld hrec hty hst hgp hpp =>
      .proj hres hco hdec huniq hlt hfld (repC_node_congr hn hrec) hty hst hgp hpp

theorem repC_node_congr {W₁ W₂ : World} (hn : W₁.node = W₂.node)
    {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} :
    ∀ {v : CVal} {t : Expr L.ζ L.ps.length n}, RepC W₁ L Γ ρ v t → RepC W₂ L Γ ρ v t
  | _, _, .sort hlv => .sort hlv
  | _, _, .nat hlit => .nat hlit
  | _, _, .str hnd hlit => .str (hn ▸ hnd) hlit
  | _, _, .neutral hrH hlen hrA =>
      .neutral (cHeadRep_node_congr hn hrH) hlen fun i hi => repC_node_congr hn (hrA i hi)
  | _, _, .lam vals hsub hET hFree hbd hcell hvals hdD hdP hbD hbP =>
      .lam vals hsub hET hFree hbd
        (fun i hi hna => hcell i hi (by simpa only [avoids_world_eq hn] using hna))
        (fun i hi hna => repC_node_congr hn (hvals i hi (by simpa only [avoids_world_eq hn] using hna)))
        hdD hdP hbD hbP
  | _, _, .pi vals hsub hET hFree hbd hcell hvals hdD hdP hbD hbP =>
      .pi vals hsub hET hFree hbd
        (fun i hi hna => hcell i hi (by simpa only [avoids_world_eq hn] using hna))
        (fun i hi hna => repC_node_congr hn (hvals i hi (by simpa only [avoids_world_eq hn] using hna)))
        hdD hdP hbD hbP
  | _, _, .lamType vals hrD hsub hET hFree hbd hcell hvals hbD hbP hty =>
      .lamType vals (repC_node_congr hn hrD) hsub hET hFree hbd
        (fun i hi hna => hcell i hi (by simpa only [avoids_world_eq hn] using hna))
        (fun i hi hna => repC_node_congr hn (hvals i hi (by simpa only [avoids_world_eq hn] using hna)))
        hbD hbP hty
end

theorem LocalsPartialOK.node_congr {W₁ W₂ : World} (hn : W₁.node = W₂.node) {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} {M : Nat → Option LocalCode}
    (h : LocalsPartialOK W₁ L Γ ρ M) : LocalsPartialOK W₂ L Γ ρ M := fun lid l e hl he => by
  obtain ⟨hb, ⟨T, hR, hT⟩, hv⟩ := h lid l e hl he
  exact ⟨hb, ⟨T, repC_node_congr hn hR, hT⟩, fun eVal hev => by
    obtain ⟨hav, rest⟩ := hv eVal hev
    exact ⟨fun j => (avoids_world_eq hn).mp (hav j), rest⟩⟩

theorem LocalsOK.node_congr {W₁ W₂ : World} (hn : W₁.node = W₂.node) {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} {M : Nat → Option LocalCode}
    (h : LocalsOK W₁ L Γ ρ M) : LocalsOK W₂ L Γ ρ M :=
  ⟨h.1, LocalsPartialOK.node_congr hn h.2⟩

theorem GenKnownMatch.maskWorld {W : World} {g : GenContextC} (S : U32 → Bool) (h : GenKnownMatch W g) :
    GenKnownMatch (maskWorld W S) g :=
  ⟨h.nat, h.nat_zero, h.nat_succ, h.string, h.string_of_list, h.char_, h.char_of_nat, h.list, h.list_nil,
    h.list_cons, h.bool_true, h.bool_false, h.eager_reduce, h.and_⟩

/-- A constructor field's `FieldCert`, with its domain clean for `S` over the opened locals of an open
frame, reads in a logical world agreeing with the world with `S` masked out: the domain denotes a type of the
sort its certified level denotes, uniquely up to `Defeq`, and keeps the certificate's level bound. -/
theorem fieldCert_sound {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx} {a : U32} {ul : Lvl}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hkm : GenKnownMatch W g) (huns : Δ.unsafe_ = false)
    (L : LogicalWorld) (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (φ : U32 → Option (Var n))
    (hΓ : L.E[Γ] ⊢ ok) (hβ : RigidDomBelow ρ.rigid d)
    (hPart : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ Subst.id)
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal))
    (hClean : CleanTerm W S (fun idx => (ρ.loc idx).isSome) a)
    (hav : ∀ i, Avoids W a i)
    (hfc : FieldCert W T Δ a ul) :
    ∃ (u : Lvl) (lv : Level L.ps.length) (a' : Expr L.ζ L.ps.length n),
      (ul = Lvl.zero ∨ ∀ ν, u ν ≤ ul ν) ∧ LvlDenotes L.ps u lv ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ a a' ∧
      ExprProjTeleOK L.E L.B L.nodes a a' ∧
      (L.E[Γ] ⊢ a' : .sort lv) ∧
      (∀ a₂ : Expr L.ζ L.ps.length n,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ a a₂ →
        L.E[Γ] ⊢ a' ≡ a₂ : .sort lv) := by
  obtain ⟨τ, u, hInf, hWh, hb⟩ := hfc
  let F : Nat → Prop := fun idx => (ρ.loc idx).isSome
  let T_F := filterMaskLocalTable W S F T
  obtain ⟨hTSub, hLocOK⟩ := localsOK_filterMask_of_partialOK hPart hCleanT
  obtain ⟨cτ, hInf'⟩ := replays_strengthen_stage1 hSubW hKn hTSub hInf ⟨cleanEnvFor_empty _ _ _ _, hClean⟩
  obtain ⟨_, hWh'⟩ := replays_strengthen_stage1 hSubW hKn hTSub hWh cτ
  have hLTy : WorldAgreesC (maskWorld W S) g
      (OpenTermNames (maskWorld W S) { Δ with locals := T_F Δ.context } a) L :=
    hL.of_sub fun c hc => by
      rcases hc with hctx | hct
      · exact cCtxNames_filterMask_clean hCleanT hctx
      · exact hClean.1 c hct
  have hSubEq : SubstEquiv L.E Γ Subst.id (varTele Γ).letSubst := by
    rw [varTele_letSubst]; exact fun _ => .inl rfl
  obtain ⟨lv, a', hlv, hD, hP, hTy, huniq⟩ :=
    replays_infer_sort_sound (GenKnownMatch.maskWorld S hkm) hInf' hWh' huns L hLTy hLps hLu d Γ ρ (varTele Γ) φ Subst.id hΓ
      (by rw [varTele_toCtx]; exact CtxEquiv.refl hΓ) hSubEq (envTyped_id hΓ) hβ (LocalsOK.node_congr (W₁ := W) (W₂ := maskWorld W S) rfl hLocOK)
      hFree (fun i _ => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (hav i))
  exact ⟨u, lv, a', hb, hlv, hD, hP, by simpa [Expr.subst_id] using hTy,
    fun a₂ h₂ => by simpa [Expr.subst_id] using huniq a₂ h₂⟩

/-- A fresh binder local's slot, read in a logical world agreeing with the world with `S` masked out:
the local's type, evaluated from a clean type expression that denotes `A_slot`, is clean and reads as a
type equal to the binder domain `A`. -/
theorem binderLocal_masked {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : StringKnownClean W S)
    (hkm : GenKnownMatch W g)
    (L : LogicalWorld)
    (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {φ : U32 → Option (Var n)}
    (hΓ : L.E[Γ] ⊢ ok)
    (hβ : RigidDomBelow ρ.rigid 0)
    (hPart : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ Subst.id)
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal))
    {A A_slot : Expr L.ζ L.ps.length n} {u_slot : Level L.ps.length}
    {tyExpr : U32} {l : LocalCode}
    (hEval : Replays W T Δ (.eval CEnv.empty tyExpr l.ty))
    (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (havTy : ∀ i, Avoids W tyExpr i)
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ tyExpr A_slot)
    (hpt : ExprProjTeleOK L.E L.B L.nodes tyExpr A_slot)
    (hty : L.E[Γ] ⊢ A_slot : .sort u_slot)
    (hEq : L.E[Γ] ⊢ A ≡ A_slot typ) :
    CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
    ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ) := by
  let F : Nat → Prop := fun idx => (ρ.loc idx).isSome
  let T_F := filterMaskLocalTable W S F T
  obtain ⟨hTSub, hLocOK⟩ := localsOK_filterMask_of_partialOK hPart hCleanT
  have hCleanTy : CleanTerm W S F tyExpr :=
    cleanTerm_of_exprDenotes hnd hden (fun fv v hfv => by
      have h1 := hFree.1 fv v hfv
      simp [F, h1]) hRes hStr
  obtain ⟨hCleanOut0, hEval'⟩ := replays_strengthen_stage1 hSubW hKn hTSub hEval
    ⟨cleanEnvFor_empty _ _ _ _, hCleanTy⟩
  have hCleanOut : CleanVal W S F l.ty := cleanVal_maskWorld.mp hCleanOut0
  have hEval'' : Derives (maskWorld W S) { Δ with locals := T_F Δ.context }
      (.eval CEnv.empty tyExpr (maskVal W S F l.ty)) := by
    have h0 := hEval'.derives_current
    simpa [T_F, F, maskForm, maskEnv, maskCells, CEnv.empty, maskVal_maskWorld] using h0
  have hMEv := derives_sound (GenKnownMatch.maskWorld S hkm) hEval''
  have hL_ev : WorldAgreesC (maskWorld W S) g
      (Form.inputNames (maskWorld W S) { Δ with locals := T_F Δ.context }
        (.eval CEnv.empty tyExpr (maskVal W S F l.ty))) L :=
    hL.of_sub fun _ hc => by
      rcases hc with h1 | h2 | h3
      · exact cCtxNames_filterMask_clean hCleanT h1
      · exact (CEnvNames.empty_cells h2).elim
      · exact hCleanTy.1 _ h3
  have hFreeSound : FreeMapSound ρ.loc φ Subst.id :=
    fun fv v hfv => hFree.1 fv v hfv
  have hEnvTy : Metalean.Checker.Value.EnvTyped L.E Γ Subst.id := fun v => ⟨Γ.get v, hΓ.var v⟩
  have havTy' : ∀ i, Avoids (maskWorld W S) tyExpr i :=
    fun i => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (havTy i)
  have hCEnv : CEnvRepOn (maskWorld W S) L Γ ρ CEnv.empty L.ps L.hnodup n Level.param Subst.id
      (fun i => ¬ Avoids (maskWorld W S) tyExpr i) := by
    refine ⟨?_, hEnvTy, fun _ _ hc => by simp [CEnv.empty, CEnv.cell, CEnv.cells] at hc,
      fun i _ hna => (hna (havTy' i)).elim⟩
    intro _ _ hm i; dsimp only [CEnv.empty, CEnv.subst]; rw [Level.eval_param]; exact hm i
  have hAty : L.E[Γ] ⊢ (A_slot{(Level.param : Param L.ps.length → Level L.ps.length)}).subst Subst.id :
      .sort u_slot := by
    simpa [Expr.subst_id] using hty
  obtain ⟨_, T_slot, hRepMask, hEqSlot⟩ :=
    hMEv.2 L hL_ev 0 Γ ρ L.ps L.hnodup n (varTele Γ) φ Level.param Subst.id A_slot hΓ
      hβ (LocalsPartialOK.node_congr (W₁ := W) (W₂ := maskWorld W S) rfl hLocOK.2)
      (CEnv.Below.mk (fun _ h => by cases h)) hFreeSound hCEnv hden hpt ⟨.sort u_slot, hAty⟩
  have hEq' : L.E[Γ] ⊢ A_slot ≡ T_slot : .sort u_slot := by
    simpa [Expr.subst_id] using hEqSlot (.sort u_slot) hAty
  exact ⟨hCleanOut, T_slot,
    repC_of_maskVal hnd l.ty hCleanOut (repC_node_congr (W₁ := maskWorld W S) (W₂ := W) rfl hRepMask),
    hEq.trans (TypeEq.ofDefEq hEq')⟩

#print axioms repC_node_congr
#print axioms binderLocal_masked
#print axioms fieldCert_sound

end Layered.Check
