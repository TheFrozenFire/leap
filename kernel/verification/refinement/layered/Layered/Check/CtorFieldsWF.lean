import Layered.Check.InductiveBridge
import Layered.Check.VerifyRecsOk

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

/-- A fresh local `xi` whose slot reads as a type equal to `A` extends the frame `(Γ, ρ, φ)` by `A`. -/
theorem frame_extend {W : World} {T : LocalTable} {Δ : Ctx} (S : U32 → Bool) (L : LogicalWorld)
    {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (φ : U32 → Option (Var n)) {A : Expr L.ζ L.ps.length n} {lv : Level L.ps.length}
    (hΓ : L.E[Γ] ⊢ ok) (hβ : RigidDomBelow ρ.rigid 0) (hTy : L.E[Γ] ⊢ A : .sort lv)
    (hPart : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ Subst.id)
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal))
    {xi : U32} (hφfresh : φ xi = none)
    (hBind : ∀ lid l, T Δ.context lid = some l → l.index = xi.val →
      l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ)) :
    (L.E[Γ.snoc A] ⊢ ok) ∧
    RigidDomBelow (ρ.wk.extendLoc xi.val (.var (Fin.last n))).rigid 0 ∧
    LocalsPartialOK W L (Γ.snoc A) (ρ.wk.extendLoc xi.val (.var (Fin.last n))) (T Δ.context) ∧
    FreeMapAgrees (ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc (extendFree φ xi) Subst.id ∧
    (∀ lid l, T Δ.context lid = some l → ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc l.index).isSome →
      CleanVal W S (fun idx => ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal →
        CleanTerm W S (fun idx => ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome) eVal)) ∧
    (∀ idx, ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome ↔
      (ρ.loc idx).isSome ∨ idx = xi.val) := by
  have hΓA : L.E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨lv, hTy⟩
  have hρFresh : ρ.loc xi.val = none := by
    cases hloc : ρ.loc xi.val with
    | none => rfl
    | some e0 =>
      obtain ⟨v0, hv0, _⟩ := hFree.2 xi e0 hloc
      rw [hφfresh] at hv0; cases hv0
  let ρ1 := ρ.wk.extendLoc xi.val (.var (Fin.last n))
  have hF1_iff : ∀ idx : Nat, (ρ1.loc idx).isSome ↔ (ρ.loc idx).isSome ∨ idx = xi.val := by
    intro idx
    by_cases hix : idx = xi.val
    · subst hix; simp [ρ1, VarMap.extendLoc]
    · simp [ρ1, VarMap.extendLoc, VarMap.wk, hix]
  have hF_sub_F1 : ∀ idx : Nat, (ρ.loc idx).isSome → (ρ1.loc idx).isSome :=
    fun idx hi => (hF1_iff idx).mpr (.inl hi)
  have hmonoLoc : ∀ j e0, ρ.wk.loc j = some e0 → ρ1.loc j = some e0 := by
    intro j e0 hj
    by_cases hjx : j = xi.val
    · subst hjx; simp [VarMap.wk, hρFresh] at hj
    · simp [ρ1, VarMap.extendLoc, hjx, hj]
  have hPart1 : LocalsPartialOK W L (Γ.snoc A) ρ1 (T Δ.context) := by
    refine LocalsPartialOK.snocVar hΓA hρFresh hPart fun lid l hl hidx => ?_
    obtain ⟨hb0, hvalNone, _, T_slot, hRep, hEqSlot⟩ := hBind lid l hl hidx
    refine ⟨hb0, hvalNone, T_slot.wk, ?_, typeEq_wk A hEqSlot⟩
    exact Sound.repC_mono_loc (ρ₁ := ρ.wk) (ρ₂ := ρ1) rfl hmonoLoc (Sound.repC_wk L Γ A ρ l.ty T_slot hRep)
  have hCleanT1 : ∀ lid l, T Δ.context lid = some l → (ρ1.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ1.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ1.loc idx).isSome) eVal) := by
    intro lid l hl hact
    rcases (hF1_iff l.index).mp hact with hold | hnew
    · obtain ⟨hcTy, hcVal⟩ := hCleanT lid l hl hold
      exact ⟨cleanVal_mono_free hF_sub_F1 hcTy, fun eVal hv => (hcVal eVal hv).mono_free hF_sub_F1⟩
    · obtain ⟨_, hvalNone, hcTy, _⟩ := hBind lid l hl hnew
      exact ⟨cleanVal_mono_free hF_sub_F1 hcTy, fun _ hv => by rw [hvalNone] at hv; cases hv⟩
  exact ⟨hΓA, rigidDomBelow_snocVar hβ xi.val, hPart1, freeMapAgrees_snocVar hFree hφfresh, hCleanT1, hF1_iff⟩

/-- One ordinary constructor field in the walk over a constructor's telescope: its `FieldCert` gives the
field's type in the current frame `Γ`, and the field's fresh local `xi` extends the frame by that type. -/
theorem ordinaryField_step {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx} {a : U32} {ul : Lvl}
    {nodes : Nat → Option expr_ast.Node}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : StringKnownClean W S) (hkm : GenKnownMatch W g) (huns : Δ.unsafe_ = false)
    (L : LogicalWorld) (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (hnd : ∀ u : U32, W.node u = nodes u.val) (hLnd : L.nodes = nodes)
    {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (φ : U32 → Option (Var n))
    (hΓ : L.E[Γ] ⊢ ok) (hβ : RigidDomBelow ρ.rigid 0)
    (hPart : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ Subst.id)
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal))
    (hClean : CleanTerm W S (fun idx => (ρ.loc idx).isSome) a)
    (hav : ∀ i, Avoids W a i)
    (hfc : FieldCert W T Δ a ul)
    {ra q2 : RawTerm} {unary binary : List (Option U32)} (hGad : GadgetsSound L unary binary)
    (hra : RawTermDenotes nodes a ra) (hUn : Unannotates unary binary ra q2)
    {xi : U32} (hφfresh : φ xi = none)
    (hLoc : ∀ lid l, T Δ.context lid = some l → l.index = xi.val →
      l.ty.Below 0 ∧ l.value = none ∧ ∃ tyExpr, RawTermDenotes nodes tyExpr q2 ∧
        Replays W T Δ (.eval CEnv.empty tyExpr l.ty)) :
    ∃ (u : Lvl) (lv : Level L.ps.length) (A : Expr L.ζ L.ps.length n),
      (ul = Lvl.zero ∨ ∀ ν, u ν ≤ ul ν) ∧ LvlDenotes L.ps u lv ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ a A ∧
      ExprProjTeleOK L.E L.B L.nodes a A ∧
      (L.E[Γ] ⊢ A : .sort lv) ∧
      (∀ a₂ : Expr L.ζ L.ps.length n,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ a a₂ →
        L.E[Γ] ⊢ A ≡ a₂ : .sort lv) ∧
      (L.E[Γ.snoc A] ⊢ ok) ∧
      RigidDomBelow (ρ.wk.extendLoc xi.val (.var (Fin.last n))).rigid 0 ∧
      LocalsPartialOK W L (Γ.snoc A) (ρ.wk.extendLoc xi.val (.var (Fin.last n))) (T Δ.context) ∧
      FreeMapAgrees (ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc (extendFree φ xi) Subst.id ∧
      (∀ lid l, T Δ.context lid = some l → ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc l.index).isSome →
        CleanVal W S (fun idx => ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal →
          CleanTerm W S (fun idx => ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome) eVal)) ∧
      (∀ idx, ((ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc idx).isSome ↔
        (ρ.loc idx).isSome ∨ idx = xi.val) := by
  obtain ⟨u, lv, A, hb, hlv, hD, hP, hTy, huniq⟩ :=
    fieldCert_sound S hSubW hKn hkm huns L hL hLps hLu 0 Γ ρ φ hΓ hβ hPart hFree hCleanT hClean hav hfc
  have hBind : ∀ lid l, T Δ.context lid = some l → l.index = xi.val →
      l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ) := by
    intro lid l hl hidx
    obtain ⟨hb0, hvalNone, tyExpr, htyRaw, hEval⟩ := hLoc lid l hl hidx
    obtain ⟨A_slot, hDenSlot, hPtSlot, hEqSlot⟩ :=
      unannotates_defeq hGad hΓ (sub := Subst.id) hUn (by rw [hLnd]; exact hra) (by rw [hLnd]; exact htyRaw)
        hD hP (by simpa [Expr.subst_id] using hTy)
    have hEqSlot' : L.E[Γ] ⊢ A ≡ A_slot : .sort lv := by simpa [Expr.subst_id] using hEqSlot
    have hmbRa : ra.maxBound ≤ 0 := maxBound_le_of_avoids hnd hra (fun i _ => hav i)
    have hmbQ : q2.maxBound ≤ 0 := Nat.le_trans (unannotates_maxBound_le hUn) hmbRa
    have havTy : ∀ i, Avoids W tyExpr i := fun i => avoids_of_maxBound hnd htyRaw hmbQ (Nat.zero_le i)
    obtain ⟨hCleanTy, T_slot, hRepSlot, hEqT⟩ :=
      binderLocal_masked S hSubW hKn hStr hkm L (fun u => by rw [hnd, hLnd]) hΓ hβ hPart hFree hCleanT
        hEval hL hRes havTy hDenSlot hPtSlot hEqSlot'.right (TypeEq.ofDefEq hEqSlot')
    exact ⟨hb0, hvalNone, hCleanTy, T_slot, hRepSlot, hEqT⟩
  exact ⟨u, lv, A, hb, hlv, hD, hP, hTy, huniq,
    frame_extend S L Γ ρ φ hΓ hβ hTy hPart hFree hCleanT hφfresh hBind⟩

/-- A constructor field's domain whose raw reading names only constants outside `S` or block names, avoids the
block names, and mentions only allowed locals, is clean for `S`. -/
theorem fieldDomain_clean {W : World} {S : U32 → Bool} {F : Nat → Prop} {nodes : Nat → Option expr_ast.Node}
    (hnd : ∀ u : U32, W.node u = nodes u.val) {blk : List U32} {natOcc strOcc : Prop}
    {d : U32} {rr : RawTerm} (hrr : RawTermDenotes nodes d rr)
    (hNames : ∀ c, ConstIn c rr → S c = false ∨ c ∈ blk)
    (hAvoid : ¬ Occ blk natOcc strOcc rr)
    (hFr : ∀ i : U32, FreeIn i rr → F i.val) (hStr : StringKnownClean W S) :
    CleanTerm W S F d := by
  refine ⟨fun c hc => ?_, fun i hi => ?_, fun _ => hStr⟩
  · rcases hNames c (constIn_of_cTermNames hnd hc hrr) with h | h
    · exact h
    · exact (hAvoid (occ_of_constIn h (constIn_of_cTermNames hnd hc hrr))).elim
  · obtain ⟨v, rfl, hv⟩ := freeIn_of_cTermFrees hnd hi hrr
    exact hFr v hv

#print axioms repC_node_congr
#print axioms ordinaryField_step
#print axioms binderLocal_masked
#print axioms fieldCert_sound

end Layered.Check
