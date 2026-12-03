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

theorem cFootprint_of_maskWorld {W : World} {g : GenContextC} {K : U32 → Prop} {S : U32 → Bool} {n : U32}
    (h : CFootprint (maskWorld W S) g K n) : CFootprint W g K n := by
  induction h with
  | ofKey hk => exact .ofKey hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ he ih => exact .step ih (he.transfer (fun _ h => (maskWorld_decl_some h).2) (fun _ _ h => h))

theorem maskWorld_decl_of_clean {W : World} {S : U32 → Bool} {n : U32} (hn : S n = false) :
    (maskWorld W S).decl n = W.decl n := by
  simp [maskWorld, hn]

/-- Agreement with the world carries to its `S`-masked world when every resolved name lies outside `S`. -/
theorem WorldAgreesC.mask {W : World} {g : GenContextC} {S : U32 → Bool} {L : LogicalWorld}
    (hL : WorldAgreesC W g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false) :
    WorldAgreesC (maskWorld W S) g (fun c => S c = false) L where
  declSound n d occ hd hres := hL.declSound n d occ (maskWorld_decl_some hd).2 hres
  resolveSafe n occ hres := by
    obtain ⟨d, hd, hs⟩ := hL.resolveSafe n occ hres
    exact ⟨d, by rw [maskWorld_decl_of_clean (hRes n occ hres)]; exact hd, hs⟩
  resolvesSafeFoot n d hfoot hd hs :=
    hL.resolvesSafeFoot n d (cFootprint_of_maskWorld hfoot) (maskWorld_decl_some hd).2 hs
  spellingsAgree sp hsp := by
    have h := hL.spellingsAgree sp hsp
    cases hg : g.resolve sp with
    | none => simpa [hg] using h
    | some n =>
      simp only [hg] at h ⊢
      cases hS : S n with
      | false => rw [maskWorld_decl_of_clean hS]; exact h
      | true =>
        have hnone : (maskWorld W S).decl n = none := by simp [maskWorld, hS]
        rw [hnone]
        cases hd : W.decl n with
        | none => rw [hd] at h; exact h
        | some d =>
          rw [hd] at h
          simp only at h
          split at h
          · obtain ⟨occ, hres, _⟩ := h
            rw [hRes n occ hres] at hS; cases hS
          · exact h
  knownMatch := GenKnownMatch.maskWorld S hL.knownMatch
  nodesAgree := hL.nodesAgree
  nodesAgreeInv := hL.nodesAgreeInv
  ctorCoordKind := fun n d occ {_} η sSort c hd hres hco =>
    hL.ctorCoordKind n d occ η sSort c (maskWorld_decl_some hd).2 hres hco
  srcLevelsAgree := hL.srcLevelsAgree
  levelsAgree := hL.levelsAgree
  reservedBuiltins := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hL.reservedBuiltins
    exact ⟨fun n d hn hd hs => h1 n d hn (maskWorld_decl_some hd).2 hs,
      fun n d hn hd hs => h2 n d hn (maskWorld_decl_some hd).2 hs,
      fun n d hn hd hs => h3 n d hn (maskWorld_decl_some hd).2 hs,
      fun n d hn hd hs => h4 n d hn (maskWorld_decl_some hd).2 hs, h5⟩
  nativeSound cname op x y r occ rc hcls hop hauth hnr hres hco := by
    have hS := hRes cname occ hres
    have hcls' : W.ClassIs cname .Definition := by
      simpa [World.ClassIs, World.cls, maskWorld_decl_of_clean hS] using hcls
    have hnr' : NativeResult W op x y r := by
      have hNamed : ∀ {b : U32} {k : Option U32}, (maskWorld W S).ReservedSafe k b →
          (maskWorld W S).Named b List.nil r → W.ReservedSafe k b ∧ W.Named b List.nil r := by
        intro b k hrs hnm
        obtain ⟨hk, d, hd, hs⟩ := hrs
        have hSb := (maskWorld_decl_some hd).1
        refine ⟨⟨hk, d, (maskWorld_decl_some hd).2, hs⟩, ?_⟩
        obtain ⟨c, hc, hv⟩ := hnm
        exact ⟨c, by simpa [World.ClassFits, World.cls, maskWorld_decl_of_clean hSb] using hc, hv⟩
      cases op <;> simp only [NativeResult] at hnr ⊢
      all_goals first
        | exact hnr
        | (split at hnr <;> split <;> first
            | (obtain ⟨b, hrs, hnm⟩ := hnr; obtain ⟨h1, h2⟩ := hNamed hrs hnm; exact ⟨b, h1, h2⟩)
            | omega
            | (rename_i h1 h2; exact absurd h2 h1))
    exact hL.nativeSound cname op x y r occ rc hcls' hop hauth hnr' hres hco
  propProjMotiveOK := hL.propProjMotiveOK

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

/-- The walk state of `check_ctor`'s telescope: the opened handles' locals and raw types, the recursive
fields' handles, and the shapes. -/
abbrev CtorWalkState := List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))

/-- The opened locals of a constructor walk only grow, by one per binder. -/
theorem ctorTele_states_append {nodes : Nat → Option expr_ast.Node}
    {P : CtorWalkState → U32 → U32 → CtorWalkState → Prop}
    (hP : ∀ s a x s', P s a x s' → ∃ q, s'.1 = s.1 ++ [q]) {s sF : CtorWalkState} {e ef : U32}
    {xs : List U32} (h : CtorTele nodes P s e xs sF ef) :
    ∃ tail, sF.1 = s.1 ++ tail ∧ tail.length = xs.length := by
  induction h with
  | stop _ _ => exact ⟨[], by simp, rfl⟩
  | pi _ hp _ ih =>
    obtain ⟨q, hq⟩ := hP _ _ _ _ hp
    obtain ⟨tail, ht, hl⟩ := ih
    exact ⟨q :: tail, by rw [ht, hq]; simp, by simp [hl]⟩

/-- The walk over the fields of a constructor's telescope in the phase-2 checker `ckF`, after its parameter
binders: each ordinary field's certificate gives its type in the current frame (or, for a field whose raw
domain mentions the block or a recursive field's local, the residual premise `hExp` does), the field's local
extends the frame, and the caller's motive `P` advances along the ordinary fields; recursive fields leave the
frame unchanged. -/
theorem ctorFields_walk {rows : U32 → Option env.Decl} {W : World} {g : GenContextC} {T : LocalTable}
    {Δ : Ctx} {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl}
    {inds : Slice inductive.Ind} {lvls : Slice U32}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : StringKnownClean W S) (hkm : GenKnownMatch W g) (huns : Δ.unsafe_ = false)
    (L : LogicalWorld) (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (hnd : ∀ u : U32, W.node u = arenaCell ckF.en.t.scope.nodes u.val)
    (hLnd : L.nodes = arenaCell ckF.en.t.scope.nodes)
    (hGad : ∀ g', GadgetsOK ckF.en.t rows g' → GadgetsSound L g'.unary.val g'.binary.val)
    (hOpen : ∀ lid l, T Δ.context lid = some l →
      ∃ tyExpr, ckF.en.locals.val[l.index]? = some (tyExpr, l.value) ∧
        Replays W T Δ (.eval CEnv.empty tyExpr l.ty))
    (hBelow : ∀ lid l, T Δ.context lid = some l → l.value = none → l.ty.Below 0)
    {n0 : Nat}
    (P : (f : Nat) → Metalean.Ctx L.ζ L.ps.length 0 (n0 + f) → (U32 → Option (Var (n0 + f))) → Prop)
    (hOrd : ∀ (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 (n0 + f)) (φ : U32 → Option (Var (n0 + f)))
      (d xi : U32) (u : Lvl) (lv : Level L.ps.length) (A : Expr L.ζ L.ps.length (n0 + f)),
      P f Γ φ → (ul = Lvl.zero ∨ ∀ ν, u ν ≤ ul ν) → LvlDenotes L.ps u lv →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ d A →
      ExprProjTeleOK L.E L.B L.nodes d A → (L.E[Γ] ⊢ A : .sort lv) →
      (∀ a₂ : Expr L.ζ L.ps.length (n0 + f),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ d a₂ →
        L.E[Γ] ⊢ A ≡ a₂ : .sort lv) →
      P (f + 1) (Γ.snoc A) (extendFree φ xi))
    (hExp : ∀ (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 (n0 + f)) (ρ : VarMap L.ζ L.ps.length (n0 + f))
      (φ : U32 → Option (Var (n0 + f))) (d xi : U32) (rr : RawTerm) (rf nm : alloc.vec.Vec U32),
      nm.val = inds.val.map (·.d.name) → P f Γ φ → (L.E[Γ] ⊢ ok) → LocalsPartialOK W L Γ ρ (T Δ.context) → FreeMapAgrees ρ.loc φ Subst.id →
      RawTermDenotes (arenaCell ckF.en.t.scope.nodes) d rr → FieldCert W T Δ d ul →
      ¬ (PosAvoid ckF.en.env ckF.en.context nm rr ∧
        PosIndep ckF.en.t.scope.nodes (alloc.vec.Vec.deref rf) rr) →
      ∃ (u : Lvl) (lv : Level L.ps.length) (A : Expr L.ζ L.ps.length (n0 + f)),
        (ul = Lvl.zero ∨ ∀ ν, u ν ≤ ul ν) ∧ LvlDenotes L.ps u lv ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ d A ∧
        ExprProjTeleOK L.E L.B L.nodes d A ∧ (L.E[Γ] ⊢ A : .sort lv) ∧
        (∀ a₂ : Expr L.ζ L.ps.length (n0 + f),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ d a₂ →
          L.E[Γ] ⊢ A ≡ a₂ : .sort lv) ∧
        ∀ lid l, T Δ.context lid = some l → l.index = xi.val →
          l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
          ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ))
    {s sF : CtorWalkState} {e ef : U32} {xs : List U32}
    (hct : CtorTele (arenaCell ckF.en.t.scope.nodes)
      (CtorStep rows W T Δ ckF np ps ul .Positive inds lvls) s e xs sF ef) :
    ∀ (f : Nat) (Γ : Metalean.Ctx L.ζ L.ps.length 0 (n0 + f)) (ρ : VarMap L.ζ L.ps.length (n0 + f))
      (φ : U32 → Option (Var (n0 + f))) (re : RawTerm),
      P f Γ φ → (L.E[Γ] ⊢ ok) → RigidDomBelow ρ.rigid 0 → LocalsPartialOK W L Γ ρ (T Δ.context) →
      FreeMapAgrees ρ.loc φ Subst.id →
      (∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal)) →
      RawTermDenotes (arenaCell ckF.en.t.scope.nodes) e re →
      (∀ c, ConstIn c re → S c = false ∨ c ∈ inds.val.map (·.d.name)) →
      (∀ i : U32, ¬ FreeIn i re) → re.maxBound ≤ s.1.length →
      np.val ≤ s.1.length →
      (∀ p ∈ s.1, (ρ.loc p.1.val).isSome ∨
        ∃ y ∈ s.2.1.val, arenaCell ckF.en.t.scope.nodes y.val = some (.Free p.1)) →
      (∀ idx, (ρ.loc idx).isSome → ∃ p ∈ s.1, p.1.val = idx) →
      List.Forall₂ (VarOK ckF.en.t.scope.nodes ckF.en.locals) xs (sF.1.drop s.1.length) →
      ∃ (f' : Nat) (Γ' : Metalean.Ctx L.ζ L.ps.length 0 (n0 + f')) (φ' : U32 → Option (Var (n0 + f'))),
        P f' Γ' φ' := by
  have hStepApp : ∀ s a x s', CtorStep rows W T Δ ckF np ps ul .Positive inds lvls s a x s' →
      ∃ q, s'.1 = s.1 ++ [q] := fun _ _ _ _ h => by
    obtain ⟨_, q, _, _, hq, _⟩ := h
    exact ⟨q, hq⟩
  induction hct with
  | stop _ _ =>
    intro f Γ _ φ _ hP _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨f, Γ, φ, hP⟩
  | @pi s s' s'' e a b x ef xs' hc hstep hrest ih =>
    intro f Γ ρ φ re hP hΓ hβ hPart hFree hCleanT hre hreN hreF hreMB hnp hSplit hDom hVar
    obtain ⟨ra0, rb0, rfl, hra0, hrb0⟩ := raw_inv hc hre
    obtain ⟨ck0, q, ra, d, hs', hrf0, _, _, hlt0, hra, hd, harg⟩ := hstep
    have hraEq : ra0 = ra := RawTermDenotes.functional hra0 hra
    subst hraEq
    obtain ⟨tail, htail, _⟩ := ctorTele_states_append hStepApp hrest
    have hdrop : s''.1.drop s.1.length = q :: tail := by
      rw [htail, hs']; simp
    rw [hdrop] at hVar
    obtain ⟨hVq, hVrest⟩ : VarOK ckF.en.t.scope.nodes ckF.en.locals x q ∧
        List.Forall₂ (VarOK ckF.en.t.scope.nodes ckF.en.locals) xs' tail := by
      cases hVar with
      | cons h1 h2 => exact ⟨h1, h2⟩
    have hdrop' : s''.1.drop s'.1.length = tail := by rw [htail]; simp
    rw [← hdrop'] at hVrest
    obtain ⟨tyq, valq, hcx, hlq, hrq⟩ := hVq
    obtain ⟨hfc, hlenq, ⟨a1, hloc1⟩, ⟨g', hgOK, hUn⟩, _, hpos⟩ := harg.2 hnp
    obtain ⟨cA, cB, nm, po, hnm, _, _, _, _, _, _, _, _, _, _, _, _, hcase⟩ := hpos rfl
    have hmbRe : max ra0.maxBound (rb0.maxBound - 1) ≤ s.1.length := hreMB
    have hlen' : s'.1.length = s.1.length + 1 := by rw [hs']; simp
    have hreN' : ∀ c, ConstIn c rb0 → S c = false ∨ c ∈ inds.val.map (·.d.name) :=
      fun c hc => hreN c (.inr hc)
    have hreF' : ∀ i : U32, ¬ FreeIn i rb0 := fun i hi => hreF i (.inr hi)
    have hrbMB : rb0.maxBound ≤ s'.1.length := by rw [hlen']; omega
    rcases hcase with ⟨_, _, hrfEq⟩ | ⟨_, _, _, _, _, _, _, hrfEq, _, _, _⟩
    · -- an ordinary field
      let rr := ra0.substBlock (s.1.map fun q => RawTerm.free q.1) 0
      have hφfresh : φ q.1 = none := by
        cases hφq : φ q.1 with
        | none => rfl
        | some v =>
          have h1 := hFree.1 q.1 v hφq
          obtain ⟨p, hp, hpq⟩ := hDom q.1.val (by simp [h1])
          have := hlt0 p hp
          omega
      have hLoc : ∀ lid l, T Δ.context lid = some l → l.index = q.1.val →
          l.ty.Below 0 ∧ l.value = none ∧ ∃ tyExpr,
            RawTermDenotes (arenaCell ckF.en.t.scope.nodes) tyExpr q.2 ∧
            Replays W T Δ (.eval CEnv.empty tyExpr l.ty) := by
        intro lid l hl hidx
        obtain ⟨tyE, hget, hev⟩ := hOpen lid l hl
        rw [hidx, hloc1] at hget
        have hE : a1 = tyE ∧ none = l.value := by simpa using hget
        obtain ⟨rfl, hvn⟩ := hE
        rw [hloc1] at hlq
        have hE2 : a1 = tyq ∧ none = valq := by simpa using hlq
        obtain ⟨rfl, _⟩ := hE2
        exact ⟨hBelow lid l hl hvn.symm, hvn.symm, a1, hrq, hev⟩
      have hNext : ∀ (u : Lvl) (lv : Level L.ps.length) (A : Expr L.ζ L.ps.length (n0 + f)),
          (ul = Lvl.zero ∨ ∀ ν, u ν ≤ ul ν) → LvlDenotes L.ps u lv →
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ d A →
          ExprProjTeleOK L.E L.B L.nodes d A → (L.E[Γ] ⊢ A : .sort lv) →
          (∀ a₂ : Expr L.ζ L.ps.length (n0 + f),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ d a₂ →
            L.E[Γ] ⊢ A ≡ a₂ : .sort lv) →
          (∀ lid l, T Δ.context lid = some l → l.index = q.1.val →
            l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
            ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ)) →
          ∃ (f' : Nat) (Γ' : Metalean.Ctx L.ζ L.ps.length 0 (n0 + f')) (φ' : U32 → Option (Var (n0 + f'))),
            P f' Γ' φ' := by
        intro u lv A hb hlv hD hP' hTy huniq hBind
        obtain ⟨hΓA, hβ1, hPart1, hFree1, hCleanT1, hF1⟩ :=
          frame_extend S L Γ ρ φ hΓ hβ hTy hPart hFree hCleanT hφfresh hBind
        refine ih (f + 1) (Γ.snoc A) _ (extendFree φ q.1) rb0
          (hOrd f Γ φ d q.1 u lv A hP hb hlv hD hP' hTy huniq) hΓA hβ1 hPart1 hFree1 hCleanT1 hrb0
          hreN' hreF' hrbMB (by rw [hlen']; omega) ?_ ?_ hVrest
        · intro p hp
          rw [hs'] at hp
          rcases List.mem_append.mp hp with hp | hp
          · rcases hSplit p hp with h | h
            · exact .inl ((hF1 p.1.val).mpr (.inl h))
            · rw [hrfEq]; exact .inr h
          · rw [List.mem_singleton.mp hp]
            exact .inl ((hF1 q.1.val).mpr (.inr rfl))
        · intro idx hidx
          rcases (hF1 idx).mp hidx with h | rfl
          · obtain ⟨p, hp, hpe⟩ := hDom idx h
            exact ⟨p, by rw [hs']; exact List.mem_append_left _ hp, hpe⟩
          · exact ⟨q, by rw [hs']; simp, rfl⟩
      by_cases hAI : PosAvoid ckF.en.env ckF.en.context nm rr ∧
          PosIndep ckF.en.t.scope.nodes (alloc.vec.Vec.deref s.2.1) rr
      · have hClean : CleanTerm W S (fun idx => (ρ.loc idx).isSome) d := by
          refine fieldDomain_clean hnd hd (blk := (alloc.vec.Vec.deref nm).val) (fun c hc => ?_) hAI.1
            (fun i hi => ?_) hStr
          · rcases constIn_substBlock hc with h | ⟨a', ha', h⟩
            · rcases hreN c (.inl h) with h' | h'
              · exact .inl h'
              · right; simpa [alloc.vec.Vec.deref, hnm] using h'
            · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha'
              exact h.elim
          · rcases freeIn_substBlock hi with h | ⟨a', ha', h⟩
            · exact (hreF i (.inl h)).elim
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha'
              have hpi : p.1 = i := h
              subst hpi
              rcases hSplit p hp with h' | ⟨y, hy, hcy⟩
              · exact h'
              · exact (hAI.2 y (by simpa [alloc.vec.Vec.deref] using hy) p.1 hcy hi).elim
        have hmb0 : rr.maxBound ≤ 0 := by
          have h1 := rawTerm_substBlock_free_maxBound (fvs := s.1.map (·.1)) (r := ra0)
            (by simp; omega)
          simp only [List.map_map] at h1
          exact Nat.le_of_eq h1
        have hav : ∀ i, Avoids W d i := fun i => avoids_of_maxBound hnd hd hmb0 (Nat.zero_le i)
        obtain ⟨u, lv, A, hb, hlv, hD, hP', hTy, huniq, -⟩ :=
          ordinaryField_step S hSubW hKn hStr hkm huns L hL hRes hLps hLu hnd hLnd Γ ρ φ hΓ hβ hPart hFree
            hCleanT hClean hav hfc (hGad g' hgOK) hd hUn hφfresh hLoc
        have hBind : ∀ lid l, T Δ.context lid = some l → l.index = q.1.val →
            l.ty.Below 0 ∧ l.value = none ∧ CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
            ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ) := by
          intro lid l hl hidx
          obtain ⟨hb0, hvalNone, tyExpr, htyRaw, hEval⟩ := hLoc lid l hl hidx
          obtain ⟨A_slot, hDenSlot, hPtSlot, hEqSlot⟩ :=
            unannotates_defeq (hGad g' hgOK) hΓ (sub := Subst.id) hUn (by rw [hLnd]; exact hd)
              (by rw [hLnd]; exact htyRaw) hD hP' (by simpa [Expr.subst_id] using hTy)
          have hEqSlot' : L.E[Γ] ⊢ A ≡ A_slot : .sort lv := by simpa [Expr.subst_id] using hEqSlot
          have hmbQ : q.2.maxBound ≤ 0 := Nat.le_trans (unannotates_maxBound_le hUn) hmb0
          have havTy : ∀ i, Avoids W tyExpr i := fun i => avoids_of_maxBound hnd htyRaw hmbQ (Nat.zero_le i)
          obtain ⟨hCleanTy, T_slot, hRepSlot, hEqT⟩ :=
            binderLocal_masked S hSubW hKn hStr hkm L (fun u => by rw [hnd, hLnd]) hΓ hβ hPart hFree hCleanT
              hEval hL hRes havTy hDenSlot hPtSlot hEqSlot'.right (TypeEq.ofDefEq hEqSlot')
          exact ⟨hb0, hvalNone, hCleanTy, T_slot, hRepSlot, hEqT⟩
        exact hNext u lv A hb hlv hD hP' hTy huniq hBind
      · obtain ⟨u, lv, A, hb, hlv, hD, hP', hTy, huniq, hBind⟩ :=
          hExp f Γ ρ φ d q.1 rr s.2.1 nm hnm hP hΓ hPart hFree hd hfc hAI
        exact hNext u lv A hb hlv hD hP' hTy huniq hBind
    · -- a recursive field: the frame stays
      refine ih f Γ ρ φ rb0 hP hΓ hβ hPart hFree hCleanT hrb0 hreN' hreF' hrbMB (by rw [hlen']; omega)
        ?_ ?_ hVrest
      · intro p hp
        rw [hs'] at hp
        rcases List.mem_append.mp hp with hp | hp
        · rcases hSplit p hp with h | ⟨y, hy, hcy⟩
          · exact .inl h
          · exact .inr ⟨y, by rw [hrfEq]; exact List.mem_append_left _ hy, hcy⟩
        · rw [List.mem_singleton.mp hp]
          exact .inr ⟨x, by rw [hrfEq]; simp, hcx⟩
      · intro idx hidx
        obtain ⟨p, hp, hpe⟩ := hDom idx hidx
        exact ⟨p, by rw [hs']; exact List.mem_append_left _ hp, hpe⟩

#print axioms repC_node_congr
#print axioms ordinaryField_step
#print axioms ctorFields_walk
#print axioms binderLocal_masked
#print axioms WorldAgreesC.mask
#print axioms fieldCert_sound

end Layered.Check
