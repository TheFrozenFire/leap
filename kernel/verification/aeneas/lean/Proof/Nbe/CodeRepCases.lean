import Proof.Nbe.CodeRepCoherence

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Related types and the acceptance cases of the declarative route

Two type codes are related when, each represented on its own side into one
common telescope, their representations are joined by typed type equalities.
Transport between them never executes a middle code: it goes through
representation coherence and declarative transitivity.

The acceptance cases:
- `convPi` opening: the kernel compares two Π types' bodies at one fresh rigid
  variable; the bodies' relatedness under that binder, substituted at a related
  pair of arbitrary (non-rigid) arguments, relates the actual instantiations
  (`convPi_generic_bodies`, `convPi_opening`).
- A Π exposed by evaluating a type term: its representation is a formed Π
  equal to the substituted term (`eval_exposed_pi`).
- Argument conversion in the kernel's recorded orientation `conv D ta`: the
  argument's representation transports to the function's domain and the
  application is represented (`argument_conversion`). -/

open SExpr

open Classical in
/-- The correspondence extended by a fresh rigid variable as telescope variable
`0`, every other variable one further out. -/
noncomputable def RigidMap.bind (ξ : RigidMap) (k : Nat) (D : CVal) : RigidMap :=
  fun k' D' => if k' = k ∧ D' = D then some 0 else (ξ k' D').map Nat.succ

theorem RigidMap.bind_self (ξ : RigidMap) (k : Nat) (D : CVal) : ξ.bind k D k D = some 0 := by
  simp [RigidMap.bind]

theorem RigidMap.bind_other {ξ : RigidMap} {k D k' D' i} (hfresh : ξ k D = none)
    (h : ξ k' D' = some i) : ξ.bind k D k' D' = some (i + 1) := by
  have hne : ¬ (k' = k ∧ D' = D) := by
    rintro ⟨rfl, rfl⟩; rw [hfresh] at h; cases h
  simp [RigidMap.bind, hne, h]

theorem SubOK.weaken_target {Θ Γ s B u} (hS : SubOK Θ Γ s) (hB : Formed Θ B u) :
    SubOK (B :: Θ) Γ (rename Nat.succ ∘ s) := by
  refine ⟨.cons hB, fun i A hA => ?_⟩
  rw [← rename_subst]
  exact Typed.weaken (hS.2 i A hA) (.cons hB)

theorem TyConv.rename {Γ A B Δ ρ} (h : TyConv Γ A B) (hR : RenOK Δ Γ ρ) :
    TyConv Δ (A.rename ρ) (B.rename ρ) := by
  induction h with
  | refl => exact .refl
  | step _ hs ih => exact .step ih (TmEq.rename hs hR)

/-- **Weakening** of representations by a fresh binder of the target telescope. -/
theorem CodeRep.weaken {W : World} {ξ : RigidMap} {Θ : Tele} {k D B u} (hfresh : ξ k D = none)
    (hB : Formed Θ B u) {c e A} (h : CodeRep W ξ Θ c e A) :
    CodeRep W (ξ.bind k D) (B :: Θ) c (e.rename Nat.succ) (A.rename Nat.succ) := by
  have hc : DJ (.ctx (B :: Θ)) := .cons hB
  induction h with
  | rigid hξ hl _ hDA ihD =>
    refine .rigid (RigidMap.bind_other hfresh hξ) ?_ ihD (TmEq.weaken hDA hc)
    simp only [Tele.lookup, hl, Option.map_some]
  | spine hX hY _ _ ihf iha =>
    rw [inst1_rename]
    have hX' := Typed.weaken hX hc
    exact .spine hX' (Typed.rename hY ((RenOK.weaken hc).up hX')) ihf iha
  | sort => exact .sort hc
  | conv _ hAB ih => exact .conv ih (TmEq.weaken hAB hc)
  | lam hS hsome _ hd hb hT ihrep =>
    rw [rename_subst, rename_subst]
    exact .lam (hS.weaken_target hB) hsome (fun i A c hm hA hcell => by
      have := ihrep i A c hm hA hcell; rwa [rename_subst] at this) hd hb hT
  | pi hS hsome _ hd hb hT ihrep =>
    rw [rename_subst, rename_subst]
    exact .pi (hS.weaken_target hB) hsome (fun i A c hm hA hcell => by
      have := ihrep i A c hm hA hcell; rwa [rename_subst] at this) hd hb hT
  | lamType hS hsome _ hDt _ hb hBb hC ihrep ihd =>
    rw [rename_subst]
    refine .lamType (hS.weaken_target hB) hsome (fun i A c hm hA hcell => by
      have := ihrep i A c hm hA hcell; rwa [rename_subst] at this) hDt ?_ hb hBb hC
    have := ihd; rwa [rename_subst] at this

/-- Instantiating a family lifted over one more binder at the new variable
gives it back. -/
theorem SExpr.inst1_lift_var0 (Y : SExpr) : (Y.rename (upRen Nat.succ)).inst1 (.var 0) = Y := by
  simp only [inst1, subst_rename]
  conv_rhs => rw [← subst_var Y]
  congr 1
  funext i
  cases i <;> rfl

/-- **Related type codes**: each side's code represents a type in the common
telescope, and the two representations are joined by typed type equalities. -/
def TyRel (WL : World) (ξL : RigidMap) (WR : World) (ξR : RigidMap) (Θ : Tele) (P Q : CVal) :
    Prop :=
  ∃ A B u v, CodeRep WL ξL Θ P A (.sort u) ∧ CodeRep WR ξR Θ Q B (.sort v) ∧ TyConv Θ A B

/-- The universe of a typed type: a represented Π is formed. -/
theorem CodeRep.pi_formed {W : World} {ξ : RigidMap} {Θ : Tele} {c X Y S}
    (h : CodeRep W ξ Θ c (.pi X Y) S) : ∃ u v, Formed Θ X u ∧ Formed (X :: Θ) Y v := by
  obtain ⟨u, v, hX, hY, -⟩ := h.typed.pi_inv
  exact ⟨u, v, hX, hY⟩

/-- **`convPi`, generic bodies**: the kernel instantiates both Π types at one
fresh rigid variable of the left domain; relatedness of those bodies under the
binder, with representations coherent, is a chain between the two Π types'
represented codomains under the left domain. -/
theorem convPi_generic_bodies (hinj : PiInjective) {WL WR : World} {ξL ξR : RigidMap} {Θ : Tele}
    {ΔL ΔR d σ b d' σ' b' X Y X' Y' SL SR k dx Xd Xd' ud ud' bx by'}
    (hx : CodeRep WL ξL Θ (.pi d σ b) (.pi X Y) SL) (hy : CodeRep WR ξR Θ (.pi d' σ' b') (.pi X' Y') SR)
    (hdom : TyConv Θ X X')
    (hdxL : CodeRep WL ξL Θ dx Xd (.sort ud)) (hXd : TyEq Θ Xd X ud)
    (hdxR : CodeRep WR ξR Θ dx Xd' (.sort ud')) (hXd' : TyEq Θ Xd' X ud')
    (hfL : ξL k dx = none) (hfR : ξR k dx = none)
    (hbx : Derives WL ΔL (.inst (.pi d σ b) (.rigidVar k dx) bx))
    (hby : Derives WR ΔR (.inst (.pi d' σ' b') (.rigidVar k dx) by'))
    (ih : TyRel WL (ξL.bind k dx) WR (ξR.bind k dx) (X :: Θ) bx by')
    (hnl : bx.NoLamType) (hnr : by'.NoLamType) :
    TyConv (X :: Θ) Y Y' := by
  obtain ⟨uX, _, hX, _⟩ := hx.pi_formed
  have hc : DJ (.ctx (X :: Θ)) := .cons hX
  -- The fresh variable on each side represents telescope variable `0`.
  have hvL : CodeRep WL (ξL.bind k dx) (X :: Θ) (.rigidVar k dx) (.var 0) (X.rename Nat.succ) :=
    .rigid (RigidMap.bind_self ξL k dx) rfl (hdxL.weaken hfL hX) (TmEq.weaken hXd hc)
  have hvR : CodeRep WR (ξR.bind k dx) (X :: Θ) (.rigidVar k dx) (.var 0) (X'.rename Nat.succ) :=
    (CodeRep.rigid (RigidMap.bind_self ξR k dx) rfl (hdxR.weaken hfR hX) (TmEq.weaken hXd' hc)).convs
      (hdom.rename (RenOK.weaken hc))
  obtain ⟨t, _, ht, htY⟩ := CodeRep.pi_inst hinj (hx.weaken hfL hX) hvL hbx
  obtain ⟨t', _, ht', htY'⟩ := CodeRep.pi_inst hinj (hy.weaken hfR hX) hvR hby
  rw [inst1_lift_var0] at htY htY'
  obtain ⟨A, B, _, _, hA, hB, hAB⟩ := ih
  exact (TyConv.head (DJ.symm htY) (TyConv.head (ht.coherent hnl hA) hAB)).trans
    (TyConv.head (DJ.symm (ht'.coherent hnr hB)) (TyConv.step .refl htY'))

/-- **`convPi` opening at related non-rigid arguments**: with the codomains
under the binder related, instantiating the two Π types at a
related pair of arbitrary arguments gives related types. -/
theorem convPi_opening (hinj : PiInjective) {WL WR : World} {ξL ξR : RigidMap} {Θ : Tele}
    {ΔL ΔR d σ b d' σ' b' X Y X' Y' SL SR a₀ a₁ a₀' a₁' τ₀ τ₁}
    (hx : CodeRep WL ξL Θ (.pi d σ b) (.pi X Y) SL) (hy : CodeRep WR ξR Θ (.pi d' σ' b') (.pi X' Y') SR)
    (hbody : TyConv (X :: Θ) Y Y')
    (ha₀ : CodeRep WL ξL Θ a₀ a₀' X) (ha₁ : CodeRep WR ξR Θ a₁ a₁' X') (haa : TmEq Θ a₀' a₁' X)
    (h₀ : Derives WL ΔL (.inst (.pi d σ b) a₀ τ₀)) (h₁ : Derives WR ΔR (.inst (.pi d' σ' b') a₁ τ₁)) :
    TyRel WL ξL WR ξR Θ τ₀ τ₁ := by
  obtain ⟨_, vY, _, hY⟩ := hx.pi_formed
  obtain ⟨t₀, v₀, ht₀, hty₀⟩ := CodeRep.pi_inst hinj hx ha₀ h₀
  obtain ⟨t₁, v₁, ht₁, hty₁⟩ := CodeRep.pi_inst hinj hy ha₁ h₁
  have ha₁X : Typed Θ a₁' X := TmEq.right haa
  have hsub : TyConv Θ (Y.inst1 a₁') (Y'.inst1 a₁') :=
    hbody.subst (SubOK.scons (DJ.valid ha₁X) ha₁X)
  refine ⟨t₀, t₁, v₀, v₁, ht₀, ht₁, ?_⟩
  exact TyConv.head hty₀ (TyConv.head (Formed.inst1_eq hY (TmEq.left haa) haa)
    (hsub.trans (TyConv.step .refl (DJ.symm hty₁))))

/-- **A Π exposed by evaluation**: evaluating a represented type term to a Π
closure gives a formed Π, equal to the substituted term. -/
theorem eval_exposed_pi (hinj : PiInjective) {W : World} {ξ : RigidMap} {Θ : Tele}
    {Δ σ e d' σ' b' Γ s E u} (hE : EnvCodeRep W ξ Θ e σ Γ s) (hR : TermRep W σ.subst e E)
    (hT : Formed Γ E u) (hev : Derives W Δ (.eval σ e (.pi d' σ' b'))) :
    ∃ X Y uX vY, CodeRep W ξ Θ (.pi d' σ' b') (.pi X Y) (.sort u) ∧ Formed Θ X uX ∧
      Formed (X :: Θ) Y vY ∧ TmEq Θ (.pi X Y) (E.subst s) (.sort u) := by
  obtain ⟨e', hrep, heq⟩ := hev.bridge (ξ := ξ) (Θ := Θ) hinj Γ s E _ hE hR hT
  obtain ⟨Γ', s', D, Bb, T, -, -, -, -, -, -, rfl, -⟩ := hrep.pi_inv
  obtain ⟨uX, vY, hX, hY⟩ := hrep.pi_formed
  exact ⟨_, _, uX, vY, hrep, hX, hY, heq⟩

/-- **Argument conversion in the recorded orientation**: the kernel checked
`conv D ta`, the function's domain code against the argument's inferred type
(either orientation is accepted). Related representations of `D` and `ta`,
coherent with the domain the function is represented at and with the type the
argument is represented at, transport the argument to the domain; then the
application is represented by an expression equal to the application of the
representations. -/
theorem argument_conversion (hinj : PiInjective) {W : World} {ξ : RigidMap} {Θ : Tele}
    {Δ F A R f a X Y uX vY Dc ta Xd Td Ta uD uT}
    (hF : CodeRep W ξ Θ F f (.pi X Y)) (hX : Formed Θ X uX) (hY : Formed (X :: Θ) Y vY)
    (hA : CodeRep W ξ Θ A a Ta)
    (hD : CodeRep W ξ Θ Dc Xd (.sort uD)) (hXd : TyEq Θ Xd X uD)
    (hta : CodeRep W ξ Θ ta Td (.sort uT)) (hTd : TyEq Θ Td Ta uT)
    (hnD : Dc.NoLamType) (hnT : ta.NoLamType)
    (hconv : TyRel W ξ W ξ Θ Dc ta ∨ TyRel W ξ W ξ Θ ta Dc)
    (happ : Derives W Δ (.apply F A R)) :
    ∃ r, CodeRep W ξ Θ R r (Y.inst1 a) ∧ TmEq Θ r (.app f a) (Y.inst1 a) := by
  have hchain : TyConv Θ X Ta := by
    rcases hconv with ⟨XD, TA, _, _, hXD, hTA, hXT⟩ | ⟨TA, XD, _, _, hTA, hXD, hTX⟩
    · exact TyConv.head (DJ.symm hXd) (TyConv.head (hD.coherent hnD hXD)
        (hXT.trans (TyConv.head (DJ.symm (hta.coherent hnT hTA)) (TyConv.step .refl hTd))))
    · exact TyConv.head (DJ.symm hXd) (TyConv.head (hD.coherent hnD hXD)
        (hTX.symm.trans (TyConv.head (DJ.symm (hta.coherent hnT hTA)) (TyConv.step .refl hTd))))
  exact happ.bridge (ξ := ξ) (Θ := Θ) hinj f a X Y uX vY hX hY hF (hA.convs hchain.symm)

end Kernel.Proof.Nbe
