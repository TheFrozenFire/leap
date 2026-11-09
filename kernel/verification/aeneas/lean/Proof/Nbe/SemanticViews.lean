import Proof.Nbe.SemanticInst

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

variable {history : Spec.DeclHistory}

/-! # The views of a ready type: grading and denotation

The realizations of a complete ready type in a complete frame are graded, by
induction on the realization (`realizesGraded`). A neutral type denotes a
member of the universe its readiness places it in. A Π view's domain is a
ready type by `ReadyPiParts`; its fibres are realized at every fresh level, so
the fibre is taken at a level fresh for the domain, the captured environment
and the instantiating values, where binding the variable keeps the
instantiation and the environment satisfied, and every view of the domain
means the domain's denotation, which contains the variable's value: the
domain is an evaluation result, or a complete λ type's domain, so it is not a
λ type (`DerivesS.complete`). A directly witnessed certificate's selected view
is a realization, so it is graded (`readyViewsGraded`), and it means the
code's denotation (`ViewDen.denotes`), which gives a declared type's source
denotation from its selected view (`ViewDen.declared_member`). -/

universe v

variable {V : Type v} [SetTheory V]

/-- **The realizations of a ready type are graded**, for a complete type in a
complete frame of a world whose stored declaration terms are closed, from the
typed fundamental lemma, the readiness of Π types' parts, realization meeting
denotation, fresh-variable invariance and leaf preservation. -/
theorem realizesGraded {W : World} {R : Reading V} (hRS : ReadySound W R)
    (hPP : ReadyPiParts W) (hRD : RealizesDenote W R) (hFI : FreshInvariant W R)
    (hLS : LeafSatPreserved W R) (hW : WorldComplete W) :
    ∀ Δ θ τ T, SemWorld history W R → FrameSat W R Δ θ → FrameComplete W Δ → CVal.Complete W τ →
      LeafSat W R Δ θ τ → ReadyTypeSat W R Δ θ τ → TypeRealizes W Δ R θ τ T → T.Graded := by
  intro Δ θ τ T hSW hFS hΔc hτc hL hτ hT
  suffices h : ∀ f, Sem W R f → ∀ Δ θ τ T, f = .realizes Δ θ τ T → FrameSat W R Δ θ →
      FrameComplete W Δ → CVal.Complete W τ → LeafSat W R Δ θ τ → ReadyTypeSat W R Δ θ τ → T.Graded from
    h _ hT Δ θ τ T rfl hFS hΔc hτc hL hτ
  intro f hf
  induction hf with
  | rSort =>
    intro _ _ _ _ he _ _ _ _ _
    cases he
    exact IsTy_univ _
  | rNeutral hX _ =>
    intro _ _ _ _ he hFS _ _ hL hτ
    cases he
    obtain ⟨u, ι, hr, hent⟩ := hτ
    obtain ⟨θ₁, hθ₁⟩ := InstVal.exists hRS hSW hFS hr.readyInst hent
    have hrel := (hRS _ _ _ _ hSW hFS ⟨hr, hent⟩ hL).2.1 _ hX
    exact IsTy_of_mem_univ (hrel.2.2.2 θ₁ hθ₁ _ (Interp.atom_iff.mpr .sort))
  | @rPi Δ θ d σ b dc D β Bk B hd hD hβ hB he ihD ihB =>
    intro _ _ _ _ heq hFS hΔc hPc hL hτ
    cases heq
    have hrf : ∀ i l, Δ.locals i = some l → l.ty.Below 0 := fun i l hl => (hFS i l hl).1
    obtain ⟨u, ι, hr, hent⟩ := hτ
    obtain ⟨⟨u', hdc⟩, hbody⟩ := hPP.1 Δ d σ b u ι hr dc hd
    have hdcC : ValComplete W dc := by
      obtain ⟨s, hs⟩ := hd.sized
      exact (hs.complete hW hΔc) (hPc.pi_env.mono fun _ hi => Or.inl hi)
    have hcells : ∀ i c, ClosureMentions W d b i → σ.cell i = some c → LeafSat W R Δ θ c :=
      fun _ _ hi hc => hL.pi_cell hi hc
    have hLdc := (hLS Δ θ σ d hFS fun i c hi hc => hcells i c (Or.inl hi) hc).1 dc hd
    have hRdc : ReadyTypeSat W R Δ θ dc := ⟨u', ι, hdc, hent⟩
    have hDg := ihD Δ θ dc D rfl hFS hΔc hdcC.1 hLdc hRdc
    obtain ⟨⟨ydc, hydc⟩, hreldc⟩ := hRS Δ θ dc _ hSW hFS ⟨hdc, hent⟩ hLdc
    have hgdc := (hreldc.1 ydc hydc).2.1
    have hDm : D.meaning = ydc := hRD Δ θ dc D ydc hSW hFS hLdc hgdc hRdc hdcC.2 hD hydc
    refine ⟨hDg.isTy, fun x hx => ?_⟩
    obtain ⟨k, -, hk1, hk2⟩ := exists_fresh (dc :: ι.map (·.val)) [σ] 0
    have hσk : σ.Fresh k := hk2 σ (by simp)
    have hdck : dc.Fresh k := hk1 dc (by simp)
    have hιk : ∀ e ∈ ι, e.val.Fresh k := fun e he =>
      hk1 e.val (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
    have hFS₂ := hFS.bind hFI k dc x
    have hLdc₂ : LeafSat W R Δ (θ.bind k dc x) dc := ((hFI Δ θ k dc x dc hrf hdck).2.2.2).mp hLdc
    have hHS : HeadSat W R Δ (θ.bind k dc x) (.rigid k dc) := fun T' hT' => by
      rw [Valuation.bind_rigid]
      have hT'θ := ((hFI Δ θ k dc x dc hrf hdck).2.1 T').mpr hT'
      rw [hRD Δ θ dc T' ydc hSW hFS hLdc hgdc hRdc hdcC.2 hT'θ hydc, ← hDm]
      exact hx
    have hLv₂ := LeafSat.rigidVar hHS hLdc₂
    have hcells₂ : ∀ i c, Mentions W b i → (σ.push (.rigidVar k dc)).cell i = some c →
        LeafSat W R Δ (θ.bind k dc x) c := by
      intro i c hi hc
      cases i with
      | zero =>
        simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
        subst hc; exact hLv₂
      | succ i =>
        simp only [CEnv.cell_push_succ] at hc
        exact ((hFI Δ θ k dc x c hrf (hσk.cell hc)).2.2.2).mp (hcells i c (Or.inr hi) hc)
    have hβk := hβ k hσk hdck
    have hβC : ValComplete W (β k) := by
      obtain ⟨s, hs⟩ := hβk.sized
      exact (hs.complete hW hΔc) (EnvComplete.push (m := Mentions W b) (hPc.pi_env.mono fun _ hi => Or.inr hi)
        ⟨.rigid hdcC.1 (by simp) (by simp), fun h => h⟩)
    have hLβ := (hLS Δ _ _ b hFS₂ hcells₂).1 (β k) hβk
    obtain ⟨u'', ι', hβr, hsub⟩ := hbody k (β k) hσk hdck hβk
    have hRβ : ReadyTypeSat W R Δ (θ.bind k dc x) (β k) := ⟨u'', ι', hβr, fun e he => by
      rcases hsub e he with he' | he'
      · exact ((hFI Δ θ k dc x e.val hrf (hιk e he')).2.2.2).mp (hent e he')
      · rw [he']; exact hLv₂⟩
    exact (he k hσk hdck x hx).graded
      (ihB k hσk hdck x hx Δ _ (β k) (Bk k x) rfl hFS₂ hΔc hβC.1 hLβ hRβ)
  | @rLamType Δ θ d σ b D β Bk B hD hβ hB he ihD ihB =>
    intro _ _ _ _ heq hFS hΔc hPc hL hτ
    cases heq
    have hrf : ∀ i l, Δ.locals i = some l → l.ty.Below 0 := fun i l hl => (hFS i l hl).1
    obtain ⟨u, ι, hr, hent⟩ := hτ
    obtain ⟨⟨u', hdr⟩, hbody⟩ := hPP.2 Δ d σ b u ι hr
    obtain ⟨hdC, henv⟩ := hPc.lamType_inv
    have hcells : ∀ i c, Mentions W b (i + 1) → σ.cell i = some c → LeafSat W R Δ θ c :=
      fun _ _ hi hc => hL.lamType_cell hi hc
    have hLd := hL.lamType_dom
    have hRd : ReadyTypeSat W R Δ θ d := ⟨u', ι, hdr, hent⟩
    have hDg := ihD Δ θ d D rfl hFS hΔc hdC.1 hLd hRd
    obtain ⟨⟨yd, hyd⟩, hreld⟩ := hRS Δ θ d _ hSW hFS ⟨hdr, hent⟩ hLd
    have hgd := (hreld.1 yd hyd).2.1
    have hDm : D.meaning = yd := hRD Δ θ d D yd hSW hFS hLd hgd hRd hdC.2 hD hyd
    refine ⟨hDg.isTy, fun x hx => ?_⟩
    obtain ⟨k, -, hk1, hk2⟩ := exists_fresh (d :: ι.map (·.val)) [σ] 0
    have hσk : σ.Fresh k := hk2 σ (by simp)
    have hdk : d.Fresh k := hk1 d (by simp)
    have hιk : ∀ e ∈ ι, e.val.Fresh k := fun e he =>
      hk1 e.val (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
    have hFS₂ := hFS.bind hFI k d x
    have hLd₂ : LeafSat W R Δ (θ.bind k d x) d := ((hFI Δ θ k d x d hrf hdk).2.2.2).mp hLd
    have hHS : HeadSat W R Δ (θ.bind k d x) (.rigid k d) := fun T' hT' => by
      rw [Valuation.bind_rigid]
      have hT'θ := ((hFI Δ θ k d x d hrf hdk).2.1 T').mpr hT'
      rw [hRD Δ θ d T' yd hSW hFS hLd hgd hRd hdC.2 hT'θ hyd, ← hDm]
      exact hx
    have hLv₂ := LeafSat.rigidVar hHS hLd₂
    have hcells₂ : ∀ i c, Mentions W b i → (σ.push (.rigidVar k d)).cell i = some c →
        LeafSat W R Δ (θ.bind k d x) c := by
      intro i c hi hc
      cases i with
      | zero =>
        simp only [CEnv.cell_push_zero, Option.some.injEq] at hc
        subst hc; exact hLv₂
      | succ i =>
        simp only [CEnv.cell_push_succ] at hc
        exact ((hFI Δ θ k d x c hrf (hσk.cell hc)).2.2.2).mp (hcells i c hi hc)
    have hβk := hβ k hdk hσk
    have hβC : CVal.Complete W (β k) := by
      obtain ⟨s, hs⟩ := hβk.sized
      exact (hs.complete hW hΔc) (EnvComplete.push (m := Mentions W b) henv
        ⟨.rigid hdC.1 (by simp) (by simp), fun h => h⟩)
    have hLβ := (hLS Δ _ _ b hFS₂ hcells₂).2 (β k) hβk
    obtain ⟨u'', ι', hβr, hsub⟩ := hbody k (β k) hσk hdk hβk
    have hRβ : ReadyTypeSat W R Δ (θ.bind k d x) (β k) := ⟨u'', ι', hβr, fun e he => by
      rcases hsub e he with he' | he'
      · exact ((hFI Δ θ k d x e.val hrf (hιk e he')).2.2.2).mp (hent e he')
      · rw [he']; exact hLv₂⟩
    exact (he k hdk hσk x hx).graded
      (ihB k hdk hσk x hx Δ _ (β k) (Bk k x) rfl hFS₂ hΔc hβC hLβ hRβ)
  | _ => intro _ _ _ _ he; cases he

/-- **The selected views of a ready type are graded**, through directly
witnessed certificates: they are realizations. -/
theorem readyViewsGraded {W : World} {R : Reading V} (hRS : ReadySound W R)
    (hPP : ReadyPiParts W) (hRD : RealizesDenote W R) (hFI : FreshInvariant W R)
    (hLS : LeafSatPreserved W R) (hW : WorldComplete W) : ReadyViewsGraded W R :=
  fun Δ θ τ _ _ T hSW hFS hΔc hτc hL hτ hok hd hT =>
    realizesGraded hRS hPP hRD hFI hLS hW Δ θ τ T hSW hFS hΔc hτc hL hτ
      (hT.realizes (fun i l hl => (hFS i l hl).1) hok hd)

/-- **A directly witnessed selected view means its code's denotation**, for a
ready type with satisfied leaves: a λ type denotes its view's meaning, and a
code that is not a λ type denotes, and every realization means its
denotation. -/
theorem ViewDen.denotes {W : World} {R : Reading V} (hRS : ReadySound W R) (hRD : RealizesDenote W R)
    {Δ θ τ κ w T} (hSW : SemWorld history W R) (hFS : FrameSat W R Δ θ) (hL : LeafSat W R Δ θ τ)
    (hτ : ReadyTypeSat W R Δ θ τ) (hok : ViewCert.OK W Δ κ τ w) (hd : κ.Direct τ)
    (h : ViewDen W R Δ κ θ τ T) : ValDenotes W R Δ θ τ T.meaning := by
  have hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0 := fun i l hl => (hFS i l hl).1
  by_cases hτL : τ.IsLamType
  · cases τ with
    | lamType d σ b => exact h.lamType_denotes hfr hok hd
    | _ => exact hτL.elim
  · obtain ⟨u, ι, hr⟩ := hτ
    obtain ⟨⟨y, hy⟩, hrel, -⟩ := hRS Δ θ τ _ hSW hFS hr hL
    rw [hRD Δ θ τ T y hSW hFS hL (hrel y hy).2.1 ⟨u, ι, hr⟩ hτL (h.realizes hfr hok hd) hy]
    exact hy

/-- **A declared type's source denotation and its constant's membership, from
its selected view.** The declaration's type, a closed term read without
locals, checked at a sort under the root environment, evaluates to a code
with a directly witnessed certificate; given the constant's membership in the
selected view's meaning (the installer's soundness obligation), the type's
source reading denotes that meaning and the constant lies in it. -/
theorem ViewDen.declared_member {W : World} {R : Reading V} (hE : EvalSound W R)
    (hRD : RealizesDenote W R) (hWD : ReadyWellDenoted W R) (hW : WorldComplete W)
    {Δ : Ctx} {θ : Valuation V} {ps : List ConLeche.Name} {us : List Lvl} {ty : Std.U32}
    {E : ConLeche.Expr} {S T₀ : CVal} {ι : Inst} {u : Lvl} {κ : ViewCert} {w : Nat}
    {T : TypeShape CVal V} {c : V} (hSW : SemWorld history W R) (hFS : FrameSat W R Δ θ) (hΔc : FrameComplete W Δ)
    (hcl : TermClosed W ty) (hE' : Spec.ExprReads R.t R.env Spec.noLocals ty E)
    (hRT : ReadyTerm W Δ (CEnv.root ps us) ty S ι) (hS : WhnfD W Δ S (.sort u))
    (hι : ∀ e ∈ ι, LeafSat W R Δ θ e.val) (hev : EvalD W Δ (CEnv.root ps us) ty T₀)
    (hok : ViewCert.OK W Δ κ T₀ w) (hd : κ.Direct T₀) (hT : ViewDen W R Δ κ θ T₀ T)
    (hmem : c ∈ˢ T.meaning) :
    ∀ ρ, ∃ X, Denotes R.cval R.image ((CEnv.root ps us).subst θ.φ) ρ E X ∧ c ∈ˢ X := by
  intro ρ
  have hnone : ∀ i a, (CEnv.root ps us).cell i = some a → False := fun i a hc => by
    simp [CEnv.root, CEnv.cell, CEnv.cells] at hc
  have hcap : TypedCaptures W R Δ θ (CEnv.root ps us) ty ρ :=
    ⟨⟨fun i a _ hc => (hnone i a hc).elim, fun i a _ hc => (hnone i a hc).elim,
      fun i a _ hc => (hnone i a hc).elim⟩, fun i a _ hc => (hnone i a hc).elim⟩
  obtain ⟨y, hy⟩ := (hWD Δ θ _ ty S ι ρ hSW hFS hcap hRT).2
  obtain ⟨hv, ⟨_, -, hε, -, hR⟩, hg, hL, -⟩ := hE Δ θ _ ty S ι T₀ ρ y hSW hFS hcap hRT hy hev
  obtain ⟨s, hs⟩ := hev.sized
  have hT₀L := ((hs.complete hW hΔc) (EnvComplete.closed hcl)).2
  have hτ : ReadyTypeSat W R Δ θ T₀ := ReadySat.type ⟨hR .atom 0 (.atom (whnf_sort_not_lamType hS)), fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact hε e he
    · exact hι e he⟩ hS
  have hm := hRD Δ θ T₀ T y hSW hFS hL hg hτ hT₀L (hT.realizes (fun i l hl => (hFS i l hl).1) hok hd) hv
  exact ⟨y, (readingAgrees hE').mp hy, hm ▸ hmem⟩

end Kernel.Proof.Nbe
