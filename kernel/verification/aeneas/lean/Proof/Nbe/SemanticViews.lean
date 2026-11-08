import Proof.Nbe.SemanticLemmas

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # The views of a ready type are graded

By induction on the realization. A neutral type denotes a member of the
universe its readiness places it in. A Π view's domain is a ready type by
`ReadyPiParts`; its fibres are realized at every fresh level, so the fibre is
taken at a level fresh for the domain, the captured environment and the
instantiating values, where binding the variable keeps the instantiation and
the environment satisfied, and every view of the domain means the domain's
denotation, which contains the variable's value. -/

universe v

variable {V : Type v} [SetTheory V]

/-- **The views of a ready type are graded**, from the typed fundamental lemma,
the readiness of Π types' parts, realization meeting denotation, fresh-variable
invariance and leaf preservation. -/
theorem readyViewsGraded {W : World} {R : Reading V} (hRS : ReadySound W R)
    (hPP : ReadyPiParts W) (hRD : RealizesDenote W R) (hFI : FreshInvariant W R)
    (hLS : LeafSatPreserved W R) : ReadyViewsGraded W R := by
  intro Δ θ τ T hSW hFS hL hτ hT
  suffices h : ∀ f, Sem W R f → ∀ Δ θ τ T, f = .realizes Δ θ τ T → FrameSat W R Δ θ →
      LeafSat W R Δ θ τ → ReadyTypeSat W R Δ θ τ → T.Graded from
    h _ hT Δ θ τ T rfl hFS hL hτ
  intro f hf
  induction hf with
  | rSort =>
    intro _ _ _ _ he _ _ _
    cases he
    exact IsTy_univ _
  | rNeutral hX _ =>
    intro _ _ _ _ he hFS hL hτ
    cases he
    obtain ⟨u, ι, hr, hent⟩ := hτ
    obtain ⟨θ₁, hθ₁⟩ := InstVal.exists hRS hSW hFS hr.readyInst hent
    have hrel := (hRS _ _ _ _ hSW hFS ⟨hr, hent⟩ hL).2.1 _ hX
    exact IsTy_of_mem_univ (hrel.2.2.2 θ₁ hθ₁ _ (Interp.atom_iff.mpr .sort))
  | @rPi Δ θ d σ b dc D β Bk B hd hD hβ hB he ihD ihB =>
    intro _ _ _ _ heq hFS hL hτ
    cases heq
    have hrf : ∀ i l, Δ.locals i = some l → l.ty.Below 0 := fun i l hl => (hFS i l hl).1
    obtain ⟨u, ι, hr, hent⟩ := hτ
    obtain ⟨⟨u', hdc⟩, hbody⟩ := hPP.1 Δ d σ b u ι hr dc hd
    have hcells : ∀ i c, ClosureMentions W d b i → σ.cell i = some c → LeafSat W R Δ θ c :=
      fun _ _ hi hc => hL.pi_cell hi hc
    have hLdc := (hLS Δ θ σ d hFS fun i c hi hc => hcells i c (Or.inl hi) hc).1 dc hd
    have hRdc : ReadyTypeSat W R Δ θ dc := ⟨u', ι, hdc, hent⟩
    have hDg := ihD Δ θ dc D rfl hFS hLdc hRdc
    obtain ⟨⟨ydc, hydc⟩, hreldc⟩ := hRS Δ θ dc _ hSW hFS ⟨hdc, hent⟩ hLdc
    have hgdc := (hreldc.1 ydc hydc).2.1
    have hDm : D.meaning = ydc := hRD Δ θ dc D ydc hSW hFS hLdc hgdc hRdc hD hydc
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
      rw [hRD Δ θ dc T' ydc hSW hFS hLdc hgdc hRdc hT'θ hydc, ← hDm]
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
    have hLβ := (hLS Δ _ _ b hFS₂ hcells₂).1 (β k) hβk
    obtain ⟨u'', ι', hβr, hsub⟩ := hbody k (β k) hσk hdck hβk
    have hRβ : ReadyTypeSat W R Δ (θ.bind k dc x) (β k) := ⟨u'', ι', hβr, fun e he => by
      rcases hsub e he with he' | he'
      · exact ((hFI Δ θ k dc x e.val hrf (hιk e he')).2.2.2).mp (hent e he')
      · rw [he']; exact hLv₂⟩
    exact (he k hσk hdck x hx).graded
      (ihB k hσk hdck x hx Δ _ (β k) (Bk k x) rfl hFS₂ hLβ hRβ)
  | @rLamType Δ θ d σ b D β Bk B hD hβ hB he ihD ihB =>
    intro _ _ _ _ heq hFS hL hτ
    cases heq
    have hrf : ∀ i l, Δ.locals i = some l → l.ty.Below 0 := fun i l hl => (hFS i l hl).1
    obtain ⟨u, ι, hr, hent⟩ := hτ
    obtain ⟨⟨u', hdr⟩, hbody⟩ := hPP.2 Δ d σ b u ι hr
    have hcells : ∀ i c, Mentions W b (i + 1) → σ.cell i = some c → LeafSat W R Δ θ c :=
      fun _ _ hi hc => hL.lamType_cell hi hc
    have hLd := hL.lamType_dom
    have hRd : ReadyTypeSat W R Δ θ d := ⟨u', ι, hdr, hent⟩
    have hDg := ihD Δ θ d D rfl hFS hLd hRd
    obtain ⟨⟨yd, hyd⟩, hreld⟩ := hRS Δ θ d _ hSW hFS ⟨hdr, hent⟩ hLd
    have hgd := (hreld.1 yd hyd).2.1
    have hDm : D.meaning = yd := hRD Δ θ d D yd hSW hFS hLd hgd hRd hD hyd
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
      rw [hRD Δ θ d T' yd hSW hFS hLd hgd hRd hT'θ hyd, ← hDm]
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
    have hLβ := (hLS Δ _ _ b hFS₂ hcells₂).2 (β k) hβk
    obtain ⟨u'', ι', hβr, hsub⟩ := hbody k (β k) hσk hdk hβk
    have hRβ : ReadyTypeSat W R Δ (θ.bind k d x) (β k) := ⟨u'', ι', hβr, fun e he => by
      rcases hsub e he with he' | he'
      · exact ((hFI Δ θ k d x e.val hrf (hιk e he')).2.2.2).mp (hent e he')
      · rw [he']; exact hLv₂⟩
    exact (he k hdk hσk x hx).graded
      (ihB k hdk hσk x hx Δ _ (β k) (Bk k x) rfl hFS₂ hLβ hRβ)
  | _ => intro _ _ _ _ he; cases he

end Kernel.Proof.Nbe
