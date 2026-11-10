import Proof.Nbe.FragmentTypeCoh

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Interpreting the fragment's links: the β runs

Linked complete codes that are not λ types denote equally (`ProvT.interp`), by
induction on the link, each link's meaning carried with two structural facts:
a rigid source is linked to a rigid target (`RigidTo`), and a closure source is
a closure link whose capture links carry both (`ClosLinked`).
- a reflexive link's code is free of designated variables, so it denotes
  alike at the source and actual valuations (`Binds.denotes_fresh`), and it is
  determinate (`ValComplete.determinate`);
- a tag variant of either endpoint denotes what the endpoint denotes;
- a designated binder denotes at the source valuation the other side's
  binder's denotation (`Binds`);
- two evaluations of one occurrence: a bound variable's are the linked cells;
  a sort's are one sort; a λ's are closures whose captured cells denote
  equally, which denote equally (`Binds.closure_denotes`); an application's
  are its β runs' results. A closure function's β runs unfold through its
  closure link into an argument cell, a linked capture or closures of one
  inner λ over linked cells. A rigid function is linked to a rigid function,
  and the two neutral applications denote the applications of linked
  denotations to linked arguments. A sort is never applied (`AppFunFrag`).
The interpretation calls no other kind: the β runs are compared by their
results' structure, so link interpretation holds at every instance outright
(`ProvInterpT.step`). -/

universe v

variable {V : Type v} [SetTheory V]

section Run

variable {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace} {arg : Nat → CVal → Option CVal} {M : Nat}
  {θs θ : Valuation V}

/-- Linked codes mean alike, when complete and not λ types. -/
def LinkMeans (W : World) (R : Reading V) (Δ : Ctx) (θs θ : Valuation V) (x y : CVal) : Prop :=
  ValComplete W x → ValComplete W y → ∀ X Y, ValDenotes W R Δ θs x X → ValDenotes W R Δ θ y Y → X = Y

/-- A rigid source is linked to a rigid target. -/
def RigidTo (x y : CVal) : Prop := ∀ k A, x = .rigidVar k A → ∃ k' A', y = .rigidVar k' A'

/-- **Two closures of one λ whose captured cells denote equally denote
equally** at valuations binding the designations. -/
theorem Binds.closure_denotes (hR : ReadingMatches W R) (hb : Binds W R Δ arg M θs θ) {d b : Std.U32}
    {σ σ' : CEnv} (hs : σ.subst = σ'.subst) (hsome : ∀ i, ClosureMentions W d b i → (σ.cell i).isSome)
    (hsome' : ∀ i, ClosureMentions W d b i → (σ'.cell i).isSome)
    (hρ : ∀ i c c', ClosureMentions W d b i → σ.cell i = some c → σ'.cell i = some c' →
      ∀ X Y, ValDenotes W R Δ θs c X → ValDenotes W R Δ θ c' Y → X = Y) {X Y : V}
    (hX : ValDenotes W R Δ θs (.lam d σ b) X) (hY : ValDenotes W R Δ θ (.lam d σ' b) Y) : X = Y := by
  obtain ⟨ρ, D, F, hc, hD, hF, rfl⟩ := hX.lam_inv
  obtain ⟨ρ', D', F', hc', hD', hF', rfl⟩ := hY.lam_inv
  have hfree : θ.free Δ = θs.free Δ := funext fun i => by simp [Valuation.free, hb.2.1]
  have hsub : σ'.subst θ.φ = σ.subst θs.φ := by rw [← hs, hb.1]
  rw [hfree, hsub] at hD'
  simp only [hfree, hsub] at hF'
  have hρeq : ∀ i, ClosureMentions W d b i → ρ i = ρ' i := by
    intro i hm
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hsome i hm)
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp (hsome' i hm)
    exact hρ i a a' hm ha ha' _ _ (hc i a hm ha) (hc' i a' hm ha')
  obtain rfl : D = D' := (hD.local hR fun i hm => hρeq i (Or.inl hm)).functional hD'
  exact lamV_congr fun x hx => ((hF x hx).local hR
    (push_agree (P := Mentions W b) fun i hm => hρeq i (Or.inr hm))).functional (hF' x hx)

theorem LinkMeans.variant {x y y' : CVal} (h : LinkMeans W R Δ θs θ x y) (hv : TagVariant W.ClassFits y y') :
    LinkMeans W R Δ θs θ x y' := fun hx hy X Y hX hY =>
  h hx (hy.of_variant hv) X Y hX (hY.tagVariant hy.1 hy.2 (TagRel.symm hv))

theorem LinkMeans.variantL {x x' y : CVal} (h : LinkMeans W R Δ θs θ x y) (hv : TagVariant W.ClassFits x x') :
    LinkMeans W R Δ θs θ x' y := fun hx hy X Y hX hY =>
  h (hx.of_variant hv) hy X Y (hX.tagVariant hx.1 hx.2 (TagRel.symm hv)) hY

theorem RigidTo.variant {x y y' : CVal} (h : RigidTo x y) (hv : TagVariant W.ClassFits y y') : RigidTo x y' :=
  fun k A hx => by
    obtain ⟨k', A', rfl⟩ := h k A hx
    exact ⟨k', A', hv.rigidVar_inv⟩

theorem RigidTo.variantL {x x' y : CVal} (h : RigidTo x y) (hv : TagVariant W.ClassFits x x') : RigidTo x' y :=
  fun k A hx => by
    subst hx
    exact h k A (TagVariant.rigidVar_inv (TagRel.symm hv))

theorem LinkMeans.refl (hR : ReadingMatches W R) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hb : Binds W R Δ arg M θs θ) {c : CVal} (hc : c.Below M) (hf : DesigFresh arg c) :
    LinkMeans W R Δ θs θ c c := fun hx _ _ _ hX hY =>
  ValComplete.determinate hR hx.1 hx.2 _ _ (hb.denotes_fresh hfr hc hf hX) hY


/-- **Linked complete codes that are not λ types denote equally**, each link
with its rigid-target fact and its closure link carrying both for its capture
links. -/
theorem ProvT.interp (hR : ReadingMatches W R) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hb : Binds W R Δ arg M θs θ) :
    ∀ {x y S}, ProvT W tr Δ arg M x y S → (LinkMeans W R Δ θs θ x y ∧ RigidTo x y) ∧
      ClosLinked W tr Δ arg M (fun c c' _ => LinkMeans W R Δ θs θ c c' ∧ RigidTo c c') x y S := by
  intro x y S p
  induction p with
  | refl hc hf hv =>
    exact ⟨⟨LinkMeans.refl hR hfr hb hc hf, fun k A h => ⟨k, A, h⟩⟩,
      ClosLinked.refl (fun _ _ hc' hf' => ⟨LinkMeans.refl hR hfr hb hc' hf', fun k A h => ⟨k, A, h⟩⟩) hv hc hf⟩
  | variant _ hv ih =>
    exact ⟨⟨ih.1.1.variant hv, ih.1.2.variant hv⟩,
      ih.2.variant (fun _ _ _ _ _ hP hv' => ⟨hP.1.variant hv', hP.2.variant hv'⟩) hv⟩
  | variantL _ hv ih =>
    exact ⟨⟨ih.1.1.variantL hv, ih.1.2.variantL hv⟩,
      ih.2.variantL (fun _ _ _ _ _ hP hv' => ⟨hP.1.variantL hv', hP.2.variantL hv'⟩) hv⟩
  | binder ha _ _ =>
    refine ⟨⟨fun _ hy X Y hX hY => ?_, fun _ _ _ => ⟨_, _, rfl⟩⟩, .other (by simp [IsLam, CVal.rigidVar])⟩
    obtain ⟨k', ty', he, rfl⟩ | ⟨_, _, _, _, he, -⟩ | ⟨_, _, _, he, -⟩ := ValDenotes.head_inv hX
    · cases he
      exact ValComplete.determinate hR hy.1 hy.2 _ _ (hb.2.2.2 _ _ _ ha) hY
    · cases he
    · cases he
  | @sameOcc σ σ' e c c' ps sc ps' sc' n n' S Sf hfo hfun hs hcells hlinks hSf he he' ih =>
    refine ⟨?_, ClosLinked.sameOcc hfo hs hcells
      (fun i c₀ c₀' hm h h' => ⟨hlinks i c₀ c₀' hm h h', (ih i c₀ c₀' hm h h').1⟩)
      (fun i c₀ c₀' hm h h' => (ih i c₀ c₀' hm h h').2) hSf he he'⟩
    have bound_case : ∀ i, W.node e = some (.Bound i) → LinkMeans W R Δ θs θ c c' ∧ RigidTo c c' :=
      fun i hn => (ih _ _ _ (Mentions.bound hn) (he.evalBound_inv hn) (he'.evalBound_inv hn)).1
    rcases hfo with hft | hfd
    · cases hft with
      | under hu =>
        cases hu with
        | bound hn => exact bound_case _ hn
        | @lam _ d b hn hd hbody =>
          obtain ⟨σ₀, hag, rfl⟩ := he.evalLam_inv hn
          obtain ⟨σ₀', hag', rfl⟩ := he'.evalLam_inv hn
          have hm : ∀ i, ClosureMentions W d b i → Mentions W e i :=
            fun i hi => hi.elim (Mentions.lamD hn) (Mentions.lamB hn)
          refine ⟨fun hx hy X Y hX hY => ?_, fun k A h => by simp [CVal.rigidVar] at h⟩
          obtain ⟨hsx, hcx⟩ := hx.1.lam_cells
          obtain ⟨hsy, hcy⟩ := hy.1.lam_cells
          refine hb.closure_denotes hR (hag.1.symm.trans (hs.trans hag'.1)) hsx hsy
            (fun i c₀ c₀' hi h h' => ?_) hX hY
          have h₁ := h
          have h₂ := h'
          rw [← hag.2 i (hm i hi)] at h₁
          rw [← hag'.2 i (hm i hi)] at h₂
          exact (ih i c₀ c₀' (hm i hi) h₁ h₂).1.1 (hcx i c₀ hi h) (hcy i c₀' hi h')
      | @app f a i j hn hf ha =>
        obtain ⟨G, A, rf, rx, ra, -, -, -, hG, hA, hap⟩ := he.app_inv hn
        obtain ⟨G', A', rf', rx', ra', -, -, -, hG', hA', hap'⟩ := he'.app_inv hn
        have hmf : Mentions W e i.val := Mentions.appF hn (Mentions.bound hf)
        have hma : Mentions W e j.val := Mentions.appA hn (Mentions.bound ha)
        have hGc := hG.evalBound_inv hf
        have hG'c := hG'.evalBound_inv hf
        have hAc := hA.evalBound_inv ha
        have hA'c := hA'.evalBound_inv ha
        have hargs := (ih _ _ _ hma hAc hA'c).1
        cases hfun f a i G hn hf hGc with
        | sort => cases hap
        | @rigid k A₀ hA₀ =>
          obtain rfl := hap.apply_rigid_inv
          obtain ⟨k', A₀', rfl⟩ := (ih _ _ _ hmf hGc hG'c).1.2 k A₀ rfl
          obtain rfl := hap'.apply_rigid_inv
          refine ⟨fun hx hy X Y hX hY => ?_, fun k A h => by simp [CVal.rigidVar] at h⟩
          have hX' : ValDenotes W R Δ θs (.neutral (.rigid k A₀) ([] ++ [.app A])) X := hX
          have hY' : ValDenotes W R Δ θ (.neutral (.rigid k' A₀') ([] ++ [.app A'])) Y := hY
          cases hx.1 with
          | rigid htx hltx hcax hnlx =>
            cases hy.1 with
            | rigid hty hlty hcay hnly =>
              rcases hX'.snoc_inv with ⟨a₁, F₁, A₁, he₁, hF₁, hA₁, rfl⟩ | ⟨_, _, _, he₁, -⟩
              · rcases hY'.snoc_inv with ⟨a₂, F₂, A₂, he₂, hF₂, hA₂, rfl⟩ | ⟨_, _, _, he₂, -⟩
                · cases he₁
                  cases he₂
                  have hGx : ValComplete W (.rigidVar k A₀) :=
                    ⟨.rigid htx hltx (by simp) (by simp), by simp [CVal.rigidVar, CVal.IsLamType]⟩
                  have hGy : ValComplete W (.rigidVar k' A₀') :=
                    ⟨.rigid hty hlty (by simp) (by simp), by simp [CVal.rigidVar, CVal.IsLamType]⟩
                  rw [(ih _ _ _ hmf hGc hG'c).1.1 hGx hGy _ _ hF₁ hF₂,
                    hargs.1 ⟨hcax _ (by simp), hnlx _ (by simp)⟩ ⟨hcay _ (by simp), hnly _ (by simp)⟩ _ _ hA₁ hA₂]
                · cases he₂
              · cases he₁
        | @lam d₀ σG b₀ _ hb₀ _ =>
          cases (ih _ _ _ hmf hGc hG'c).2 with
          | other hx₀ => exact absurd trivial hx₀
          | @lam _ _ _ σG' _ SG _ _ hsG hcG hSG hlG _ =>
            obtain ⟨rb, -, hbody⟩ := hap.apply_lam_inv
            obtain ⟨rb', -, hbody'⟩ := hap'.apply_lam_inv
            cases hb₀ with
            | @bound _ k hk =>
              have hc := hbody.evalBound_inv hk
              have hc' := hbody'.evalBound_inv hk
              have hmk : Mentions W b₀ k.val := Mentions.bound hk
              cases hkv : k.val with
              | zero =>
                rw [hkv, CEnv.cell_push_zero] at hc hc'
                cases hc; cases hc'
                exact hargs
              | succ m =>
                rw [hkv, CEnv.cell_push_succ] at hc hc'
                exact (hlG m _ _ (Or.inr (hkv ▸ hmk)) hc hc').2
            | @lam _ d₁ b₁ hn₁ hd₁ hb₁ =>
              obtain ⟨σ₁, hag, rfl⟩ := hbody.evalLam_inv hn₁
              obtain ⟨σ₁', hag', rfl⟩ := hbody'.evalLam_inv hn₁
              have hm₀ : ∀ l, ClosureMentions W d₁ b₁ l → Mentions W b₀ l :=
                fun l hl => hl.elim (Mentions.lamD hn₁) (Mentions.lamB hn₁)
              refine ⟨fun hx hy X Y hX hY => ?_, fun k A h => by simp [CVal.rigidVar] at h⟩
              obtain ⟨hsx, hcx⟩ := hx.1.lam_cells
              obtain ⟨hsy, hcy⟩ := hy.1.lam_cells
              have hsub : σ₁.subst = σ₁'.subst := by
                have h₁ := hag.1
                have h₂ := hag'.1
                simp only [CEnv.subst_push] at h₁ h₂
                rw [← h₁, ← h₂]; exact hsG
              refine hb.closure_denotes hR hsub hsx hsy (fun l c₀ c₀' hl h h' => ?_) hX hY
              have h₁ := h
              have h₂ := h'
              rw [← hag.2 l (hm₀ l hl)] at h₁
              rw [← hag'.2 l (hm₀ l hl)] at h₂
              cases l with
              | zero =>
                simp only [CEnv.cell_push_zero, Option.some.injEq] at h₁ h₂
                subst h₁ h₂
                exact hargs.1 (hcx 0 _ hl h) (hcy 0 _ hl h')
              | succ m =>
                simp only [CEnv.cell_push_succ] at h₁ h₂
                exact (hlG m c₀ c₀' (Or.inr (hm₀ _ hl)) h₁ h₂).2.1 (hcx _ _ hl h) (hcy _ _ hl h')
    · cases hfd with
      | bound hn => exact bound_case _ hn
      | sort hn =>
        obtain ⟨u, hu, rfl⟩ := he.evalSort_inv hn
        obtain ⟨u', hu', rfl⟩ := he'.evalSort_inv hn
        rw [hu] at hu'
        cases hu'
        have hsub : u.under σ' = u.under σ := by unfold Lvl.under; rw [hs]
        rw [hsub]
        exact ⟨LinkMeans.refl hR hfr hb (c := .sort _) trivial (fun _ _ _ _ => trivial),
          fun k A h => by simp [CVal.rigidVar] at h⟩

/-- **Link interpretation at every instance**: it calls no other kind. -/
theorem ProvInterpT.step (hR : ReadingMatches W R) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    {o : SupInst} : ProvInterpT W R Δ tr arg M θs θ o :=
  fun hb _ _ _ X Y hx hy p _ hX hY => (p.interp hR hfr hb).1.1 hx hy X Y hX hY

end Run

end Kernel.Proof.Nbe
