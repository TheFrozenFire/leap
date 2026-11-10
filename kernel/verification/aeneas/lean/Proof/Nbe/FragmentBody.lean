import Proof.Nbe.FragmentTypeCoh

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Body coherence, case by case

Each case derives `BodyCoherenceT` at an instance from the fragment's claims
strictly below it:
- **a bound variable** (`BodyCoherenceT.var_case`): the generic inference
  types the generic cell, the actual evaluation returns the actual cell, and
  the cells are linked, so the two types are a type coherence across that
  link. The call records the cell's typing (a dependency of the generic
  inference), the observation, the link's roots and the certificates, and
  drops the generic inference node, which none of them reaches. -/

universe v

variable {V : Type v} [SetTheory V]

/-- **The body coherence of a bound variable**, from type coherence strictly
below. -/
theorem BodyCoherenceT.var_case {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {M K : Nat} {cert : CVal → Prop} {θs θ : Valuation V} {o : SupInst}
    (IH : ∀ o', (supportOrder tr).rel o' o → ∀ arg M K θs θ, FragAll W R Δ tr arg M K cert θs θ o')
    (hb : Binds W R Δ arg M θs θ) (hbt : BinderTypes W R Δ arg θs θ) (hK : ArgBelow arg K) (hMK : M ≤ K) {σg σa : CEnv} {b i bt r τ S ng ne nv κbt κτ Sbt Sτ X Y}
    (hn : W.node b = some (.Bound i)) (_hfrag : FragTerm W b)
    (_hsg : ∀ j, Mentions W b j → (σg.cell j).isSome)
    (hcg : ∀ j c, Mentions W b j → σg.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θs c X)
    (_hgv : ∀ j c, Mentions W b j → σg.cell j = some c → FragVal W c)
    (hca : ∀ j c, Mentions W b j → σa.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θ c X)
    (hl : CellsLinkedT W tr Δ arg M (Mentions W b) σg σa S)
    {g : Grade} {ps sc} (hg : DerivesT W tr (Δ.rescope ps sc) (.infer g σg b bt) ng) (he : DerivesT W tr Δ (.eval σa b r) ne)
    (hv : DerivesT W tr Δ (.vtype .io r τ) nv) (hκbt : ViewCertT.OK W tr Δ κbt bt Sbt)
    (hκτ : ViewCertT.OK W tr Δ κτ τ Sτ) (hn₁ : κbt.NoInst) (hn₂ : κτ.NoInst)
    (hc₁ : κbt.BindersComplete W) (hc₂ : κτ.BindersComplete W) (hw₁ : CertWellLeveled W κbt bt)
    (hw₂ : CertWellLeveled W κτ τ)
    (hdg : Disjoint (tr.supp {ng}) (tr.supp (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))))
    (hdv : Disjoint (tr.supp {nv}) (tr.supp (S ∪ Sbt ∪ Sτ)))
    (hdc : Disjoint (tr.supp Sbt) (tr.supp (S ∪ Sτ))) (hdc' : Disjoint (tr.supp Sτ) (tr.supp S))
    (ho : o = ⟨rankBody, insert ng (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))⟩)
    (hX : Interp W R Δ κbt θs bt X) (hY : Interp W R Δ κτ θ τ Y) : X = Y := by
  obtain ⟨cg, g', ps, sc, m, hcgi, hmlt, hmr, hvg⟩ := hg.inferBound_any_inv hn
  have hr := he.evalBound_inv hn
  obtain ⟨S₀, hS₀, hp⟩ := hl.2.2 _ _ _ (Mentions.bound hn) hcgi hr
  have hrest : tr.supp (S₀ ∪ Sbt ∪ Sτ) ⊆ tr.supp (insert ne (insert nv (S ∪ Sbt ∪ Sτ))) :=
    Trace.supp_mono fun j hj => ⟨j, by
      simp only [Finset.mem_union] at hj
      rcases hj with (hj | hj) | hj
      · simp [hS₀ hj]
      · simp [hj]
      · simp [hj], .refl⟩
  have hm_ng : tr.supp {m} ⊆ tr.supp {ng} :=
    Trace.supp_of_reach hmr
  have hng : ng ∈ tr.supp {ng} := Trace.mem_supp.mpr ⟨ng, Finset.mem_singleton_self _, .refl⟩
  have hlt : (supportOrder tr).rel ⟨rankTypeCoh, insert m (insert nv (S₀ ∪ Sbt ∪ Sτ))⟩ o := by
    subst ho
    refine Prod.Lex.left _ _ (Trace.supp_lt (r := ng) (fun j hj => ?_) ?_ ?_)
    · simp only [Finset.mem_insert, Finset.mem_union] at hj
      rcases hj with rfl | rfl | (hj | hj) | hj
      · exact ⟨ng, by simp, hmr⟩
      · exact ⟨j, by simp, .refl⟩
      · exact ⟨j, by simp [hS₀ hj], .refl⟩
      · exact ⟨j, by simp [hj], .refl⟩
      · exact ⟨j, by simp [hj], .refl⟩
    · exact Trace.mem_supp.mpr ⟨ng, by simp, .refl⟩
    · intro h
      obtain ⟨j, hj, hjr⟩ := Trace.mem_supp.mp h
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have := hjr.le; omega
      · refine Finset.disjoint_left.mp hdg hng ?_
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Trace.mem_supp.mpr ⟨j, by simp, hjr⟩
        · exact hrest (Trace.mem_supp.mpr ⟨j, hj, hjr⟩)
  exact (IH _ hlt arg M K θs θ).typeCoh hb hbt hK hMK cg cg r r S₀ g' .io bt τ ps sc Δ.params
    Δ.scope m nv κbt κτ Sbt Sτ X Y (hcg _ _ (Mentions.bound hn) hcgi).1
    (hca _ _ (Mentions.bound hn) hr).1 hp (Or.inl rfl) hvg (Or.inl rfl) hv hκbt hκτ hn₁ hn₂ hc₁ hc₂ hw₁ hw₂ (hdg.mono hm_ng hrest)
    (hdv.mono_right (Trace.supp_mono fun j hj => ⟨j, by
      simp only [Finset.mem_union] at hj
      rcases hj with (hj | hj) | hj
      · simp [hS₀ hj]
      · simp [hj]
      · simp [hj], .refl⟩))
    (hdc.mono_right (Trace.supp_mono fun j hj => ⟨j, by
      rcases Finset.mem_union.mp hj with hj | hj
      · simp [hS₀ hj]
      · simp [hj], .refl⟩))
    (hdc'.mono_right (Trace.supp_mono fun j hj => ⟨j, hS₀ hj, .refl⟩)) rfl hX hY

/-- **The body coherence of a λ**, from the fragment's claims strictly below:
the generic type and the observed type are two λ types of the inner body,
with domains evaluated from one occurrence under linked captures and linked
captures (`lamType_coherent`). Every call records the domains' evaluations,
the links and the certificates, and drops the generic inference node. -/
theorem BodyCoherenceT.lam_case {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {M K : Nat} {cert : CVal → Prop}
    {θs θ : Valuation V} {o : SupInst}
    (IH : ∀ o', (supportOrder tr).rel o' o → ∀ arg M K θs θ, FragAll W R Δ tr arg M K cert θs θ o')
    (hR : ReadingMatches W R) (hcert : ∀ c, ValComplete W c → cert c)
    (hW : WorldComplete W) (hΔc : FrameComplete W Δ) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hb : Binds W R Δ arg M θs θ) (hbt : BinderTypes W R Δ arg θs θ) (hK : ArgBelow arg K) (hMK : M ≤ K)
    {σg σa : CEnv} {b d₂ b₂ : Std.U32} {bt r τ : CVal} {S : Finset Nat} {ng ne nv : Nat}
    {κbt κτ : ViewCert} {Sbt Sτ : Finset Nat} {X Y : V}
    (hn : W.node b = some (.Lam d₂ b₂)) (hfrag : FragTerm W b)
    (hsg : ∀ j, Mentions W b j → (σg.cell j).isSome)
    (hcg : ∀ j c, Mentions W b j → σg.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θs c X)
    (_hgv : ∀ j c, Mentions W b j → σg.cell j = some c → FragVal W c)
    (hca : ∀ j c, Mentions W b j → σa.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θ c X)
    (hl : CellsLinkedT W tr Δ arg M (Mentions W b) σg σa S)
    {g : Grade} {ps sc} (hg : DerivesT W tr (Δ.rescope ps sc) (.infer g σg b bt) ng) (he : DerivesT W tr Δ (.eval σa b r) ne)
    (hv : DerivesT W tr Δ (.vtype .io r τ) nv) (hκbt : ViewCertT.OK W tr Δ κbt bt Sbt)
    (hκτ : ViewCertT.OK W tr Δ κτ τ Sτ) (hn₁ : κbt.NoInst) (hn₂ : κτ.NoInst)
    (hc₁ : κbt.BindersComplete W) (hc₂ : κτ.BindersComplete W) (hw₁ : CertWellLeveled W κbt bt)
    (hw₂ : CertWellLeveled W κτ τ)
    (hdg : Disjoint (tr.supp {ng}) (tr.supp (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))))
    (hdv : Disjoint (tr.supp {nv}) (tr.supp (S ∪ Sbt ∪ Sτ)))
    (hdc : Disjoint (tr.supp Sbt) (tr.supp (S ∪ Sτ))) (hdc' : Disjoint (tr.supp Sτ) (tr.supp S))
    (ho : o = ⟨rankBody, insert ng (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))⟩)
    (hX : Interp W R Δ κbt θs bt X) (hY : Interp W R Δ κτ θ τ Y) : X = Y := by
  obtain ⟨σg', Dg, psg, scg, m₃, hm₃lt, hm₃r, hDg, hagg, rfl⟩ := hg.inferLam_any_inv hn
  obtain ⟨σa', haga, rfl⟩ := he.evalLam_inv hn
  obtain ⟨σv, Da, ma, hvar, hDa, hreach, rfl⟩ := hv.vtype_lam_io_inv
  -- The actual captures, through the closure's environment and its variant.
  have hla : CellsLinkedT W tr Δ arg M (Mentions W b) σg σa' S :=
    hl.agree ⟨rfl, fun _ _ => rfl⟩ ⟨haga.1, fun i hi => haga.2 i hi⟩
  have hlv : CellsLinkedT W tr Δ arg M (Mentions W b) σg σv S := by
    rcases hvar with rfl | hvar
    · exact hla
    · exact hla.variantR hvar
  have hcv : ∀ j c, Mentions W b j → σv.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θ c X := by
    intro j c hj hc
    have hc' : ∃ c₀, σa'.cell j = some c₀ ∧ (c₀ = c ∨ TagVariant W.ClassFits c₀ c) := by
      rcases hvar with rfl | hvar
      · exact ⟨c, hc, Or.inl rfl⟩
      · obtain ⟨c₀, h₀, hv₀⟩ := CEnv.TagVariant.cell_rev hvar hc
        exact ⟨c₀, h₀, Or.inr hv₀⟩
    obtain ⟨c₀, h₀, hv₀⟩ := hc'
    rw [← haga.2 j hj] at h₀
    obtain ⟨hcc, X, hX⟩ := hca j c₀ hj h₀
    rcases hv₀ with rfl | hv₀
    · exact ⟨hcc, X, hX⟩
    · exact ⟨⟨hcc.1.tagVariant hv₀, (TagVariant.isLamType_iff hv₀).not.mp hcc.2⟩, X,
        hX.tagVariant hcc.1 hcc.2 hv₀⟩
  have hsv : ∀ j, Mentions W b j → (σv.cell j).isSome := by
    intro j hj
    have hsa : (σa'.cell j).isSome := by
      rw [← haga.2 j hj]; exact (hl.2.1 j hj).mp (hsg j hj)
    rcases hvar with rfl | hvar
    · exact hsa
    · exact CEnv.TagVariant.cell_isSome hvar hsa
  -- The domains: evaluations of one occurrence under linked captures.
  have hDgS := hDg.derives.sized
  have hDaS := hDa.derives.sized
  have hDgC : ValComplete W Dg := hDgS.choose_spec.complete hW hΔc
    ⟨fun i hi => hsg i (Mentions.lamD hn hi), fun i a hi ha => (hcg i a (Mentions.lamD hn hi) ha).1⟩
  have hDaC : ValComplete W Da := hDaS.choose_spec.complete hW hΔc
    ⟨fun i hi => hsv i (Mentions.lamD hn hi), fun i a hi ha => (hcv i a (Mentions.lamD hn hi) ha).1⟩
  have hD : ProvT W tr Δ arg M Dg Da (insert m₃ (insert ma S)) :=
    ProvT.sameOcc_of_links (ps' := Δ.params) (sc' := Δ.scope)
      (Or.inr (hfrag.lam_dom hn)) (hlv.restrict fun i hi => Mentions.lamD hn hi) hDg
      (by simpa [Ctx.rescope] using hDa)
  -- The inner body's captures.
  have hσ : CellsLinkedT W tr Δ arg M (fun i => Mentions W b₂ (i + 1)) σg' σv S :=
    ((hlv.agree ⟨hagg.1, fun i hi => hagg.2 i hi⟩ ⟨rfl, fun _ _ => rfl⟩).restrict
      fun i hi => Mentions.lamB hn hi)
  -- Supports.
  have hm₃s : tr.supp {m₃} ⊆ tr.supp {ng} := Trace.supp_of_reach hm₃r
  have hmas : tr.supp {ma} ⊆ tr.supp {nv} :=
    Trace.supp_mono fun i hi => ⟨nv, Finset.mem_singleton_self _, by rw [Finset.mem_singleton.mp hi]; exact hreach⟩
  simp only [Trace.supp_insert', Trace.supp_union', Finset.disjoint_union_right] at hdg hdv hdc
  obtain ⟨hgne, hgnv, ⟨hgS, hgbt⟩, hgτ⟩ := hdg
  obtain ⟨⟨hvS, hvbt⟩, hvτ⟩ := hdv
  obtain ⟨hbtS, hbtτ⟩ := hdc
  have hng : ng ∈ tr.supp {ng} := Trace.mem_supp.mpr ⟨ng, Finset.mem_singleton_self _, .refl⟩
  refine lamType_coherent IH hR hcert hfr hb hbt hK hMK hD hDgC hDaC hσ
    (fun i hi => by rw [← hagg.2 i (Mentions.lamB hn hi)]; exact hsg i (Mentions.lamB hn hi))
    (fun i c hi hc => (hcg i c (Mentions.lamB hn hi) (by rw [hagg.2 i (Mentions.lamB hn hi)]; exact hc)).1)
    (fun i c hi hc => (hcv i c (Mentions.lamB hn hi) hc).1)
    (hfrag.lam_body hn) hκbt hκτ hn₁ hn₂ hc₁ hc₂ hw₁ hw₂ ?_ ?_ ?_ hX hY
  · simp only [Trace.supp_insert', Trace.supp_union', Finset.disjoint_union_right]
    exact ⟨⟨⟨(hgbt.symm.mono_right hm₃s), (hvbt.symm.mono_right hmas), hbtS⟩, hbtS⟩, hbtτ⟩
  · simp only [Trace.supp_insert', Trace.supp_union', Finset.disjoint_union_right]
    exact ⟨⟨(hgτ.symm.mono_right hm₃s), (hvτ.symm.mono_right hmas), hdc'⟩, hdc'⟩
  · intro rk C hC
    subst ho
    refine Prod.Lex.left _ _ (Trace.supp_lt (r := ng) (fun i hi => ?_) ?_ ?_)
    · obtain ⟨j, hj, hji⟩ := hC i hi
      simp only [Finset.mem_union, Finset.mem_insert] at hj
      rcases hj with (((rfl | rfl | hj) | hj) | hj) | hj
      · exact ⟨ng, by simp, hm₃r.trans hji⟩
      · exact ⟨nv, by simp, hreach.trans hji⟩
      · exact ⟨j, by simp [hj], hji⟩
      · exact ⟨j, by simp [hj], hji⟩
      · exact ⟨j, by simp [hj], hji⟩
      · exact ⟨j, by simp [hj], hji⟩
    · exact Trace.mem_supp.mpr ⟨ng, by simp, .refl⟩
    · intro h
      obtain ⟨i, hi, hir⟩ := Trace.mem_supp.mp h
      obtain ⟨j, hj, hji⟩ := hC i hi
      have hjng : ng ∈ tr.supp {j} := Trace.mem_supp.mpr ⟨j, Finset.mem_singleton_self _, hji.trans hir⟩
      simp only [Finset.mem_union, Finset.mem_insert] at hj
      rcases hj with (((rfl | rfl | hj) | hj) | hj) | hj
      · have := (hji.trans hir).le; omega
      · exact Finset.disjoint_left.mp hgnv hng (hmas hjng)
      · exact Finset.disjoint_left.mp hgS hng (Trace.supp_subset_of_mem hj hjng)
      · exact Finset.disjoint_left.mp hgS hng (Trace.supp_subset_of_mem hj hjng)
      · exact Finset.disjoint_left.mp hgbt hng (Trace.supp_subset_of_mem hj hjng)
      · exact Finset.disjoint_left.mp hgτ hng (Trace.supp_subset_of_mem hj hjng)


/-! ## The application body -/

section AppBody

variable {W : World} {tr : Trace}

/-- An application's full inference infers the function, reduces its type to
a Π-like code and instantiates it at the argument's evaluation, or at no
argument when the body avoids its variable, at a node below. -/
theorem DerivesT.inferApp_full_inv {Δ σ e f a τ n} (hn : W.node e = some (.App f a))
    (h : DerivesT W tr Δ (.infer .full σ e τ) n) :
    ∃ T P A mT mI, DerivesT W tr Δ (.infer .full σ f T) mT ∧ Derives W Δ (.whnf T P) ∧ IsPi P ∧
      DerivesT W tr Δ (.inst P A τ) mI ∧ mI ∈ tr.deps n ∧
      ((PiAvoids W P ∧ A = .unused) ∨ ∃ mA, DerivesT W tr Δ (.eval σ a A) mA) := by
  cases h with
  | @appFullUses _ _ _ _ _ _ _ _ _ _ _ _ nd₁ nd₂ nd₃ nd₄ nd₅ nd₆ nd₇ nd₈ _ hn' hf hw hpi _ _ _ _ _ ha hi hd =>
    rw [hn] at hn'; cases hn'
    exact ⟨_, _, _, _, _, hf, hw.derives, hpi, hi, by simp [hd], Or.inr ⟨_, ha⟩⟩
  | @appFullAvoids _ _ _ _ _ _ _ _ _ _ _ nd₁ nd₂ nd₃ nd₄ nd₅ nd₆ nd₇ _ hn' hf hw hpi _ _ _ _ hav hi hd =>
    rw [hn] at hn'; cases hn'
    exact ⟨_, _, _, _, _, hf, hw.derives, hpi, hi, by simp [hd], Or.inl ⟨hav, rfl⟩⟩
  | _ => simp_all

/-- An application's inference of either grade, possibly a full inference of
another checking scope. -/
theorem DerivesT.inferApp_any_inv {Δ g σ e f a τ n} (hn : W.node e = some (.App f a))
    (h : DerivesT W tr Δ (.infer g σ e τ) n) :
    ∃ ps sc g' T P A mT mI, DerivesT W tr (Δ.rescope ps sc) (.infer g' σ f T) mT ∧
      Derives W (Δ.rescope ps sc) (.whnf T P) ∧ IsPi P ∧ DerivesT W tr (Δ.rescope ps sc) (.inst P A τ) mI ∧
      mI < n ∧ tr.Reach n mI ∧
      ((PiAvoids W P ∧ A = .unused) ∨ ∃ mA, DerivesT W tr (Δ.rescope ps sc) (.eval σ a A) mA) := by
  cases g with
  | full =>
    obtain ⟨T, P, A, mT, mI, hf, hw, hpi, hi, hmI, hA⟩ := h.inferApp_full_inv hn
    exact ⟨Δ.params, Δ.scope, _, T, P, A, mT, mI, hf, hw, hpi, hi, tr.deps_lt _ _ hmI, .dep hmI .refl, hA⟩
  | io =>
    cases h with
    | @appIOUses _ _ _ _ _ _ _ _ _ nd₁ nd₂ nd₃ nd₄ _ hn' hf hw hpi _ ha hi hd =>
      rw [hn] at hn'; cases hn'
      have hm : nd₄ ∈ tr.deps n := by simp [hd]
      exact ⟨Δ.params, Δ.scope, _, _, _, _, _, _, hf, hw.derives, hpi, hi, tr.deps_lt _ _ hm, .dep hm .refl,
        Or.inr ⟨_, ha⟩⟩
    | @appIOAvoids _ _ _ _ _ _ _ _ nd₁ nd₂ nd₃ _ hn' hf hw hpi hav hi hd =>
      rw [hn] at hn'; cases hn'
      have hm : nd₃ ∈ tr.deps n := by simp [hd]
      exact ⟨Δ.params, Δ.scope, _, _, _, _, _, _, hf, hw.derives, hpi, hi, tr.deps_lt _ _ hm, .dep hm .refl,
        Or.inl ⟨hav, rfl⟩⟩
    | @ioOfFull _ _ _ _ ps sc nd₁ _ h' hd =>
      have hm : nd₁ ∈ tr.deps n := by simp [hd]
      obtain ⟨T, P, A, mT, mI, hf, hw, hpi, hi, hmI, hA⟩ := h'.inferApp_full_inv hn
      exact ⟨ps, sc, _, T, P, A, mT, mI, hf, hw, hpi, hi, Trace.Reach.lt_of_dep hm (.dep hmI .refl),
        .dep hm (.dep hmI .refl), hA⟩
    | _ => simp_all

/-- A fragment value is in weak-head normal form. -/
theorem Derives.whnf_fragVal {Δ v P} (hv : FragVal W v) (h : Derives W Δ (.whnf v P)) : P = v := by
  generalize hf : Form.whnf v P = f at h
  cases h with
  | whnfRefl => cases hf; rfl
  | whnfStep hs _ =>
    cases hf
    cases hv with
    | sort => cases hs
    | rigid _ => unfold CVal.rigidVar at hs; cases hs
    | lam _ _ _ => cases hs
  | _ => cases hf

/-- A λ type is in weak-head normal form. -/
theorem Derives.whnf_lamType {Δ d σ b P} (h : Derives W Δ (.whnf (.lamType d σ b) P)) : P = .lamType d σ b := by
  generalize hf : Form.whnf (.lamType d σ b) P = f at h
  cases h with
  | whnfRefl => cases hf; rfl
  | whnfStep hs _ => cases hf; cases hs
  | _ => cases hf

theorem FragVal.not_isPi {c : CVal} (h : FragVal W c) : ¬ IsPi c := by
  cases h <;> simp [IsPi, CVal.rigidVar]

theorem FragVal.tagVariant {c : CVal} (h : FragVal W c) : ∀ {c'}, TagVariant W.ClassFits c c' → FragVal W c' := by
  induction h with
  | sort => intro c' hv; rw [hv.sort_inv]; exact .sort
  | rigid hA _ => intro c' hv; rw [hv.rigidVar_inv]; exact .rigid hA
  | lam hd hb _ ih =>
    intro c' hv
    cases hv with
    | lam hσ =>
      exact .lam hd hb fun i c hi h => by
        obtain ⟨c₀, h₀, hv₀⟩ := CEnv.TagVariant.cell_rev hσ h
        exact ih i c₀ hi h₀ hv₀

/-- Linked environments pushed with linked cells are linked. -/
theorem CellsLinkedT.push {Δ arg M} {m : Nat → Prop} {σ σ' : CEnv} {a a' : CVal} {S : Finset Nat}
    (h : CellsLinkedT W tr Δ arg M (fun i => m (i + 1)) σ σ' S)
    (h₀ : m 0 → ∃ S₀, S₀ ⊆ S ∧ ProvT W tr Δ arg M a a' S₀) :
    CellsLinkedT W tr Δ arg M m (σ.push a) (σ'.push a') S := by
  refine ⟨by simpa using h.1, fun i hi => ?_, fun i c c' hi hc hc' => ?_⟩
  · cases i with
    | zero => simp
    | succ i => simpa using h.2.1 i hi
  · cases i with
    | zero =>
      simp only [CEnv.cell_push_zero, Option.some.injEq] at hc hc'
      subst hc hc'
      exact h₀ hi
    | succ i =>
      simp only [CEnv.cell_push_succ] at hc hc'
      exact h.2.2 i c c' hi hc hc'

/-- **Dropping the generic inference node decreases**: a call recording nodes
below it, or reached from the rest of a body coherence's roots, which the
generic node's support avoids, is strictly below. -/
theorem body_drop_decreases {T : Trace} {ng ne nv r r' : Nat} {L C : Finset Nat}
    (hdg : Disjoint (T.supp {ng}) (T.supp (insert ne (insert nv L))))
    (hC : ∀ i ∈ C, (∃ j, j < ng ∧ T.Reach ng j ∧ T.Reach j i) ∨ ∃ j ∈ insert ne (insert nv L), T.Reach j i) :
    (supportOrder T).rel ⟨r, C⟩ ⟨r', insert ng (insert ne (insert nv L))⟩ := by
  refine Prod.Lex.left _ _ (Trace.supp_lt (r := ng) (fun i hi => ?_) ?_ ?_)
  · rcases hC i hi with ⟨j, -, hj, hji⟩ | ⟨j, hj, hji⟩
    · exact ⟨ng, by simp, hj.trans hji⟩
    · exact ⟨j, Finset.mem_insert_of_mem hj, hji⟩
  · exact Trace.mem_supp.mpr ⟨ng, by simp, .refl⟩
  · intro h
    obtain ⟨i, hi, hir⟩ := Trace.mem_supp.mp h
    rcases hC i hi with ⟨j, hjl, -, hji⟩ | ⟨j, hj, hji⟩
    · have := (hji.trans hir).le; omega
    · exact Finset.disjoint_left.mp hdg (Trace.mem_supp.mpr ⟨ng, by simp, .refl⟩)
        (Trace.mem_supp.mpr ⟨j, hj, hji.trans hir⟩)


/-- **The body coherence of an application**, from the body coherence of the
applied closure's body strictly below. The generic function is a fragment
value whose type reduces to a Π-like code, so it is a closure; its link to the
actual function is a closure link (`ProvT.closLinked`), so the actual
function is a closure of the same λ with linked captures. The generic type is
the infer-only inference of the body under the captures pushed with the
generic argument, and the actual result is the body's evaluation under the
actual captures pushed with the actual argument: the child compares them with
the same certificates and observation. It records the instantiation's
inference and the β run's body evaluation, below the parent's generic
inference and evaluation, and drops the generic node. -/
theorem BodyCoherenceT.app_case {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {M K : Nat} {cert : CVal → Prop}
    {θs θ : Valuation V} {o : SupInst}
    (IH : ∀ o', (supportOrder tr).rel o' o → ∀ arg M K θs θ, FragAll W R Δ tr arg M K cert θs θ o')
    (hb : Binds W R Δ arg M θs θ) (hbt : BinderTypes W R Δ arg θs θ) (hK : ArgBelow arg K) (hMK : M ≤ K)
    {σg σa : CEnv} {b f a : Std.U32} {i j : Std.U32} {bt r τ : CVal} {S : Finset Nat} {ng ne nv : Nat}
    {κbt κτ : ViewCert} {Sbt Sτ : Finset Nat} {X Y : V}
    (hn : W.node b = some (.App f a)) (hf : W.node f = some (.Bound i)) (ha : W.node a = some (.Bound j))
    (hcg : ∀ j c, Mentions W b j → σg.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θs c X)
    (hgv : ∀ j c, Mentions W b j → σg.cell j = some c → FragVal W c)
    (hca : ∀ j c, Mentions W b j → σa.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θ c X)
    (hl : CellsLinkedT W tr Δ arg M (Mentions W b) σg σa S)
    {g : Grade} {ps sc} (hg : DerivesT W tr (Δ.rescope ps sc) (.infer g σg b bt) ng)
    (he : DerivesT W tr Δ (.eval σa b r) ne)
    (hv : DerivesT W tr Δ (.vtype .io r τ) nv) (hκbt : ViewCertT.OK W tr Δ κbt bt Sbt)
    (hκτ : ViewCertT.OK W tr Δ κτ τ Sτ) (hn₁ : κbt.NoInst) (hn₂ : κτ.NoInst)
    (hc₁ : κbt.BindersComplete W) (hc₂ : κτ.BindersComplete W) (hw₁ : CertWellLeveled W κbt bt)
    (hw₂ : CertWellLeveled W κτ τ)
    (hdg : Disjoint (tr.supp {ng}) (tr.supp (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))))
    (hdv : Disjoint (tr.supp {nv}) (tr.supp (S ∪ Sbt ∪ Sτ)))
    (hdc : Disjoint (tr.supp Sbt) (tr.supp (S ∪ Sτ))) (hdc' : Disjoint (tr.supp Sτ) (tr.supp S))
    (ho : o = ⟨rankBody, insert ng (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))⟩)
    (hX : Interp W R Δ κbt θs bt X) (hY : Interp W R Δ κτ θ τ Y) : X = Y := by
  have hmf : Mentions W b i.val := Mentions.appF hn (Mentions.bound hf)
  have hma : Mentions W b j.val := Mentions.appA hn (Mentions.bound ha)
  obtain ⟨ps₁, sc₁, g₁, T, P, A, mT, mI, hT, hwh, hpi, hI, hmIlt, hmIr, hA⟩ := hg.inferApp_any_inv hn
  obtain ⟨cf, g₂, ps₂, sc₂, mv, hcf, -, -, hvT⟩ := hT.inferBound_any_inv hf
  obtain ⟨hcfC, Xf, hXf⟩ := hcg _ _ hmf hcf
  cases hgv _ _ hmf hcf with
  | sort =>
    obtain rfl := hvT.derives.vtype_sort_inv
    rw [hwh.whnf_fragVal .sort] at hpi
    simp [IsPi] at hpi
  | rigid hA' =>
    obtain rfl := hvT.vtype_rigidVar_inv
    rw [hwh.whnf_fragVal hA'] at hpi
    exact (hA'.not_isPi hpi).elim
  | @lam dF σc bF hdF hbF hcells =>
    obtain ⟨σc', DF, m₁, hw, -, -, -, rfl⟩ := hvT.vtype_lam_any_inv
    obtain rfl := hwh.whnf_lamType
    obtain ⟨nI, hnI, hIb⟩ := hI.instLamType_inv
    obtain ⟨F, Xa, rf, rx, ra, -, -, hra, hF, hXa, hap⟩ := he.app_inv hn
    have hFc := hF.evalBound_inv hf
    have hXac := hXa.evalBound_inv ha
    obtain ⟨S₀, hS₀, hp⟩ := hl.2.2 _ _ _ hmf hcf hFc
    cases hp.closLinked with
    | other hx => exact absurd trivial hx
    | @lam _ _ _ σF _ Sc _ _ hsF hcF hSc hlF _ =>
      obtain ⟨rb, hrb, hbody⟩ := hap.apply_lam_inv
      -- The generic argument is the argument's cell whenever the body mentions it.
      have hA₀ : Mentions W bF 0 → σg.cell j.val = some A := by
        intro hm
        rcases hA with ⟨hav, -⟩ | ⟨mA, hA⟩
        · exact absurd hm hav.not_mentions
        · exact hA.evalBound_inv ha
      -- Captures: complete, denoting, fragment values, linked.
      obtain ⟨hsc, hcc⟩ := hcfC.1.lam_cells
      obtain ⟨ρ, -, -, hρ, -, -, -⟩ := ValDenotes.lam_inv hXf
      obtain ⟨hFC, XF, hXF⟩ := hca _ _ hmf hFc
      obtain ⟨-, hFcc⟩ := hFC.1.lam_cells
      obtain ⟨ρF, -, -, hρF, -, -, -⟩ := ValDenotes.lam_inv hXF
      obtain ⟨hsc', hcc'⟩ := CEnv.varOf_cells hw hsc hcc
      have hσl : CellsLinkedT W tr Δ arg M (ClosureMentions W dF bF) σc σF S :=
        ⟨hsF, hcF, fun k c c' hk h h' => ⟨Sc k, (hSc k hk).trans hS₀, (hlF k c c' hk h h').1⟩⟩
      have hσl' := hσl.varOf hw (Or.inl rfl)
      have hcell' : ∀ k c, ClosureMentions W dF bF k → σc'.cell k = some c →
          (∃ X, ValDenotes W R Δ θs c X) ∧ FragVal W c := by
        intro k c hk h
        rcases hw with rfl | hw
        · exact ⟨⟨_, hρ k c hk h⟩, hcells k c hk h⟩
        · obtain ⟨c₀, h₀, hv₀⟩ := CEnv.TagVariant.cell_rev hw h
          exact ⟨⟨_, (hρ k c₀ hk h₀).tagVariant (hcc k c₀ hk h₀).1 (hcc k c₀ hk h₀).2 hv₀⟩,
            (hcells k c₀ hk h₀).tagVariant hv₀⟩
      have hlink : CellsLinkedT W tr Δ arg M (Mentions W bF) (σc'.push A) (σF.push Xa) S :=
        CellsLinkedT.push (hσl'.restrict fun k hk => Or.inr hk) fun hm => by
          obtain ⟨S₁, hS₁, hp₁⟩ := hl.2.2 _ _ _ hma (hA₀ hm) hXac
          exact ⟨S₁, hS₁, hp₁⟩
      have hnIr : tr.Reach ng nI := hmIr.trans (.dep hnI .refl)
      have hnIlt : nI < ng := lt_of_lt_of_le (tr.deps_lt _ _ hnI) hmIlt.le
      have hrbr : tr.Reach ne rb := .dep hra (.dep hrb .refl)
      have hsub : tr.supp (insert rb (insert nv (S ∪ Sbt ∪ Sτ))) ⊆ tr.supp (insert ne (insert nv (S ∪ Sbt ∪ Sτ))) :=
        Trace.supp_mono fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ⟨ne, by simp, hrbr⟩
          · exact ⟨x, Finset.mem_insert_of_mem hx, .refl⟩
      have hlt : (supportOrder tr).rel ⟨rankBody, insert nI (insert rb (insert nv (S ∪ Sbt ∪ Sτ)))⟩ o := by
        subst ho
        refine body_drop_decreases hdg fun x hx => ?_
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl ⟨x, hnIlt, hnIr, .refl⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inr ⟨ne, by simp, hrbr⟩
        · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, .refl⟩
      refine (IH _ hlt arg M K θs θ).body hb hbt hK hMK (σc'.push A) (σF.push Xa) bF .io ps₁ sc₁ bt r τ S nI rb nv
        κbt κτ Sbt Sτ X Y (.under hbF) (fun k hk => ?_) (fun k c hk h => ?_) (fun k c hk h => ?_)
        (fun k c hk h => ?_) hlink hIb hbody hv hκbt hκτ hn₁ hn₂ hc₁ hc₂ hw₁ hw₂
        (hdg.mono (Trace.supp_of_reach hnIr) hsub) hdv hdc hdc' rfl hX hY
      · cases k with
        | zero => simp
        | succ k => simpa using hsc' k (Or.inr hk)
      · cases k with
        | zero =>
          simp only [CEnv.cell_push_zero, Option.some.injEq] at h
          subst h
          exact hcg _ _ hma (hA₀ hk)
        | succ k =>
          simp only [CEnv.cell_push_succ] at h
          exact ⟨hcc' k c (Or.inr hk) h, (hcell' k c (Or.inr hk) h).1⟩
      · cases k with
        | zero =>
          simp only [CEnv.cell_push_zero, Option.some.injEq] at h
          subst h
          exact hgv _ _ hma (hA₀ hk)
        | succ k =>
          simp only [CEnv.cell_push_succ] at h
          exact (hcell' k c (Or.inr hk) h).2
      · cases k with
        | zero =>
          simp only [CEnv.cell_push_zero, Option.some.injEq] at h
          subst h
          exact hca _ _ hma hXac
        | succ k =>
          simp only [CEnv.cell_push_succ] at h
          exact ⟨hFcc k c (Or.inr hk) h, _, hρF k c (Or.inr hk) h⟩

end AppBody

end Kernel.Proof.Nbe
