import Proof.Nbe.FragmentInfer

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
    {g : Grade} (hg : DerivesT W tr Δ (.infer g σg b bt) ng) (he : DerivesT W tr Δ (.eval σa b r) ne)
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
    {g : Grade} (hg : DerivesT W tr Δ (.infer g σg b bt) ng) (he : DerivesT W tr Δ (.eval σa b r) ne)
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

end Kernel.Proof.Nbe
