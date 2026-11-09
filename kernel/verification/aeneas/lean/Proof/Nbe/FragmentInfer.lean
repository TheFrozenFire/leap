import Proof.Nbe.FragmentLam

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Inference coherence, case by case

Each case derives `InferCohT` at an instance from the fragment's claims
strictly below it, dropping the later of the two inference nodes
(`pair_decreases`). An infer-only inference may be a full inference of
another checking scope (`ioOfFull`); the inversions see through it.
- **a bound variable** (`InferCohT.var_case`): both inferences type the
  linked cells, a type coherence across the cells' link;
- **a λ** (`InferCohT.lam_case`): both inferences give λ types of the body,
  with domains evaluated from one occurrence under linked captures
  (`lamType_coherent`).

The fragment's occurrences under a λ are bound variables and λs
(`FragUnder`); an application occurs only at the top of a closure body, where
body coherence meets it. The full fundamental theorem also meets infer-only
applications under a λ, which the kernel infers without checking the
argument because the term was checked before. For them it obtains:
- **the argument's typing** from that earlier full check of the same
  occurrence: a λ type's body was fully inferred under a fresh variable of its
  domain when the λ was checked (`lamFull`, `vLamFull`), or when its
  declaration was checked, and readiness keeps that check with the value
  (`PiChecked.lamType`, `ClosureProv`); an infer-only inference that is a full
  one of another scope (`ioOfFull`) contains its own check. The full check's
  argument conversion (`appFull`) types the argument there, and an inference
  coherence between the full and the infer-only inference of the occurrence,
  under linked environments, carries it to the infer-only side;
- **a certificate of the function's type** from the same full check: its
  recorded inference of the function, and the λ type's full body check as the
  Π certificate's instantiation (`ioOfFull` of the recorded body inference);
- **weak-head soundness** of the function type's reduction from the semantic
  package (`WhnfSound`), at one valuation, outside this order. -/

universe v

variable {V : Type v} [SetTheory V]

/-- **Dropping the later of two nodes decreases**: a call recording nodes
reached from `S`, or from nodes below either of the two, is strictly below. -/
theorem pair_decreases {T : Trace} {n₁ n₂ r₀ r : Nat} {S C : Finset Nat}
    (hC : ∀ i ∈ C, (∃ j ∈ S, T.Reach j i) ∨ (∃ j, j < n₁ ∧ T.Reach n₁ j ∧ T.Reach j i) ∨
      ∃ j, j < n₂ ∧ T.Reach n₂ j ∧ T.Reach j i)
    (h₁ : n₁ ∉ T.supp S) (h₂ : n₂ ∉ T.supp S) :
    (supportOrder T).rel ⟨r, C⟩ ⟨r₀, insert n₁ (insert n₂ S)⟩ := by
  have hm : max n₁ n₂ = n₁ ∨ max n₁ n₂ = n₂ := by omega
  refine Prod.Lex.left _ _ (Trace.supp_lt (r := max n₁ n₂) (fun i hi => ?_) ?_ ?_)
  · rcases hC i hi with ⟨j, hj, h⟩ | ⟨j, -, hj, h⟩ | ⟨j, -, hj, h⟩
    · exact ⟨j, by simp [hj], h⟩
    · exact ⟨n₁, by simp, hj.trans h⟩
    · exact ⟨n₂, by simp, hj.trans h⟩
  · exact Trace.mem_supp.mpr ⟨max n₁ n₂, by rcases hm with h | h <;> simp [h], .refl⟩
  · intro h
    obtain ⟨i, hi, hit⟩ := Trace.mem_supp.mp h
    rcases hC i hi with ⟨j, hj, hji⟩ | ⟨j, hjl, -, hji⟩ | ⟨j, hjl, -, hji⟩
    · have hr : max n₁ n₂ ∈ T.supp S := Trace.mem_supp.mpr ⟨j, hj, hji.trans hit⟩
      rcases hm with hm | hm <;> rw [hm] at hr
      · exact h₁ hr
      · exact h₂ hr
    · have := (hji.trans hit).le; omega
    · have := (hji.trans hit).le; omega

section Inversions

variable {W : World} {tr : Trace}

theorem Trace.Reach.lt_of_dep {T : Trace} {n m k : Nat} (hm : m ∈ T.deps n) (h : T.Reach m k) : k < n :=
  Nat.lt_of_le_of_lt h.le (T.deps_lt _ _ hm)

/-- A bound variable's inference types its cell, possibly in another checking
scope, at a node below. -/
theorem DerivesT.inferBound_any_inv {Δ g σ e i τ n} (hn : W.node e = some (.Bound i))
    (h : DerivesT W tr Δ (.infer g σ e τ) n) :
    ∃ a g' ps sc m, σ.cell i.val = some a ∧ m < n ∧ tr.Reach n m ∧
      DerivesT W tr (Δ.rescope ps sc) (.vtype g' a τ) m := by
  cases h with
  | @inferBound _ _ _ _ _ _ _ nd₁ _ hn' hc hv hd =>
    rw [hn] at hn'; cases hn'
    have hm : nd₁ ∈ tr.deps n := by simp [hd]
    exact ⟨_, _, Δ.params, Δ.scope, _, hc, tr.deps_lt _ _ hm, .dep hm .refl, hv⟩
  | @ioOfFull _ _ _ _ ps sc nd₁ _ h' hd =>
    have hm : nd₁ ∈ tr.deps n := by simp [hd]
    cases h' with
    | @inferBound _ _ _ _ _ _ _ nd₂ _ hn' hc hv hd' =>
      rw [hn] at hn'; cases hn'
      have hm' : nd₂ ∈ tr.deps nd₁ := by simp [hd']
      exact ⟨_, _, ps, sc, _, hc, Trace.Reach.lt_of_dep hm (.dep hm' .refl), .dep hm (.dep hm' .refl), hv⟩
    | _ => simp_all
  | _ => simp_all

/-- A λ's inference evaluates its domain, possibly in another checking scope,
at a node below, and returns the λ type of its body. -/
theorem DerivesT.inferLam_any_inv {Δ g σ e d b τ n} (hn : W.node e = some (.Lam d b))
    (h : DerivesT W tr Δ (.infer g σ e τ) n) :
    ∃ σ' D ps sc m, m < n ∧ tr.Reach n m ∧ DerivesT W tr (Δ.rescope ps sc) (.eval σ d D) m ∧
      Agree W e σ σ' ∧ τ = .lamType D σ' b := by
  cases h with
  | @lamIO _ _ _ _ _ _ _ nd₁ _ hn' he hag hd =>
    rw [hn] at hn'; cases hn'
    have hm : nd₁ ∈ tr.deps n := by simp [hd]
    exact ⟨_, _, Δ.params, Δ.scope, _, tr.deps_lt _ _ hm, .dep hm .refl, he, hag, rfl⟩
  | @lamFull _ _ _ _ _ _ _ _ _ _ _ nd₁ nd₂ nd₃ nd₄ _ hn' _ _ he _ _ _ hag hd =>
    rw [hn] at hn'; cases hn'
    have hm : nd₃ ∈ tr.deps n := by simp [hd]
    exact ⟨_, _, Δ.params, Δ.scope, _, tr.deps_lt _ _ hm, .dep hm .refl, he, hag, rfl⟩
  | @ioOfFull _ _ _ _ ps sc nd₁ _ h' hd =>
    have hm : nd₁ ∈ tr.deps n := by simp [hd]
    cases h' with
    | @lamFull _ _ _ _ _ _ _ _ _ _ _ nd₁' nd₂' nd₃' nd₄' _ hn' _ _ he _ _ _ hag hd' =>
      rw [hn] at hn'; cases hn'
      have hm' : nd₃' ∈ tr.deps nd₁ := by simp [hd']
      exact ⟨_, _, ps, sc, _, Trace.Reach.lt_of_dep hm (.dep hm' .refl), .dep hm (.dep hm' .refl), he, hag, rfl⟩
    | _ => simp_all
  | _ => simp_all

end Inversions

/-- `n` is outside the supports its node's support is disjoint from. -/
theorem Trace.not_mem_of_disjoint {T : Trace} {n : Nat} {S : Finset Nat} (h : Disjoint (T.supp {n}) (T.supp S)) :
    n ∉ T.supp S :=
  Finset.disjoint_left.mp h (Trace.mem_supp.mpr ⟨n, Finset.mem_singleton_self _, .refl⟩)

theorem Trace.supp_of_reach {T : Trace} {n m : Nat} (h : T.Reach n m) : T.supp {m} ⊆ T.supp {n} :=
  Trace.supp_mono fun i hi => ⟨n, Finset.mem_singleton_self _, by rw [Finset.mem_singleton.mp hi]; exact h⟩

/-- **The inference coherence of a bound variable**, from type coherence
strictly below. -/
theorem InferCohT.var_case {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {bnd : Nat → CVal → Prop} {M K : Nat} {cert : CVal → Prop} {θs θ : Valuation V} {o : SupInst}
    (IH : ∀ o', (supportOrder tr).rel o' o → ∀ arg bnd M K θs θ, FragAll W R Δ tr arg bnd M K cert θs θ o')
    (hb : Binds W R Δ arg M θs θ) (hbt : BinderTypes W R Δ arg bnd θs θ) (hK : ArgBelow arg K) (hMK : M ≤ K)
    {σ₁ σ₂ : CEnv} {e : Std.U32} {i : Std.U32} {g₁ g₂ : Grade} {t₁ t₂ : CVal} {ps₁ ps₂ sc₁ sc₂}
    {S : Finset Nat} {n₁ n₂ : Nat} {κ₁ κ₂ : ViewCert} {S₁ S₂ : Finset Nat} {X Y : V}
    (hn : W.node e = some (.Bound i))
    (hc₁ : ∀ i c, Mentions W e i → σ₁.cell i = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θs c X)
    (hc₂ : ∀ i c, Mentions W e i → σ₂.cell i = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θ c X)
    (hl : CellsLinkedT W tr Δ arg bnd M (Mentions W e) σ₁ σ₂ S)
    (h₁ : DerivesT W tr (Δ.rescope ps₁ sc₁) (.infer g₁ σ₁ e t₁) n₁)
    (h₂ : DerivesT W tr (Δ.rescope ps₂ sc₂) (.infer g₂ σ₂ e t₂) n₂)
    (hκ₁ : ViewCertT.OK W tr Δ κ₁ t₁ S₁) (hκ₂ : ViewCertT.OK W tr Δ κ₂ t₂ S₂) (hn₁ : κ₁.NoInst)
    (hn₂ : κ₂.NoInst) (hbc₁ : κ₁.BindersComplete W) (hbc₂ : κ₂.BindersComplete W)
    (hw₁ : CertWellLeveled W κ₁ t₁) (hw₂ : CertWellLeveled W κ₂ t₂)
    (d₁ : Disjoint (tr.supp {n₁}) (tr.supp (S ∪ S₁ ∪ S₂))) (d₂ : Disjoint (tr.supp {n₂}) (tr.supp (S ∪ S₁ ∪ S₂)))
    (dc : Disjoint (tr.supp S₁) (tr.supp (S ∪ S₂))) (dc' : Disjoint (tr.supp S₂) (tr.supp S))
    (ho : o = ⟨rankInferCoh, insert n₁ (insert n₂ (S ∪ S₁ ∪ S₂))⟩)
    (hX : Interp W R Δ κ₁ θs t₁ X) (hY : Interp W R Δ κ₂ θ t₂ Y) : X = Y := by
  obtain ⟨a₁, g₁', ps₁', sc₁', m₁, ha₁, hm₁, hr₁, hv₁⟩ := h₁.inferBound_any_inv hn
  obtain ⟨a₂, g₂', ps₂', sc₂', m₂, ha₂, hm₂, hr₂, hv₂⟩ := h₂.inferBound_any_inv hn
  obtain ⟨S₀, hS₀, hp⟩ := hl.2.2 _ a₁ a₂ (Mentions.bound hn) ha₁ ha₂
  have hsub : tr.supp (S₀ ∪ S₁ ∪ S₂) ⊆ tr.supp (S ∪ S₁ ∪ S₂) :=
    Trace.supp_subset_of_subset (Finset.union_subset_union (Finset.union_subset_union hS₀ le_rfl) le_rfl)
  have hlt : (supportOrder tr).rel ⟨rankTypeCoh, insert m₁ (insert m₂ (S₀ ∪ S₁ ∪ S₂))⟩ o := by
    subst ho
    refine pair_decreases (fun j hj => ?_) (Trace.not_mem_of_disjoint d₁) (Trace.not_mem_of_disjoint d₂)
    simp only [Finset.mem_insert] at hj
    rcases hj with rfl | rfl | hj
    · exact Or.inr (Or.inl ⟨j, hm₁, hr₁, .refl⟩)
    · exact Or.inr (Or.inr ⟨j, hm₂, hr₂, .refl⟩)
    · rcases Finset.mem_union.mp hj with hj | hj
      · rcases Finset.mem_union.mp hj with hj | hj
        · exact Or.inl ⟨j, by simp [hS₀ hj], .refl⟩
        · exact Or.inl ⟨j, by simp [hj], .refl⟩
      · exact Or.inl ⟨j, by simp [hj], .refl⟩
  exact (IH _ hlt arg bnd M K θs θ).typeCoh hb hbt hK hMK a₁ a₂ a₂ S₀ g₁' g₂' t₁ t₂ ps₁' sc₁' ps₂' sc₂' m₁ m₂ κ₁ κ₂
    S₁ S₂ X Y (hc₁ _ _ (Mentions.bound hn) ha₁).1 (hc₂ _ _ (Mentions.bound hn) ha₂).1 hp hv₁ (Or.inl rfl) hv₂ hκ₁ hκ₂
    hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ (d₁.mono (Trace.supp_of_reach hr₁) hsub) (d₂.mono (Trace.supp_of_reach hr₂) hsub)
    (dc.mono_right (Trace.supp_subset_of_subset (Finset.union_subset_union hS₀ le_rfl)))
    (dc'.mono_right (Trace.supp_subset_of_subset hS₀)) rfl hX hY

/-- **The inference coherence of a λ**, from the λ types' coherence strictly
below: both inferences give λ types of the body, with domains evaluated from
one occurrence under linked captures, the linked captures restricted to the
body. -/
theorem InferCohT.lam_case {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {bnd : Nat → CVal → Prop} {M K : Nat} {cert : CVal → Prop} {θs θ : Valuation V} {o : SupInst}
    (IH : ∀ o', (supportOrder tr).rel o' o → ∀ arg bnd M K θs θ, FragAll W R Δ tr arg bnd M K cert θs θ o')
    (hR : ReadingMatches W R) (hcert : ∀ c, ValComplete W c → cert c)
    (hW : WorldComplete W) (hΔc : FrameComplete W Δ) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hb : Binds W R Δ arg M θs θ) (hbt : BinderTypes W R Δ arg bnd θs θ) (hK : ArgBelow arg K) (hMK : M ≤ K)
    {σ₁ σ₂ : CEnv} {e d b : Std.U32} {g₁ g₂ : Grade} {t₁ t₂ : CVal} {ps₁ ps₂ sc₁ sc₂}
    {S : Finset Nat} {n₁ n₂ : Nat} {κ₁ κ₂ : ViewCert} {S₁ S₂ : Finset Nat} {X Y : V}
    (hn : W.node e = some (.Lam d b)) (hfrag : FragUnder W e)
    (hs₁ : ∀ i, Mentions W e i → (σ₁.cell i).isSome)
    (hc₁ : ∀ i c, Mentions W e i → σ₁.cell i = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θs c X)
    (hc₂ : ∀ i c, Mentions W e i → σ₂.cell i = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θ c X)
    (hl : CellsLinkedT W tr Δ arg bnd M (Mentions W e) σ₁ σ₂ S)
    (h₁ : DerivesT W tr (Δ.rescope ps₁ sc₁) (.infer g₁ σ₁ e t₁) n₁)
    (h₂ : DerivesT W tr (Δ.rescope ps₂ sc₂) (.infer g₂ σ₂ e t₂) n₂)
    (hκ₁ : ViewCertT.OK W tr Δ κ₁ t₁ S₁) (hκ₂ : ViewCertT.OK W tr Δ κ₂ t₂ S₂) (hn₁ : κ₁.NoInst)
    (hn₂ : κ₂.NoInst) (hbc₁ : κ₁.BindersComplete W) (hbc₂ : κ₂.BindersComplete W)
    (hw₁ : CertWellLeveled W κ₁ t₁) (hw₂ : CertWellLeveled W κ₂ t₂)
    (d₁ : Disjoint (tr.supp {n₁}) (tr.supp (S ∪ S₁ ∪ S₂))) (d₂ : Disjoint (tr.supp {n₂}) (tr.supp (S ∪ S₁ ∪ S₂)))
    (dc : Disjoint (tr.supp S₁) (tr.supp (S ∪ S₂))) (dc' : Disjoint (tr.supp S₂) (tr.supp S))
    (ho : o = ⟨rankInferCoh, insert n₁ (insert n₂ (S ∪ S₁ ∪ S₂))⟩)
    (hX : Interp W R Δ κ₁ θs t₁ X) (hY : Interp W R Δ κ₂ θ t₂ Y) : X = Y := by
  obtain ⟨σ₁', D₁, ps₁', sc₁', m₁, hm₁, hr₁, hD₁, hag₁, rfl⟩ := h₁.inferLam_any_inv hn
  obtain ⟨σ₂', D₂, ps₂', sc₂', m₂, hm₂, hr₂, hD₂, hag₂, rfl⟩ := h₂.inferLam_any_inv hn
  have hs₂ : ∀ i, Mentions W e i → (σ₂.cell i).isSome := fun i hi => (hl.2.1 i hi).mp (hs₁ i hi)
  have hD₁C : ValComplete W D₁ := hD₁.derives.sized.choose_spec.complete hW hΔc
    ⟨fun i hi => hs₁ i (Mentions.lamD hn hi), fun i a hi ha => (hc₁ i a (Mentions.lamD hn hi) ha).1⟩
  have hD₂C : ValComplete W D₂ := hD₂.derives.sized.choose_spec.complete hW hΔc
    ⟨fun i hi => hs₂ i (Mentions.lamD hn hi), fun i a hi ha => (hc₂ i a (Mentions.lamD hn hi) ha).1⟩
  have hD : ProvT W tr Δ arg bnd M D₁ D₂ (insert m₁ (insert m₂ S)) :=
    ProvT.sameOcc_of_links (Or.inr (hfrag.lam_dom hn)) (hl.restrict fun i hi => Mentions.lamD hn hi) hD₁ hD₂
  have hσ : CellsLinkedT W tr Δ arg bnd M (fun i => Mentions W b (i + 1)) σ₁' σ₂' S :=
    (hl.agree ⟨hag₁.1, fun i hi => hag₁.2 i hi⟩ ⟨hag₂.1, fun i hi => hag₂.2 i hi⟩).restrict
      fun i hi => Mentions.lamB hn hi
  have hm₁s := Trace.supp_of_reach hr₁
  have hm₂s := Trace.supp_of_reach hr₂
  simp only [Trace.supp_union', Finset.disjoint_union_right] at d₁ d₂ dc
  obtain ⟨⟨d₁S, d₁₁⟩, d₁₂⟩ := d₁
  obtain ⟨⟨d₂S, d₂₁⟩, d₂₂⟩ := d₂
  obtain ⟨dcS, dc₂⟩ := dc
  refine lamType_coherent IH hR hcert hfr hb hbt hK hMK hD hD₁C hD₂C hσ
    (fun i hi => by rw [← hag₁.2 i (Mentions.lamB hn hi)]; exact hs₁ i (Mentions.lamB hn hi))
    (fun i c hi hc => hc₁ i c (Mentions.lamB hn hi) (by rw [hag₁.2 i (Mentions.lamB hn hi)]; exact hc))
    (fun i c hi hc => hc₂ i c (Mentions.lamB hn hi) (by rw [hag₂.2 i (Mentions.lamB hn hi)]; exact hc))
    (hfrag.lam_body hn) hκ₁ hκ₂ hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ ?_ ?_ ?_ hX hY
  · simp only [Trace.supp_insert', Trace.supp_union', Finset.disjoint_union_right]
    exact ⟨⟨⟨d₁₁.symm.mono_right hm₁s, d₂₁.symm.mono_right hm₂s, dcS⟩, dcS⟩, dc₂⟩
  · simp only [Trace.supp_insert', Trace.supp_union', Finset.disjoint_union_right]
    exact ⟨⟨d₁₂.symm.mono_right hm₁s, d₂₂.symm.mono_right hm₂s, dc'⟩, dc'⟩
  · intro rk C hC
    subst ho
    have hn₁S : n₁ ∉ tr.supp (S ∪ S₁ ∪ S₂) := by
      simp only [Trace.supp_union', Finset.mem_union, not_or]
      exact ⟨⟨Trace.not_mem_of_disjoint d₁S, Trace.not_mem_of_disjoint d₁₁⟩, Trace.not_mem_of_disjoint d₁₂⟩
    have hn₂S : n₂ ∉ tr.supp (S ∪ S₁ ∪ S₂) := by
      simp only [Trace.supp_union', Finset.mem_union, not_or]
      exact ⟨⟨Trace.not_mem_of_disjoint d₂S, Trace.not_mem_of_disjoint d₂₁⟩, Trace.not_mem_of_disjoint d₂₂⟩
    refine pair_decreases (fun i hi => ?_) hn₁S hn₂S
    obtain ⟨j, hj, hji⟩ := hC i hi
    simp only [Finset.mem_union, Finset.mem_insert] at hj
    rcases hj with (((rfl | rfl | hj) | hj) | hj) | hj
    · exact Or.inr (Or.inl ⟨_, hm₁, hr₁, hji⟩)
    · exact Or.inr (Or.inr ⟨_, hm₂, hr₂, hji⟩)
    · exact Or.inl ⟨j, by simp [hj], hji⟩
    · exact Or.inl ⟨j, by simp [hj], hji⟩
    · exact Or.inl ⟨j, by simp [hj], hji⟩
    · exact Or.inl ⟨j, by simp [hj], hji⟩

/-- **Inference coherence's step**: at a fragment occurrence under a λ, from
the fragment's claims strictly below. -/
theorem InferCohT.step {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {bnd : Nat → CVal → Prop} {M K : Nat} {cert : CVal → Prop} {θs θ : Valuation V} {o : SupInst}
    (IH : ∀ o', (supportOrder tr).rel o' o → ∀ arg bnd M K θs θ, FragAll W R Δ tr arg bnd M K cert θs θ o')
    (hR : ReadingMatches W R) (hcert : ∀ c, ValComplete W c → cert c)
    (hW : WorldComplete W) (hΔc : FrameComplete W Δ) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) :
    InferCohT W R Δ tr arg bnd M K θs θ o := by
  intro hb hbt hK hMK σ₁ σ₂ e g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ S n₁ n₂ κ₁ κ₂ S₁ S₂ X Y hfrag hs₁ hc₁ hc₂ hl h₁ h₂
    hκ₁ hκ₂ hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ d₁ d₂ dc dc' ho hX hY
  cases hfrag with
  | bound hn =>
    exact InferCohT.var_case IH hb hbt hK hMK hn hc₁ hc₂ hl h₁ h₂ hκ₁ hκ₂ hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ d₁ d₂
      dc dc' ho hX hY
  | lam hn hdom hbody =>
    exact InferCohT.lam_case IH hR hcert hW hΔc hfr hb hbt hK hMK hn (.lam hn hdom hbody) hs₁ hc₁ hc₂ hl h₁ h₂ hκ₁ hκ₂
      hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ d₁ d₂ dc dc' ho hX hY

end Kernel.Proof.Nbe
