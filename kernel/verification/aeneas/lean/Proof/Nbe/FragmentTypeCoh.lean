import Proof.Nbe.FragmentClosLink

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Type coherence, case by case

Type coherence is proved by induction on the link (`TypeCohT.of_link`), each
link at its own instance, the claims strictly below an instance being claims
strictly below every instance with a larger support at the same rank
(`supportOrder_below_mono`):
- **a tag variant** of either endpoint: the same typings, of variants of the
  linked endpoints, at the same instance;
- **a binder designation**: both typings give the binders' types, which mean
  alike by the valuations (`BinderTypes`);
- **a reflexive link** of a fragment value: a sort's and a rigid variable's
  types are complete atoms free of designated variables below the scope,
  denoting alike (`Binds.atom_coherent`); a closure's are λ types of its body
  (`TypeCohT.closure_case`), over reflexive links of its captures;
- **a same occurrence**: a bound variable's evaluations are the linked cells,
  a link whose roots the occurrence's link records; a sort's are one sort; a
  λ's are closures over the linked captures (`TypeCohT.closure_case`); an
  application's are its β runs' results, unfolded through the function's
  closure link into an argument cell, a linked capture or closures of one
  inner λ. The induction carries each link's closure link with its capture
  links' claims (`TypeCohT.of_link`). The function is a fragment value
  (`AppFunFrag`): a sort is never applied, and a rigid variable of a non-Π
  type applied to an argument has no value type.
Two closures' λ types are compared by `lamType_coherent`, their domains by a
same-occurrence link of the domain's evaluations, which lie below the typing
nodes, so every call drops the later typing node (`pair_decreases`). -/

universe v

variable {V : Type v} [SetTheory V]

/-! ## Inversions -/

section Inversions

variable {W : World} {tr : Trace}

theorem Derives.vtype_sort_inv {Δ g u τ} (h : Derives W Δ (.vtype g (.sort u) τ)) : τ = .sort u.succ := by
  generalize hf : Form.vtype g (.sort u) τ = f at h
  induction h generalizing τ with
  | vSortIO => cases hf; rfl
  | vSortFull _ => cases hf; rfl
  | vPiIO hpi _ => cases hf; exact hpi.elim
  | vtypeVariant hv _ ih => cases hf; cases hv.sort_inv; exact ih rfl
  | _ => cases hf

theorem DerivesT.vtype_rigidVar_inv {Δ g k A τ n} (h : DerivesT W tr Δ (.vtype g (.rigidVar k A) τ) n) :
    τ = A := by
  obtain ⟨_, hs⟩ := h.derives.sized
  exact vtype_rigidVar hs

/-- **A closure's value type, through tag variants**: the domain evaluated
under the closure's environment or a variant of it, recorded below. -/
theorem DerivesT.vtype_lam_any_inv {Δ g d σ b τ n} (h : DerivesT W tr Δ (.vtype g (.lam d σ b) τ) n) :
    ∃ σ' D m, (σ' = σ ∨ CEnv.TagVariant W.ClassFits σ σ') ∧ DerivesT W tr Δ (.eval σ' d D) m ∧
      m < n ∧ tr.Reach n m ∧ τ = .lamType D σ' b := by
  generalize hf : Form.vtype g (.lam d σ b) τ = f at h
  induction h generalizing σ τ with
  | @vLamIO _ _ _ _ _ nd₁ nd hd hdd =>
    cases hf
    cases hd with
    | @domLam _ _ _ _ _ ne₁ _ he hde =>
      have h₁ : nd₁ ∈ tr.deps nd := by simp [hdd]
      have h₂ : ne₁ ∈ tr.deps nd₁ := by simp [hde]
      exact ⟨_, _, _, Or.inl rfl, he, Trace.Reach.lt_of_dep h₁ (.dep h₂ .refl), .dep h₁ (.dep h₂ .refl), rfl⟩
  | @vLamFull _ _ _ _ _ _ _ _ _ nd₁ nd₂ nd₃ nd₄ nd _ _ hd _ _ _ hdd =>
    cases hf
    cases hd with
    | @domLam _ _ _ _ _ ne₁ _ he hde =>
      have h₁ : nd₃ ∈ tr.deps nd := by simp [hdd]
      have h₂ : ne₁ ∈ tr.deps nd₃ := by simp [hde]
      exact ⟨_, _, _, Or.inl rfl, he, Trace.Reach.lt_of_dep h₁ (.dep h₂ .refl), .dep h₁ (.dep h₂ .refl), rfl⟩
  | vPiIO hpi _ _ => cases hf; exact hpi.elim
  | @vtypeVariant _ _ _ _ _ nd₁ nd hv _ hdd _ ih =>
    cases hf
    cases hv with
    | lam hσ =>
      obtain ⟨σ', D, m, hvar, he, hlt, hr, rfl⟩ := ih rfl
      have h₁ : nd₁ ∈ tr.deps nd := by simp [hdd]
      refine ⟨σ', D, m, TagRel.varOf_trans (Or.inr hσ) hvar, he,
        Trace.Reach.lt_of_dep h₁ hr, .dep h₁ hr, rfl⟩
  | _ => cases hf

end Inversions

/-! ## Links and instances -/

/-- **Claims below an instance are below a larger one at the same rank.** -/
theorem supportOrder_below_mono {T : Trace} {r : Nat} {C L : Finset Nat} (hC : ∀ i ∈ C, ∃ j ∈ L, T.Reach j i)
    {o : SupInst} (h : (supportOrder T).rel o ⟨r, C⟩) : (supportOrder T).rel o ⟨r, L⟩ := by
  have hle : (T.supp C).card ≤ (T.supp L).card := Finset.card_le_card (Trace.supp_mono hC)
  obtain ⟨r', C'⟩ := o
  change Prod.Lex _ _ ((T.supp C').card, r') ((T.supp C).card, r) at h
  show Prod.Lex _ _ ((T.supp C').card, r') ((T.supp L).card, r)
  rw [Prod.lex_def] at h ⊢
  rcases h with h | ⟨h₁, h₂⟩
  · exact Or.inl (Nat.lt_of_lt_of_le h hle)
  · rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (h₁ ▸ hlt)
    · exact Or.inr ⟨h₁.trans heq, h₂⟩

section Links

variable {W : World} {tr : Trace}

/-- Links extend across tag variants of either environment, cell by cell. -/
theorem CellsLinkedT.varOf {Δ arg M m} {σ₁ σ₂ σ₁' σ₂' : CEnv} {S : Finset Nat}
    (h : CellsLinkedT W tr Δ arg M m σ₁ σ₂ S) (h₁ : σ₁' = σ₁ ∨ CEnv.TagVariant W.ClassFits σ₁ σ₁')
    (h₂ : σ₂' = σ₂ ∨ CEnv.TagVariant W.ClassFits σ₂ σ₂') : CellsLinkedT W tr Δ arg M m σ₁' σ₂' S := by
  have hR : CellsLinkedT W tr Δ arg M m σ₁ σ₂' S := by
    rcases h₂ with rfl | h₂
    · exact h
    · exact h.variantR h₂
  rcases h₁ with rfl | h₁
  · exact hR
  refine ⟨(CEnv.TagVariant.subst_eq h₁).symm.trans hR.1, fun i hm => ?_, fun i c₀ c hm h₀ h' => ?_⟩
  · rw [← hR.2.1 i hm]
    exact ⟨fun hs => CEnv.TagVariant.cell_isSome (TagRel.symm h₁) hs, fun hs => CEnv.TagVariant.cell_isSome h₁ hs⟩
  · obtain ⟨c₁, hc₁, hv⟩ := CEnv.TagVariant.cell_rev h₁ h₀
    obtain ⟨S₀, hS, hp⟩ := hR.2.2 i c₁ c hm hc₁ h'
    exact ⟨S₀, hS, .variantL hp hv⟩

/-- A variant environment has the cells of the original, complete when they are. -/
theorem CEnv.varOf_cells {m : Nat → Prop} {σ σ' : CEnv} (hv : σ' = σ ∨ CEnv.TagVariant W.ClassFits σ σ')
    (hs : ∀ i, m i → (σ.cell i).isSome) (hc : ∀ i c, m i → σ.cell i = some c → ValComplete W c) :
    (∀ i, m i → (σ'.cell i).isSome) ∧ ∀ i c, m i → σ'.cell i = some c → ValComplete W c := by
  rcases hv with rfl | hv
  · exact ⟨hs, hc⟩
  · refine ⟨fun i hi => CEnv.TagVariant.cell_isSome hv (hs i hi), fun i c hi h => ?_⟩
    obtain ⟨c₀, h₀, hv₀⟩ := CEnv.TagVariant.cell_rev hv h
    exact (hc i c₀ hi h₀).varOf (Or.inr hv₀)

theorem CVal.Complete.rigidVar_ty {k : Nat} {A : CVal} (h : CVal.Complete W (.rigidVar k A)) :
    CVal.Complete W A := by
  cases h with
  | rigid hA _ _ _ => exact hA

theorem CVal.Complete.lam_cells {d b : Std.U32} {σ : CEnv} (h : CVal.Complete W (.lam d σ b)) :
    (∀ i, ClosureMentions W d b i → (σ.cell i).isSome) ∧
      ∀ i c, ClosureMentions W d b i → σ.cell i = some c → ValComplete W c := by
  cases h with
  | lam hs hc hl => exact ⟨hs, fun i c hi h => ⟨hc i c hi h, hl i c hi h⟩⟩

theorem FragVal.not_lamType {c : CVal} (h : FragVal W c) : ¬ c.IsLamType := by
  cases h <;> simp [CVal.IsLamType, CVal.rigidVar]

end Links

/-- **Complete atoms free of designated variables below the scope mean
alike** through any recorded certificates, at valuations binding the
designations. -/
theorem Binds.atom_coherent {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace} {arg M θs θ}
    (hR : ReadingMatches W R) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0) (hb : Binds W R Δ arg M θs θ)
    {t : CVal} (ht : t.Below M) (hf : DesigFresh arg t) (hc : ValComplete W t) {κ₁ κ₂ S₁ S₂} {X Y : V}
    (hκ₁ : ViewCertT.OK W tr Δ κ₁ t S₁) (hκ₂ : ViewCertT.OK W tr Δ κ₂ t S₂)
    (hX : Interp W R Δ κ₁ θs t X) (hY : Interp W R Δ κ₂ θ t Y) : X = Y :=
  ValComplete.determinate hR hc.1 hc.2 _ _ (hb.denotes_fresh hfr ht hf ((hκ₁.interp_atom hc.2).mp hX))
    ((hκ₂.interp_atom hc.2).mp hY)

/-! ## Two closures -/

/-- **Two closures of one fragment λ over linked captures have coherent
types**: λ types of the body with domains evaluated from one occurrence under
the linked captures (`lamType_coherent`). The domains' evaluations lie below
the typing nodes; every call drops the later of them. -/
theorem TypeCohT.closure_case {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {M K : Nat} {cert : CVal → Prop}
    {θs θ : Valuation V} (hR : ReadingMatches W R) (hcert : ∀ c, ValComplete W c → cert c)
    (hW : WorldComplete W) (hΔc : FrameComplete W Δ) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hb : Binds W R Δ arg M θs θ) (hbt : BinderTypes W R Δ arg θs θ) (hK : ArgBelow arg K) (hMK : M ≤ K)
    {d b : Std.U32} {σ₁ σ₂ : CEnv} {L Sσ : Finset Nat} {x' y' t₁ t₂ : CVal} {g₁ g₂ : Grade} {ps₁ sc₁ ps₂ sc₂}
    {n₁ n₂ : Nat} {κ₁ κ₂ : ViewCert} {S₁ S₂ : Finset Nat} {X Y : V}
    (IH : ∀ o', (supportOrder tr).rel o' ⟨rankTypeCoh, insert n₁ (insert n₂ (L ∪ S₁ ∪ S₂))⟩ →
      ∀ arg M K θs θ, FragAll W R Δ tr arg M K cert θs θ o')
    (hd : FragDom W d) (hbody : FragUnder W b)
    (hσ : CellsLinkedT W tr Δ arg M (ClosureMentions W d b) σ₁ σ₂ Sσ) (hSσ : Sσ ⊆ L)
    (hs₁ : ∀ i, ClosureMentions W d b i → (σ₁.cell i).isSome)
    (hc₁ : ∀ i c, ClosureMentions W d b i → σ₁.cell i = some c → ValComplete W c)
    (hc₂ : ∀ i c, ClosureMentions W d b i → σ₂.cell i = some c → ValComplete W c)
    (hx : x' = .lam d σ₁ b ∨ TagVariant W.ClassFits (.lam d σ₁ b) x')
    (hy : y' = .lam d σ₂ b ∨ TagVariant W.ClassFits (.lam d σ₂ b) y')
    (h₁ : DerivesT W tr (Δ.rescope ps₁ sc₁) (.vtype g₁ x' t₁) n₁)
    (h₂ : DerivesT W tr (Δ.rescope ps₂ sc₂) (.vtype g₂ y' t₂) n₂)
    (hκ₁ : ViewCertT.OK W tr Δ κ₁ t₁ S₁) (hκ₂ : ViewCertT.OK W tr Δ κ₂ t₂ S₂) (hn₁ : κ₁.NoInst)
    (hn₂ : κ₂.NoInst) (hbc₁ : κ₁.BindersComplete W) (hbc₂ : κ₂.BindersComplete W)
    (hw₁ : CertWellLeveled W κ₁ t₁) (hw₂ : CertWellLeveled W κ₂ t₂)
    (d₁ : Disjoint (tr.supp {n₁}) (tr.supp (L ∪ S₁ ∪ S₂))) (d₂ : Disjoint (tr.supp {n₂}) (tr.supp (L ∪ S₁ ∪ S₂)))
    (dc : Disjoint (tr.supp S₁) (tr.supp (L ∪ S₂))) (dc' : Disjoint (tr.supp S₂) (tr.supp L))
    (hX : Interp W R Δ κ₁ θs t₁ X) (hY : Interp W R Δ κ₂ θ t₂ Y) : X = Y := by
  obtain ⟨σ₁'', rfl, hv₁⟩ := varOf_lam hx
  obtain ⟨σ₂'', rfl, hv₂⟩ := varOf_lam hy
  obtain ⟨σ₁', D₁, m₁, hv₁', he₁, hlt₁, hr₁, rfl⟩ := h₁.vtype_lam_any_inv
  obtain ⟨σ₂', D₂, m₂, hv₂', he₂, hlt₂, hr₂, rfl⟩ := h₂.vtype_lam_any_inv
  have hw₁' := TagRel.varOf_trans (kind := .env) hv₁ hv₁'
  have hw₂' := TagRel.varOf_trans (kind := .env) hv₂ hv₂'
  have hl := hσ.varOf hw₁' hw₂'
  obtain ⟨hs₁', hc₁'⟩ := CEnv.varOf_cells hw₁' hs₁ hc₁
  have hs₂ : ∀ i, ClosureMentions W d b i → (σ₂.cell i).isSome := fun i hi => (hσ.2.1 i hi).mp (hs₁ i hi)
  obtain ⟨hs₂', hc₂'⟩ := CEnv.varOf_cells hw₂' hs₂ hc₂
  have hD₁C : ValComplete W D₁ := he₁.derives.sized.choose_spec.complete hW hΔc
    ⟨fun i hi => hs₁' i (Or.inl hi), fun i a hi ha => hc₁' i a (Or.inl hi) ha⟩
  have hD₂C : ValComplete W D₂ := he₂.derives.sized.choose_spec.complete hW hΔc
    ⟨fun i hi => hs₂' i (Or.inl hi), fun i a hi ha => hc₂' i a (Or.inl hi) ha⟩
  have hD : ProvT W tr Δ arg M D₁ D₂ (insert m₁ (insert m₂ Sσ)) :=
    ProvT.sameOcc_of_links hd (hl.restrict fun i hi => Or.inl hi) he₁ he₂
  have hn₁L : n₁ ∉ tr.supp (L ∪ S₁ ∪ S₂) := Trace.not_mem_of_disjoint d₁
  have hn₂L : n₂ ∉ tr.supp (L ∪ S₁ ∪ S₂) := Trace.not_mem_of_disjoint d₂
  have hm₁ := Trace.supp_of_reach hr₁
  have hm₂ := Trace.supp_of_reach hr₂
  have hσL : tr.supp Sσ ⊆ tr.supp L := Trace.supp_subset_of_subset hSσ
  simp only [Trace.supp_union', Finset.disjoint_union_right] at d₁ d₂ dc
  obtain ⟨⟨d₁L, d₁S₁⟩, d₁S₂⟩ := d₁
  obtain ⟨⟨d₂L, d₂S₁⟩, d₂S₂⟩ := d₂
  obtain ⟨dcL, dcS₂⟩ := dc
  refine lamType_coherent IH hR hcert hfr hb hbt hK hMK hD hD₁C hD₂C (hl.restrict fun i hi => Or.inr hi)
    (fun i hi => hs₁' i (Or.inr hi)) (fun i c hi hc => hc₁' i c (Or.inr hi) hc)
    (fun i c hi hc => hc₂' i c (Or.inr hi) hc) hbody hκ₁ hκ₂ hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ ?_ ?_ ?_ hX hY
  · simp only [Trace.supp_insert', Trace.supp_union', Finset.disjoint_union_right]
    exact ⟨⟨⟨d₁S₁.symm.mono_right hm₁, d₂S₁.symm.mono_right hm₂, dcL.mono_right hσL⟩, dcL.mono_right hσL⟩, dcS₂⟩
  · simp only [Trace.supp_insert', Trace.supp_union', Finset.disjoint_union_right]
    exact ⟨⟨d₁S₂.symm.mono_right hm₁, d₂S₂.symm.mono_right hm₂, dc'.mono_right hσL⟩, dc'.mono_right hσL⟩
  · intro rk C hC
    refine pair_decreases (fun i hi => ?_) hn₁L hn₂L
    obtain ⟨j, hj, hji⟩ := hC i hi
    simp only [Finset.mem_union, Finset.mem_insert] at hj
    rcases hj with (((rfl | rfl | hj) | hj) | hj) | hj
    · exact Or.inr (Or.inl ⟨_, hlt₁, hr₁, hji⟩)
    · exact Or.inr (Or.inr ⟨_, hlt₂, hr₂, hji⟩)
    · exact Or.inl ⟨j, by simp [hSσ hj], hji⟩
    · exact Or.inl ⟨j, by simp [hSσ hj], hji⟩
    · exact Or.inl ⟨j, by simp [hj], hji⟩
    · exact Or.inl ⟨j, by simp [hj], hji⟩

/-! ## The induction on links -/

/-- **Type coherence across one link**, at the link's own instance, given the
fragment's claims strictly below it. -/
def TypeCohLink (W : World) (R : Reading V) (Δ : Ctx) (tr : Trace) (cert : CVal → Prop) (θs θ : Valuation V)
    (x y : CVal) (S : Finset Nat) : Prop :=
  ∀ x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y,
    (∀ o', (supportOrder tr).rel o' ⟨rankTypeCoh, insert n₁ (insert n₂ (S ∪ S₁ ∪ S₂))⟩ →
      ∀ arg M K θs θ, FragAll W R Δ tr arg M K cert θs θ o') →
    ValComplete W x → ValComplete W y → (x' = x ∨ TagVariant W.ClassFits x x') →
    DerivesT W tr (Δ.rescope ps₁ sc₁) (.vtype g₁ x' t₁) n₁ → (y' = y ∨ TagVariant W.ClassFits y y') →
    DerivesT W tr (Δ.rescope ps₂ sc₂) (.vtype g₂ y' t₂) n₂ →
    ViewCertT.OK W tr Δ κ₁ t₁ S₁ → ViewCertT.OK W tr Δ κ₂ t₂ S₂ → κ₁.NoInst → κ₂.NoInst →
    κ₁.BindersComplete W → κ₂.BindersComplete W → CertWellLeveled W κ₁ t₁ → CertWellLeveled W κ₂ t₂ →
    Disjoint (tr.supp {n₁}) (tr.supp (S ∪ S₁ ∪ S₂)) → Disjoint (tr.supp {n₂}) (tr.supp (S ∪ S₁ ∪ S₂)) →
    Disjoint (tr.supp S₁) (tr.supp (S ∪ S₂)) → Disjoint (tr.supp S₂) (tr.supp S) →
    Interp W R Δ κ₁ θs t₁ X → Interp W R Δ κ₂ θ t₂ Y → X = Y

/-- **A link's claim holds with more roots.** -/
theorem TypeCohLink.mono {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace} {cert : CVal → Prop}
    {θs θ : Valuation V} {x y : CVal} {S₀ S : Finset Nat} (h : TypeCohLink W R Δ tr cert θs θ x y S₀) (hS : S₀ ⊆ S) :
    TypeCohLink W R Δ tr cert θs θ x y S := by
  intro x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y IH hx hy hxv h₁ hyv h₂ hκ₁ hκ₂ hn₁ hn₂ hbc₁
    hbc₂ hw₁ hw₂ d₁ d₂ dc dc' hX hY
  have hsub : S₀ ∪ S₁ ∪ S₂ ⊆ S ∪ S₁ ∪ S₂ :=
    Finset.union_subset_union (Finset.union_subset_union hS le_rfl) le_rfl
  have hsupp := Trace.supp_subset_of_subset (T := tr) hsub
  refine h x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y
    (fun o' ho' => IH o' (supportOrder_below_mono (fun j hj => ⟨j, ?_, .refl⟩) ho')) hx hy hxv h₁ hyv h₂
    hκ₁ hκ₂ hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ (d₁.mono_right hsupp) (d₂.mono_right hsupp)
    (dc.mono_right (Trace.supp_subset_of_subset (Finset.union_subset_union hS le_rfl)))
    (dc'.mono_right (Trace.supp_subset_of_subset hS)) hX hY
  simp only [Finset.mem_insert] at hj ⊢
  rcases hj with rfl | rfl | hj
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (hsub hj))

/-- **A link's claim holds across a variant of its target.** -/
theorem TypeCohLink.variant {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace} {cert : CVal → Prop}
    {θs θ : Valuation V} {c₀ c c' : CVal} {S : Finset Nat} (h : TypeCohLink W R Δ tr cert θs θ c₀ c S)
    (hv : TagVariant W.ClassFits c c') : TypeCohLink W R Δ tr cert θs θ c₀ c' S := by
  intro x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y IH hx hy hxv h₁ hyv h₂
  exact h x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y IH hx (hy.of_variant hv) hxv h₁
    (TagRel.varOf_trans (Or.inr hv) hyv) h₂

/-- **A link's claim holds across a variant of its source.** -/
theorem TypeCohLink.variantL {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace} {cert : CVal → Prop}
    {θs θ : Valuation V} {c₀ c₀' c : CVal} {S : Finset Nat} (h : TypeCohLink W R Δ tr cert θs θ c₀ c S)
    (hv : TagVariant W.ClassFits c₀ c₀') : TypeCohLink W R Δ tr cert θs θ c₀' c S := by
  intro x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y IH hx hy hxv h₁
  exact h x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y IH (hx.of_variant hv) hy
    (TagRel.varOf_trans (Or.inr hv) hxv) h₁

/-- **The claim of a reflexive link of a fragment value.** -/
theorem TypeCohLink.refl {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {M K : Nat} {cert : CVal → Prop}
    {θs θ : Valuation V} (hR : ReadingMatches W R) (hcert : ∀ c, ValComplete W c → cert c)
    (hW : WorldComplete W) (hΔc : FrameComplete W Δ) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hb : Binds W R Δ arg M θs θ) (hbt : BinderTypes W R Δ arg θs θ) (hK : ArgBelow arg K) (hMK : M ≤ K)
    {c : CVal} (hc : c.Below M) (hf : DesigFresh arg c) (hv : FragVal W c) :
    TypeCohLink W R Δ tr cert θs θ c c ∅ := by
  intro x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y IH hx hy hxv h₁ hyv h₂ hκ₁ hκ₂ hn₁ hn₂ hbc₁
    hbc₂ hw₁ hw₂ d₁ d₂ dc dc' hX hY
  cases hv with
  | sort =>
    obtain rfl := varOf_sort hxv
    obtain rfl := varOf_sort hyv
    obtain rfl := h₁.derives.vtype_sort_inv
    obtain rfl := h₂.derives.vtype_sort_inv
    exact hb.atom_coherent hR hfr (t := .sort _) trivial (fun _ _ _ _ => trivial) ⟨.sort, by simp [CVal.IsLamType]⟩ hκ₁ hκ₂
      hX hY
  | @rigid k A hA =>
    obtain rfl := varOf_rigidVar hxv
    obtain rfl := varOf_rigidVar hyv
    obtain rfl := h₁.vtype_rigidVar_inv
    obtain rfl := h₂.vtype_rigidVar_inv
    exact hb.atom_coherent hR hfr hc.rigidVar_ty (fun k' D a ha => (hf k' D a ha).1.2)
      ⟨hx.1.rigidVar_ty, hA.not_lamType⟩ hκ₁ hκ₂ hX hY
  | @lam d σ b hd hbody hcells =>
    obtain ⟨hs, hcc⟩ := hx.1.lam_cells
    exact TypeCohT.closure_case hR hcert hW hΔc hfr hb hbt hK hMK (L := ∅) IH hd hbody
      (CellsLinkedT.of_eq σ hc (fun i c h k D a ha => CEnv.Fresh.cell (hf k D a ha) h) hcells)
      (Finset.empty_subset _) hs hcc hcc hxv hyv h₁ h₂ hκ₁ hκ₂ hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ d₁ d₂ dc dc' hX hY

/-- **Type coherence by induction on the link**, each link's claim together
with its closure link, whose capture links carry their claims. An
application occurrence's function is a fragment value: a closure, whose β run
unfolds into its body's evaluation (`ClosLinked`); a sort, which no
application evaluates; or a rigid variable of a non-Π type, whose application
has no value type. -/
theorem TypeCohT.of_link {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {M K : Nat} {cert : CVal → Prop}
    {θs θ : Valuation V} (hR : ReadingMatches W R) (hcert : ∀ c, ValComplete W c → cert c)
    (hW : WorldComplete W) (hΔc : FrameComplete W Δ) (hfr : ∀ i l, Δ.locals i = some l → l.ty.Below 0)
    (hb : Binds W R Δ arg M θs θ) (hbt : BinderTypes W R Δ arg θs θ) (hK : ArgBelow arg K) (hMK : M ≤ K) :
    ∀ {x y S}, ProvT W tr Δ arg M x y S →
      TypeCohLink W R Δ tr cert θs θ x y S ∧ ClosLinked W tr Δ arg M (TypeCohLink W R Δ tr cert θs θ) x y S := by
  intro x y S p
  induction p with
  | refl hc hf hv =>
    exact ⟨TypeCohLink.refl hR hcert hW hΔc hfr hb hbt hK hMK hc hf hv,
      ClosLinked.refl (fun _ hv' hc' hf' => TypeCohLink.refl hR hcert hW hΔc hfr hb hbt hK hMK hc' hf' hv') hv hc hf⟩
  | variant _ hv ih => exact ⟨ih.1.variant hv, ih.2.variant (fun _ _ _ _ _ hP hv' => hP.variant hv') hv⟩
  | variantL _ hv ih => exact ⟨ih.1.variantL hv, ih.2.variantL (fun _ _ _ _ _ hP hv' => hP.variantL hv') hv⟩
  | binder ha hA hA' =>
    refine ⟨?_, .other (by simp [IsLam, CVal.rigidVar])⟩
    intro x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y _ _ _ hxv h₁ hyv h₂ hκ₁ hκ₂ _ _ _ _ _ _ _ _ _ _
      hX hY
    obtain rfl := varOf_rigidVar hxv
    obtain rfl := varOf_rigidVar hyv
    obtain rfl := h₁.vtype_rigidVar_inv
    obtain rfl := h₂.vtype_rigidVar_inv
    exact hbt _ _ _ _ ha X Y ((hκ₁.interp_atom hA.2).mp hX) ((hκ₂.interp_atom hA'.2).mp hY)
  | @sameOcc σ σ' e c c' ps sc ps' sc' n n' S Sf hfo hfun hs hcells hlinks hSf he he' ih =>
    refine ⟨?_, ClosLinked.sameOcc hfo hs hcells
      (fun i c₀ c₀' hm h h' => ⟨hlinks i c₀ c₀' hm h h', (ih i c₀ c₀' hm h h').1⟩)
      (fun i c₀ c₀' hm h h' => (ih i c₀ c₀' hm h h').2) hSf he he'⟩
    have hS : S ⊆ insert n (insert n' S) := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    have bound_case : ∀ i, W.node e = some (.Bound i) → TypeCohLink W R Δ tr cert θs θ c c' (insert n (insert n' S)) :=
      fun i hn => (ih _ _ _ (Mentions.bound hn) (he.evalBound_inv hn) (he'.evalBound_inv hn)).1.mono
        ((hSf _ (Mentions.bound hn)).trans hS)
    rcases hfo with hft | hfd
    · cases hft with
      | under hu =>
        cases hu with
        | bound hn => exact bound_case _ hn
        | @lam _ d b hn hd hbody =>
          intro x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y IH hx hy hxv h₁ hyv h₂ hκ₁ hκ₂ hn₁
            hn₂ hbc₁ hbc₂ hw₁ hw₂ d₁ d₂ dc dc' hX hY
          obtain ⟨σ₀, hag, rfl⟩ := he.evalLam_inv hn
          obtain ⟨σ₀', hag', rfl⟩ := he'.evalLam_inv hn
          have hl : CellsLinkedT W tr Δ arg M (Mentions W e) σ σ' S :=
            ⟨hs, hcells, fun i c₀ c₀' hm h h' => ⟨Sf i, hSf i hm, hlinks i c₀ c₀' hm h h'⟩⟩
          obtain ⟨hs₀, hc₀⟩ := hx.1.lam_cells
          obtain ⟨-, hc₀'⟩ := hy.1.lam_cells
          exact TypeCohT.closure_case hR hcert hW hΔc hfr hb hbt hK hMK IH hd hbody
            ((hl.agree ⟨hag.1, fun i hi => hag.2 i hi⟩ ⟨hag'.1, fun i hi => hag'.2 i hi⟩).restrict
              fun i hi => hi.elim (Mentions.lamD hn) (Mentions.lamB hn))
            hS hs₀ hc₀ hc₀' hxv hyv h₁ h₂ hκ₁ hκ₂ hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ d₁ d₂ dc dc' hX hY
      | @app f a i j hn hf ha =>
        intro x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y IH hx hy hxv h₁ hyv h₂ hκ₁ hκ₂ hn₁ hn₂ hbc₁
          hbc₂ hw₁ hw₂ d₁ d₂ dc dc' hX hY
        obtain ⟨G, A, rf, rx, ra, -, -, -, hG, hA, hap⟩ := he.app_inv hn
        obtain ⟨G', A', rf', rx', ra', -, -, -, hG', hA', hap'⟩ := he'.app_inv hn
        have hmf : Mentions W e i.val := Mentions.appF hn (Mentions.bound hf)
        have hma : Mentions W e j.val := Mentions.appA hn (Mentions.bound ha)
        have hGc := hG.evalBound_inv hf
        have hG'c := hG'.evalBound_inv hf
        have hAc := hA.evalBound_inv ha
        have hA'c := hA'.evalBound_inv ha
        have hSa : Sf j.val ⊆ insert n (insert n' S) := (hSf _ hma).trans hS
        have hSg : Sf i.val ⊆ insert n (insert n' S) := (hSf _ hmf).trans hS
        cases hfun f a i G hn hf hGc with
        | sort => cases hap
        | @rigid k A₀ hA₀ =>
          obtain rfl := hap.apply_rigid_inv
          refine (h₁.derives.vtype_rigidApp (k := k) hA₀ ?_).elim
          rcases hxv with rfl | hv
          · exact ⟨_, _, rfl⟩
          · obtain ⟨h', es', rfl, hh, hs'⟩ := TagVariant.neutral_inv hv
            rw [hh.rigid_inv]
            obtain ⟨a', es'', rfl, -, -⟩ := hs'.app_inv
            exact ⟨_, _, rfl⟩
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
                exact ((ih _ _ _ hma hAc hA'c).1.mono hSa) x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y
                  IH hx hy hxv h₁ hyv h₂ hκ₁ hκ₂ hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ d₁ d₂ dc dc' hX hY
              | succ m =>
                rw [hkv, CEnv.cell_push_succ] at hc hc'
                have hcm : ClosureMentions W d₀ b₀ m := Or.inr (hkv ▸ hmk)
                exact ((hlG m _ _ hcm hc hc').2.mono ((hSG m hcm).trans hSg)) x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂
                  sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y IH hx hy hxv h₁ hyv h₂ hκ₁ hκ₂ hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ d₁ d₂ dc dc'
                  hX hY
            | @lam _ d₁' b₁ hn₁' hd₁ hb₁ =>
              obtain ⟨σ₁, hag, rfl⟩ := hbody.evalLam_inv hn₁'
              obtain ⟨σ₁', hag', rfl⟩ := hbody'.evalLam_inv hn₁'
              have hm₀ : ∀ l, ClosureMentions W d₁' b₁ l → Mentions W b₀ l :=
                fun l hl => hl.elim (Mentions.lamD hn₁') (Mentions.lamB hn₁')
              have hGl : CellsLinkedT W tr Δ arg M (fun l => Mentions W b₀ (l + 1)) σG σG' S :=
                ⟨hsG, fun l hl => hcG l (Or.inr hl), fun l c₀ c₀' hl h h' =>
                  ⟨SG l, (hSG l (Or.inr hl)).trans (hSf _ hmf), (hlG l c₀ c₀' (Or.inr hl) h h').1⟩⟩
              have hpush : CellsLinkedT W tr Δ arg M (Mentions W b₀) (σG.push A) (σG'.push A') S :=
                CellsLinkedT.push hGl fun _ => ⟨Sf j.val, hSf _ hma, hlinks _ _ _ hma hAc hA'c⟩
              have hl₁ : CellsLinkedT W tr Δ arg M (ClosureMentions W d₁' b₁) σ₁ σ₁' S :=
                (hpush.agree ⟨hag.1, fun l hl => hag.2 l hl⟩ ⟨hag'.1, fun l hl => hag'.2 l hl⟩).restrict hm₀
              obtain ⟨hs₁, hc₁⟩ := hx.1.lam_cells
              obtain ⟨-, hc₁'⟩ := hy.1.lam_cells
              exact TypeCohT.closure_case hR hcert hW hΔc hfr hb hbt hK hMK IH hd₁ hb₁ hl₁ hS hs₁ hc₁ hc₁' hxv
                hyv h₁ h₂ hκ₁ hκ₂ hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ d₁ d₂ dc dc' hX hY
    · cases hfd with
      | bound hn => exact bound_case _ hn
      | sort hn =>
        intro x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y _ _ _ hxv h₁ hyv h₂ hκ₁ hκ₂ _ _ _ _ _ _ _ _
          _ _ hX hY
        obtain ⟨u, hu, rfl⟩ := he.evalSort_inv hn
        obtain ⟨u', hu', rfl⟩ := he'.evalSort_inv hn
        rw [hu] at hu'
        cases hu'
        have hsub : u.under σ' = u.under σ := by unfold Lvl.under; rw [hs]
        rw [hsub] at hyv
        obtain rfl := varOf_sort hxv
        obtain rfl := varOf_sort hyv
        obtain rfl := h₁.derives.vtype_sort_inv
        obtain rfl := h₂.derives.vtype_sort_inv
        exact hb.atom_coherent hR hfr (t := .sort _) trivial (fun _ _ _ _ => trivial) ⟨.sort, by simp [CVal.IsLamType]⟩ hκ₁
          hκ₂ hX hY


/-- **Type coherence from its link claims**: at an instance, under valuations
binding the designations, every link's claim at its own instance. -/
theorem TypeCohT.of_linkClaims {W : World} {R : Reading V} {Δ : Ctx} {tr : Trace}
    {arg : Nat → CVal → Option CVal} {M K : Nat} {cert : CVal → Prop}
    {θs θ : Valuation V} {o : SupInst}
    (IH : ∀ o', (supportOrder tr).rel o' o → ∀ arg M K θs θ, FragAll W R Δ tr arg M K cert θs θ o')
    (h : Binds W R Δ arg M θs θ → BinderTypes W R Δ arg θs θ → ArgBelow arg K → M ≤ K →
      ∀ x y S, ProvT W tr Δ arg M x y S → TypeCohLink W R Δ tr cert θs θ x y S) :
    TypeCohT W R Δ tr arg M K θs θ o := by
  intro hb hbt hK hMK x x' y y' S g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y hx hy p hxv h₁ hyv h₂ hκ₁ hκ₂
    hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ d₁ d₂ dc dc' ho hX hY
  subst ho
  exact h hb hbt hK hMK x y S p x' y' g₁ g₂ t₁ t₂ ps₁ sc₁ ps₂ sc₂ n₁ n₂ κ₁ κ₂ S₁ S₂ X Y IH hx hy hxv h₁ hyv h₂
    hκ₁ hκ₂ hn₁ hn₂ hbc₁ hbc₂ hw₁ hw₂ d₁ d₂ dc dc' hX hY

end Kernel.Proof.Nbe
