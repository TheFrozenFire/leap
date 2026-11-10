import Proof.Nbe.FragmentObligations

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
    {arg : Nat → CVal → Option CVal} {des : Nat → CVal → Option Desig} {M K : Nat} {cert : CVal → Prop} {θs θ : Valuation V} {o : SupInst}
    (IH : ∀ o', (supportOrder tr).rel o' o → ∀ arg des M K θs θ, FragAll W R Δ tr arg des M K cert θs θ o')
    (hb : Binds W R Δ arg M θs θ) (hbt : DesigTypes W R Δ arg des θs θ) (hK : ArgBelow arg K) (hMK : M ≤ K) {σg σa : CEnv} {b i bt r τ S ng ne nv κbt κτ Sbt Sτ X Y}
    (hn : W.node b = some (.Bound i)) (_hfrag : FragTerm W b)
    (_hsg : ∀ j, Mentions W b j → (σg.cell j).isSome)
    (hcg : ∀ j c, Mentions W b j → σg.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θs c X)
    (hca : ∀ j c, Mentions W b j → σa.cell j = some c → ValComplete W c ∧ ∃ X, ValDenotes W R Δ θ c X)
    (hl : CellsLinkedT W tr Δ arg des M (Mentions W b) σg σa S)
    (hg : DerivesT W tr Δ (.infer .full σg b bt) ng) (he : DerivesT W tr Δ (.eval σa b r) ne)
    (hv : DerivesT W tr Δ (.vtype .io r τ) nv) (hκbt : ViewCertT.OK W tr Δ κbt bt Sbt)
    (hκτ : ViewCertT.OK W tr Δ κτ τ Sτ) (hn₁ : κbt.NoInst) (hn₂ : κτ.NoInst)
    (hc₁ : κbt.BindersComplete W) (hc₂ : κτ.BindersComplete W) (hw₁ : CertWellLeveled W κbt bt)
    (hw₂ : CertWellLeveled W κτ τ)
    (hdg : Disjoint (tr.supp {ng}) (tr.supp (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))))
    (hdv : Disjoint (tr.supp {nv}) (tr.supp (S ∪ Sbt ∪ Sτ)))
    (hdc : Disjoint (tr.supp Sbt) (tr.supp (S ∪ Sτ))) (hdc' : Disjoint (tr.supp Sτ) (tr.supp S))
    (ho : o = ⟨rankBody, insert ng (insert ne (insert nv (S ∪ Sbt ∪ Sτ)))⟩)
    (hX : Interp W R Δ κbt θs bt X) (hY : Interp W R Δ κτ θ τ Y) : X = Y := by
  obtain ⟨cg, m, hcgi, hm, hvg⟩ := hg.inferBound_inv hn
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
    Trace.supp_mono fun j hj => ⟨ng, Finset.mem_singleton_self _, by
      rw [Finset.mem_singleton.mp hj]; exact .dep hm .refl⟩
  have hng : ng ∈ tr.supp {ng} := Trace.mem_supp.mpr ⟨ng, Finset.mem_singleton_self _, .refl⟩
  have hlt : (supportOrder tr).rel ⟨rankTypeCoh, insert m (insert nv (S₀ ∪ Sbt ∪ Sτ))⟩ o := by
    subst ho
    refine Prod.Lex.left _ _ (Trace.supp_lt (r := ng) (fun j hj => ?_) ?_ ?_)
    · simp only [Finset.mem_insert, Finset.mem_union] at hj
      rcases hj with rfl | rfl | (hj | hj) | hj
      · exact ⟨ng, by simp, .dep hm .refl⟩
      · exact ⟨j, by simp, .refl⟩
      · exact ⟨j, by simp [hS₀ hj], .refl⟩
      · exact ⟨j, by simp [hj], .refl⟩
      · exact ⟨j, by simp [hj], .refl⟩
    · exact Trace.mem_supp.mpr ⟨ng, by simp, .refl⟩
    · intro h
      obtain ⟨j, hj, hjr⟩ := Trace.mem_supp.mp h
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have := hjr.le; have := tr.deps_lt _ _ hm; omega
      · refine Finset.disjoint_left.mp hdg hng ?_
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Trace.mem_supp.mpr ⟨j, by simp, hjr⟩
        · exact hrest (Trace.mem_supp.mpr ⟨j, hj, hjr⟩)
  exact (IH _ hlt arg des M K θs θ).typeCoh hb hbt hK hMK cg cg r r S₀ .full .io bt τ Δ.params Δ.scope Δ.params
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

end Kernel.Proof.Nbe
