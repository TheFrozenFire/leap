import Proof.Nbe.ProvenanceLit

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # The projection case of the Π simulation

`projRel` links the results of two supplied projections, at one field, of
supplied reductions of linked majors. A stuck projection stays suspended until
its run resolves it: every step of a neutral with a trailing projection steps
its major and re-projects (`DerivesS.step_proj_split`), and a stuck projection
(`neutralProj`) leaves the projection at the end of the spine. Since the run
ends in a Π, which is not neutral, some later re-projection succeeds:
`proj_exposure` finds it inside the run, with a weak head reduction of the
major to the constructor (or string literal) it projected, regrouped from the
run's steps; its size and the parts of the run after the projection fit in
the run plus one. `proj_view` gives each run's view: the reduction of the
linked major to what it projected, the field, and the rest of the run.

The case lemmas `pi_projRel` and `pi_projRelApp` call the constructor
simulation on the two views and link the fields; two string literals are one
literal (`LitSim`) whose projections take linked character lists; a string
literal against a constructor is excluded (`StrCtorExcl`). With an application
(`appRel` over a stuck projection), A applies its field to `x` inside its run:
β against B's β goes through `beta_beta`, a neutral field gives an `appRel`
link, and a successor literal or an inert field reaches no Π. Every call is
below the parent measure, which `omega` checks. -/

/-- A spine with a projection is not the two-argument spine of a native step. -/
theorem append_proj_ne_two {es rest : List CElim} {n i a b} :
    es ++ .proj n i :: rest ≠ [.app a, .app b] := by
  intro h
  have : CElim.proj n i ∈ es ++ .proj n i :: rest := by simp
  rw [h] at this
  simp at this

/-- The arguments before the first projection are unchanged by appending a
spine that starts with a projection. -/
theorem leadingArgs_append_proj {n i} {rest : List CElim} :
    ∀ es : List CElim, leadingArgs (es ++ .proj n i :: rest) =
      ((leadingArgs es).1, (leadingArgs es).2 ++ .proj n i :: rest)
  | [] => rfl
  | .app a :: es => by simp [leadingArgs, leadingArgs_append_proj es]
  | .proj .. :: es => by simp [leadingArgs]

/-- `applyElims` over an appended spine splits at the append. -/
theorem DerivesS.applyElims_append {W : World} {Δ} : ∀ {xs ys : List CElim} {f r s},
    DerivesS W Δ (.applyElims f (xs ++ ys) r) s →
    ∃ g s₁ s₂, DerivesS W Δ (.applyElims f xs g) s₁ ∧ DerivesS W Δ (.applyElims g ys r) s₂ ∧
      s₁ + s₂ ≤ s + 1
  | [], _, f, _, s, h => ⟨f, 1, s, .elimsNil, h, by omega⟩
  | .app a :: xs, ys, f, r, s, h => by
    generalize hl : (CElim.app a :: xs) ++ ys = l at h
    cases h with
    | elimsNil => cases hl
    | elimsApp ha hr =>
      simp only [List.cons_append, List.cons.injEq, CElim.app.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨g, u₁, u₂, h₁, h₂, hu⟩ := applyElims_append hr
      exact ⟨g, _ + u₁ + 1, u₂, .elimsApp ha h₁, h₂, by omega⟩
    | elimsProjRed => cases hl
    | elimsProj => cases hl
  | .proj n i :: xs, ys, f, r, s, h => by
    generalize hl : (CElim.proj n i :: xs) ++ ys = l at h
    cases h with
    | elimsNil => cases hl
    | elimsApp => cases hl
    | elimsProjRed hred hw hp hr =>
      simp only [List.cons_append, List.cons.injEq, CElim.proj.injEq] at hl
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hl
      obtain ⟨g', u₁, u₂, h₁, h₂, hu⟩ := applyElims_append hr
      exact ⟨g', _ + _ + u₁ + 1, u₂, .elimsProjRed hred hw hp h₁, h₂, by omega⟩
    | elimsProj hred hp hr =>
      simp only [List.cons_append, List.cons.injEq, CElim.proj.injEq] at hl
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hl
      obtain ⟨g', u₁, u₂, h₁, h₂, hu⟩ := applyElims_append hr
      exact ⟨g', _ + u₁ + 1, u₂, .elimsProj hred hp h₁, h₂, by omega⟩

/-- A step of a neutral whose spine continues with a projection is a step of
the shorter neutral followed by the remaining eliminations: every step rule
applies the whole spine after unfolding its head, and none consumes a
projection itself. -/
theorem DerivesS.step_proj_split {W : World} {Δ h es n i rest v t}
    (hd : DerivesS W Δ (.step (.neutral h (es ++ .proj n i :: rest)) v) t) :
    ∃ g t₁ t₂, DerivesS W Δ (.step (.neutral h es) g) t₁ ∧
      DerivesS W Δ (.applyElims g (.proj n i :: rest) v) t₂ ∧ t₁ + t₂ ≤ t + 1 := by
  generalize hl : es ++ .proj n i :: rest = l at hd
  cases hd with
  | stepLocal hv hr =>
    subst hl
    obtain ⟨g, u₁, u₂, h₁, h₂, hu⟩ := hr.applyElims_append
    exact ⟨g, _ + u₁ + 1, u₂, .stepLocal hv h₁, h₂, by omega⟩
  | stepNative => exact absurd hl append_proj_ne_two
  | stepDelta hd' hk hs hl' hv hr =>
    subst hl
    obtain ⟨g, u₁, u₂, h₁, h₂, hu⟩ := hr.applyElims_append
    exact ⟨g, _ + u₁ + 1, u₂, .stepDelta hd' hk hs hl' hv h₁, h₂, by omega⟩
  | stepIota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    subst hl
    simp only [leadingArgs_append_proj] at h3 h14 h16 h17
    obtain ⟨g, u₁, u₂, k₁, k₂, hu⟩ := h17.applyElims_append
    exact ⟨g, _, u₂, .stepIota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 k₁, k₂,
      by omega⟩
  | stepQuot h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
    subst hl
    simp only [leadingArgs_append_proj] at h2 h4 h5 h7 h8
    obtain ⟨g, u₁, u₂, k₁, k₂, hu⟩ := h8.applyElims_append
    exact ⟨g, _, u₂, .stepQuot h0 h1 h2 h3 h4 h5 h6 h7 k₁, k₂, by omega⟩

/-- Weak head reductions compose. -/
theorem DerivesS.whnf_trans {W : World} {Δ} : ∀ p {a b c q}, DerivesS W Δ (.whnf a b) p →
    DerivesS W Δ (.whnf b c) q → ∃ r, DerivesS W Δ (.whnf a c) r ∧ r + 1 ≤ p + q := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro a b c q h₁ h₂
    cases h₁ with
    | whnfRefl => exact ⟨q, h₂, by omega⟩
    | whnfStep hs hw =>
      obtain ⟨r, hr, hle⟩ := ih _ (by omega) hw h₂
      exact ⟨_ + r + 1, .whnfStep hs hr, by omega⟩

/-- Application-only eliminations of a neutral with a nonempty spine extend
its spine. -/
theorem DerivesS.applyElims_neutral_apps {W : World} {Δ h} : ∀ {es rest : List CElim} {v s},
    NoProj rest → es ≠ [] → DerivesS W Δ (.applyElims (.neutral h es) rest v) s →
    v = .neutral h (es ++ rest)
  | _, [], _, _, _, _, hd => by
    cases hd; simp
  | es, .app a :: rest, v, s, hr, hne, hd => by
    cases hd with
    | elimsApp ha hrest =>
      cases ha with
      | succLit => exact absurd rfl hne
      | neutralApp =>
        have := applyElims_neutral_apps (es := es ++ [.app a]) (fun e he => hr e (by simp [he]))
          (by simp) hrest
        simpa using this
  | _, .proj .. :: _, _, _, hr, _, _ => by
    obtain ⟨_, h⟩ := hr _ (List.mem_cons_self ..)
    cases h

/-- **A's later exposure of a suspended projection.** A supplied weak head
reduction of `(h es).proj n i` applied to application eliminations `rest`,
ending in a code that is not neutral, contains a weak head reduction of the
major `h es` to a constructor (with the field `F` at `i`) or to a string
literal, the successful projection, the remaining eliminations and the rest of
the run. Their sizes fit in A's run plus one. -/
theorem proj_exposure {W : World} {Δ n i} {rest : List CElim} (hrest : NoProj rest) :
    ∀ s {h es P}, DerivesS W Δ (.whnf (.neutral h (es ++ .proj n i :: rest)) P) s → ¬ P.IsNeutral →
    ∃ K F v sK sp sr sq, DerivesS W Δ (.whnf (.neutral h es) K) sK ∧
      DerivesS W Δ (.project K n i F) sp ∧
      ((∃ c us ces d p f, K = .neutral (.const c us .Constructor) ces ∧ W.decl c = some d ∧
          d.kind = .Constructor n p f ∧ NoProj ces ∧ ces[p.val + i]? = some (.app F)) ∨
        ∃ e, K = .str e) ∧
      DerivesS W Δ (.applyElims F rest v) sr ∧ DerivesS W Δ (.whnf v P) sq ∧
      sK + sp + sr + sq ≤ s + 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro h es P hd hP
    rcases hd.whnf_inv with ⟨_, rfl, rfl, rfl⟩ | ⟨_, v₁, _, t, q, rfl, rfl, rfl, hs, hw⟩
    · exact absurd trivial hP
    obtain ⟨g, t₁, t₂, hg, he, ht⟩ := hs.step_proj_split
    -- The eliminations after the step: reduce the major, project, apply the rest.
    obtain ⟨g', F₀, w, p, r, hgw, hp, hr, hwpr⟩ : ∃ g' F₀ w p r,
        DerivesS W Δ (.whnf g g') w ∧ DerivesS W Δ (.project g' n i F₀) p ∧
        DerivesS W Δ (.applyElims F₀ rest v₁) r ∧ w + p + r ≤ t₂ := by
      cases he with
      | elimsProjRed _ hgw hp hr => exact ⟨_, _, _, _, _, hgw, hp, hr, by omega⟩
      | elimsProj _ hp hr => exact ⟨_, _, 1, _, _, .whnfRefl, hp, hr, by omega⟩
    have hp0 := hp.pos
    have hr0 := hr.pos
    cases hp with
    | ctorProj hd' hk hnp hix =>
      exact ⟨_, F₀, v₁, t₁ + w + 1, 1, r, q, .whnfStep hg hgw, .ctorProj hd' hk hnp hix,
        Or.inl ⟨_, _, _, _, _, _, rfl, hd', hk, hnp, hix⟩, hr, hw, by omega⟩
    | neutralProj hstuck =>
      -- The projection is stuck: A's run continues from the suspended projection.
      have hv₁ := hr.applyElims_neutral_apps hrest (by simp)
      subst hv₁
      rw [List.append_assoc, List.singleton_append] at hw
      obtain ⟨K, F, v, sK, sp, sr, sq, hK, hpK, hshape, hrK, hwK, hle⟩ := ih q (by omega) hw hP
      obtain ⟨u, hu, hule⟩ := DerivesS.whnf_trans w hgw hK
      exact ⟨K, F, v, t₁ + u + 1, sp, sr, sq, .whnfStep hg hu, hpK, hshape, hrK, hwK, by omega⟩
    | strProj h₁ h₂ h₃ =>
      exact ⟨_, F₀, v₁, t₁ + w + 1, _, r, q, .whnfStep hg hgw, .strProj h₁ h₂ h₃, Or.inr ⟨_, rfl⟩,
        hr, hw, by omega⟩

/-- A projection from B's constructor at the place where A's correspondent
constructor has field `F₀` takes a field linked to `F₀`: B's projection cannot
be stuck, since the constructors and spine shapes are the same. -/
theorem ctor_field_link {W : World} {Δ arg B c us us' es ces d n p f i F₀ F sp}
    (hcorr : CtorCorrB W Δ arg (.neutral (.const c us .Constructor) es)
      (.neutral (.const c us' .Constructor) ces) B)
    (hd : W.decl c = some d) (hk : d.kind = .Constructor n p f) (hnp : NoProj es)
    (hix : es[p.val + i]? = some (.app F₀))
    (hp : DerivesS W Δ (.project (.neutral (.const c us' .Constructor) ces) n i F) sp) :
    ∃ k, k ≤ B ∧ Prov W Δ arg F₀ F k := by
  obtain ⟨c₁, _, _, es₁, ces₁, h₁, h₂, hlen, hshape⟩ := hcorr
  cases h₁; cases h₂
  have hlink : ∀ F', ces[p.val + i]? = some (.app F') → ∃ k, k ≤ B ∧ Prov W Δ arg F₀ F' k := by
    intro F' hF'
    rcases hshape _ _ _ hix hF' with ⟨_, _, he, _⟩ | ⟨a, a', he, he', hk'⟩
    · cases he
    · cases he; cases he'; exact hk'
  rcases hp.project_inv with
    ⟨_, _, _, _, _, d', p', f', _, he, rfl, rfl, rfl, rfl, hd', hk', _, hix'⟩ |
    ⟨h', _, _, _, he, rfl, rfl, rfl, rfl, hstuck⟩ |
    ⟨_, _, _, _, _, _, _, _, _, he, _⟩
  · cases he
    rw [hd] at hd'; cases hd'
    rw [hk] at hk'; cases hk'
    exact hlink _ hix'
  · cases he
    have hlt : p.val + i < ces.length := by
      rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hix).1
    rcases hstuck with hno | hproj | ⟨c₂, us₂, d₂, he₂, hd₂, hk₂⟩
    · exact absurd rfl (hno c us')
    · refine absurd (fun e he => ?_) hproj
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      obtain ⟨e₀, he₀⟩ : ∃ e₀, es[j]? = some e₀ :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hj)⟩
      rcases hshape j e₀ _ he₀ (List.getElem?_eq_getElem hj) with ⟨_, _, rfl, -⟩ | ⟨_, a', _, he', _⟩
      · obtain ⟨_, h⟩ := hnp _ (List.mem_of_getElem? he₀); cases h
      · exact ⟨a', he'⟩
    · cases he₂
      rw [hd] at hd₂; cases hd₂
      rcases hk₂ n p f hk with h | h
      · exact absurd rfl h
      · omega
  · cases he

/-- **A run's view of a projection.** A supplied reduction of a major `f` to
`K₀` and projection of `K₀`, followed by a run of the result to a code that
is not neutral, contain a reduction of `f` to a constructor (with the field
`F`) or to a string literal (projected to `F`), and a run of `F` to the same
code: directly when the projection succeeded, and from the later exposure
when it was stuck. -/
theorem proj_view {W : World} {Δ f K₀ n i g P s₀ s₁ s₂} (h₀ : DerivesS W Δ (.whnf f K₀) s₀)
    (h₁ : DerivesS W Δ (.project K₀ n i g) s₁) (h₂ : DerivesS W Δ (.whnf g P) s₂) (hP : ¬ P.IsNeutral) :
    ∃ K F sK sp sq, DerivesS W Δ (.whnf f K) sK ∧ DerivesS W Δ (.project K n i F) sp ∧
      ((∃ c us ces d p fl, K = .neutral (.const c us .Constructor) ces ∧ W.decl c = some d ∧
          d.kind = .Constructor n p fl ∧ NoProj ces ∧ ces[p.val + i]? = some (.app F)) ∨
        ∃ e, K = .str e) ∧
      DerivesS W Δ (.whnf F P) sq ∧ sK + sq < s₀ + s₁ + s₂ := by
  cases h₁ with
  | ctorProj hd hk hnp hix =>
    exact ⟨_, g, s₀, 1, s₂, h₀, .ctorProj hd hk hnp hix, Or.inl ⟨_, _, _, _, _, _, rfl, hd, hk, hnp, hix⟩,
      h₂, by omega⟩
  | neutralProj _ =>
    obtain ⟨K, F, v, sK, sp, sr, sq, hK, hpK, hshape, hr, hq, hle⟩ :=
      proj_exposure (rest := []) (fun _ h => by cases h) s₂ h₂ hP
    have := hpK.pos
    cases hr
    obtain ⟨u, hu, hule⟩ := DerivesS.whnf_trans s₀ h₀ hK
    exact ⟨K, F, u, sp, sq, hu, hpK, hshape, hq, by omega⟩
  | strProj h₁ h₂' h₃ =>
    exact ⟨_, g, s₀, _, s₂, h₀, .strProj h₁ h₂' h₃, Or.inr ⟨_, rfl⟩, h₂, by omega⟩

/-- **A run's view of a projection applied to an argument**: as `proj_view`,
when the run continues with a supplied application of the projection's result
to `x`; the view's application is of the field. -/
theorem proj_view_app {W : World} {Δ f K₀ n i g x r P s₀ s₁ sa s₂} (h₀ : DerivesS W Δ (.whnf f K₀) s₀)
    (h₁ : DerivesS W Δ (.project K₀ n i g) s₁) (ha : DerivesS W Δ (.apply g x r) sa)
    (h₂ : DerivesS W Δ (.whnf r P) s₂) (hP : ¬ P.IsNeutral) :
    ∃ K F r₀ sK sp sa₀ sq, DerivesS W Δ (.whnf f K) sK ∧ DerivesS W Δ (.project K n i F) sp ∧
      ((∃ c us ces d p fl, K = .neutral (.const c us .Constructor) ces ∧ W.decl c = some d ∧
          d.kind = .Constructor n p fl ∧ NoProj ces ∧ ces[p.val + i]? = some (.app F)) ∨
        ∃ e, K = .str e) ∧
      DerivesS W Δ (.apply F x r₀) sa₀ ∧ DerivesS W Δ (.whnf r₀ P) sq ∧
      ∃ t, sK ≤ s₀ + s₁ + t ∧ t + sa₀ + sq ≤ sa + s₂ := by
  cases h₁ with
  | ctorProj hd hk hnp hix =>
    exact ⟨_, g, r, s₀, 1, sa, s₂, h₀, .ctorProj hd hk hnp hix,
      Or.inl ⟨_, _, _, _, _, _, rfl, hd, hk, hnp, hix⟩, ha, h₂, 0, by omega, by omega⟩
  | neutralProj _ =>
    rw [ha.apply_neutral_ne (by simp)] at h₂
    rw [List.append_assoc, List.singleton_append] at h₂
    obtain ⟨K, F, v, sK, sp, sr, sq, hK, hpK, hshape, hr, hq, hle⟩ :=
      proj_exposure (rest := [.app x]) (fun e h => ⟨x, by simpa using h⟩) s₂ h₂ hP
    have := hpK.pos; have := ha.pos
    cases hr with
    | elimsApp ha₀ hn =>
      cases hn
      obtain ⟨u, hu, hule⟩ := DerivesS.whnf_trans s₀ h₀ hK
      exact ⟨K, F, _, u, sp, _, sq, hu, hpK, hshape, ha₀, hq, sK, by omega, by omega⟩
  | strProj h₁ h₂' h₃ =>
    exact ⟨_, g, r, s₀, _, sa, s₂, h₀, .strProj h₁ h₂' h₃, Or.inr ⟨_, rfl⟩, ha, h₂, 0, by omega,
      by omega⟩

/-- **Run A's view of its stuck projection applied to `x`.** -/
theorem proj_view_stuck_app {W : World} {Δ f h es n i x P s₀ s₁ s}
    (h₀ : DerivesS W Δ (.whnf f (.neutral h es)) s₀)
    (h₁ : DerivesS W Δ (.project (.neutral h es) n i (.neutral h (es ++ [.proj n i]))) s₁)
    (h₂ : DerivesS W Δ (.whnf (.neutral h ((es ++ [.proj n i]) ++ [.app x])) P) s) (hP : ¬ P.IsNeutral) :
    ∃ K F r₀ sK sp sa₀ sq, DerivesS W Δ (.whnf f K) sK ∧ DerivesS W Δ (.project K n i F) sp ∧
      ((∃ c us ces d p fl, K = .neutral (.const c us .Constructor) ces ∧ W.decl c = some d ∧
          d.kind = .Constructor n p fl ∧ NoProj ces ∧ ces[p.val + i]? = some (.app F)) ∨
        ∃ e, K = .str e) ∧
      DerivesS W Δ (.apply F x r₀) sa₀ ∧ DerivesS W Δ (.whnf r₀ P) sq ∧
      ∃ t, sK ≤ s₀ + s₁ + t ∧ t + sa₀ + sq < s := by
  rw [List.append_assoc, List.singleton_append] at h₂
  obtain ⟨K, F, v, sK, sp, sr, sq, hK, hpK, hshape, hr, hq, hle⟩ :=
    proj_exposure (rest := [.app x]) (fun e h => ⟨x, by simpa using h⟩) s h₂ hP
  have := hpK.pos; have := h₁.pos
  cases hr with
  | elimsApp ha₀ hn =>
    cases hn
    obtain ⟨u, hu, hule⟩ := DerivesS.whnf_trans s₀ h₀ hK
    exact ⟨K, F, _, u, sp, _, sq, hu, hpK, hshape, ha₀, hq, sK, by omega, by omega⟩

/-- An inert result reaches no Π. -/
theorem Inert.no_pi {W : World} {Δ v P s} (hv : Inert v) (h : DerivesS W Δ (.whnf v P) s) (hP : IsPi P) :
    False := by
  rw [hv.whnf h] at hP
  obtain ⟨_, _, _, _, rfl, _⟩ := hv
  exact hP

/-- An application of an inert function reaches no Π. -/
theorem Inert.apply_no_pi {W : World} {Δ v x r P sa s} (hv : Inert v) (ha : DerivesS W Δ (.apply v x r) sa)
    (h : DerivesS W Δ (.whnf r P) s) (hP : IsPi P) : False := by
  obtain ⟨k, us, cl, es, rfl, hcl⟩ := hv
  cases ha with
  | succLit =>
    rw [WhnfD.of_not_neutral h.derives (by simp [CVal.IsNeutral])] at hP
    exact hP
  | neutralApp => exact Inert.no_pi ⟨_, _, _, _, rfl, hcl⟩ h hP

/-- **The projection case of the Π simulation**: two supplied projections at
one field of supplied reductions of linked majors (`projRel`), each run on to a
Π. Each run's view finds the constructor or string literal it projected; the
constructor simulation links the constructors' fields, a string literal
against a constructor is excluded, and two string literals are one literal
whose projections take linked character lists. -/
theorem pi_projRel {W : World} {Δ arg cert} (hwf : ReductionWF W)
    {f f' K₀ K₀' n i g g' nf sa sp sb sq P P' s s'}
    (hpi : PiSim W Δ arg cert (nf + sa + sp + sb + sq + s + s'))
    (hctor : CtorSim W Δ arg (nf + sa + sp + sb + sq + s + s'))
    (hstr : StrCtorExcl W Δ arg (nf + sa + sp + sb + sq + s + s'))
    (hlit : LitSim W Δ arg (nf + sa + sp + sb + sq + s + s'))
    (hf : Prov W Δ arg f f' nf) (ha : DerivesS W Δ (.whnf f K₀) sa)
    (hp : DerivesS W Δ (.project K₀ n i g) sp) (hb : DerivesS W Δ (.whnf f' K₀') sb)
    (hq : DerivesS W Δ (.project K₀' n i g') sq)
    (hA : DerivesS W Δ (.whnf g P) s) (hB : DerivesS W Δ (.whnf g' P') s') (hP : IsPi P) (hP' : IsPi P') :
    PiJoinB W Δ arg cert P P' (nf + sa + sp + sb + sq + s + s') := by
  have hPn : ¬ P.IsNeutral := by cases P <;> simp_all [IsPi, CVal.IsNeutral]
  have hPn' : ¬ P'.IsNeutral := by cases P' <;> simp_all [IsPi, CVal.IsNeutral]
  obtain ⟨K, F, sK, spK, sqA, hK, hpK, hshape, hqA, hleA⟩ := proj_view ha hp hA hPn
  obtain ⟨K', F', sK', spK', sqB, hK', hpK', hshape', hqB, hleB⟩ := proj_view hb hq hB hPn'
  rcases hshape with ⟨c, us, ces, d, p, fl, rfl, hd, hk, hnp, hix⟩ | ⟨e, rfl⟩ <;>
    rcases hshape' with ⟨c', us', ces', d', p', fl', rfl, hd', hk', hnp', hix'⟩ | ⟨e', rfl⟩
  · have hcorr := hctor _ _ _ _ _ _ _ hf hK hK' trivial trivial (by omega)
    obtain ⟨_, _, _, _, _, he₁, he₂, -⟩ := id hcorr
    cases he₁; cases he₂
    obtain ⟨k, hk₀, hlink⟩ := ctor_field_link hcorr hd hk hnp hix hpK'
    exact (hpi _ _ _ _ _ _ _ hlink hqA hqB hP hP' (by omega)).mono (by omega)
  · exact (hstr _ _ _ _ _ _ _ hf hK hK' (Or.inr ⟨trivial, _, rfl⟩) (by omega)).elim
  · exact (hstr _ _ _ _ _ _ _ hf hK hK' (Or.inl ⟨⟨_, rfl⟩, trivial⟩) (by omega)).elim
  · cases hlit _ _ _ _ _ _ _ hf hK hK' trivial trivial (by omega)
    rcases str_field_link (arg := arg) hwf hpK hpK' with hlink | hi | hi
    · exact (hpi _ _ _ _ _ _ _ hlink hqA hqB hP hP' (by omega)).mono (by omega)
    · exact (hi.no_pi hqA hP).elim
    · exact (hi.no_pi hqB hP').elim

/-- **The projection-versus-field application case of the Π simulation**: run
A's stuck projection applied to `x` (`appRel` over `projRel`), against B's
supplied application of its projection's result to a linked `x'`. After the
two views, the fields are linked as in `pi_projRel`; A applies its field to
`x` inside its run: β against B's β goes through `beta_beta`, a neutral field
gives an `appRel` link to B's result, and a successor literal or an inert
field reaches no Π. When A's projection was not stuck, A's code is an
application of the neutral field itself, the general application case. -/
theorem pi_projRelApp {W : World} {Δ arg cert} (hwf : ReductionWF W)
    {f f' h es K₀' n i g' x x' r' nf sa sp sb sq nx sx P P' s s'}
    (hpi : PiSim W Δ arg cert (max (nf + sa + sp + sb + sq) nx + sx + s + s'))
    (hctor : CtorSim W Δ arg (max (nf + sa + sp + sb + sq) nx + sx + s + s'))
    (hlam : LamSim W Δ arg (max (nf + sa + sp + sb + sq) nx + sx + s + s'))
    (hstr : StrCtorExcl W Δ arg (max (nf + sa + sp + sb + sq) nx + sx + s + s'))
    (hlit : LitSim W Δ arg (max (nf + sa + sp + sb + sq) nx + sx + s + s'))
    (hf : Prov W Δ arg f f' nf) (ha : DerivesS W Δ (.whnf f (.neutral h es)) sa)
    (hp : DerivesS W Δ (.project (.neutral h es) n i (.neutral h (es ++ [.proj n i]))) sp)
    (hb : DerivesS W Δ (.whnf f' K₀') sb) (hq : DerivesS W Δ (.project K₀' n i g') sq)
    (hx : Prov W Δ arg x x' nx) (hap : DerivesS W Δ (.apply g' x' r') sx)
    (hA : DerivesS W Δ (.whnf (.neutral h ((es ++ [.proj n i]) ++ [.app x])) P) s)
    (hB : DerivesS W Δ (.whnf r' P') s') (hP : IsPi P) (hP' : IsPi P') :
    PiJoinB W Δ arg cert P P' (max (nf + sa + sp + sb + sq) nx + sx + s + s') := by
  have hPn : ¬ P.IsNeutral := by cases P <;> simp_all [IsPi, CVal.IsNeutral]
  have hPn' : ¬ P'.IsNeutral := by cases P' <;> simp_all [IsPi, CVal.IsNeutral]
  obtain ⟨K, F, r₀, sK, spK, sa₀, sqA, hK, hpK, hshape, ha₀, hqA, t, htK, hleA⟩ :=
    proj_view_stuck_app ha hp hA hPn
  obtain ⟨K', F', r₀', sK', spK', sa₀', sqB, hK', hpK', hshape', ha₀', hqB, t', htK', hleB⟩ :=
    proj_view_app hb hq hap hB hPn'
  -- With the fields linked within `B`, A's application of its field gives the result.
  have finish : ∀ k, k ≤ nf + sK + sK' → Prov W Δ arg F F' k →
      PiJoinB W Δ arg cert P P' (max (nf + sa + sp + sb + sq) nx + sx + s + s') := by
    intro k hk hlink
    have := ha₀.pos; have := ha₀'.pos
    rcases ha₀.apply_inv with ⟨_, _, _, _, _, t₁, rfl, rfl, rfl, rfl, _⟩ |
        ⟨_, _, _, rfl, rfl, rfl, rfl, _⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl, _⟩
    · obtain ⟨n', hn', hlt⟩ := beta_beta hlam hlink trivial (by omega) hx ha₀ ha₀'
      exact (hpi _ _ _ _ _ _ _ hn' hqA hqB hP hP' (by omega)).mono (by omega)
    · rw [WhnfD.of_not_neutral hqA.derives (by simp [CVal.IsNeutral])] at hP
      exact hP.elim
    · exact (hpi _ _ _ _ _ _ _ (.appRel hlink hx ha₀') hqA hqB hP hP' (by omega)).mono (by omega)
  rcases hshape with ⟨c, us, ces, d, p, fl, rfl, hd, hk, hnp, hix⟩ | ⟨e, rfl⟩ <;>
    rcases hshape' with ⟨c', us', ces', d', p', fl', rfl, hd', hk', hnp', hix'⟩ | ⟨e', rfl⟩
  · have hcorr := hctor _ _ _ _ _ _ _ hf hK hK' trivial trivial (by omega)
    obtain ⟨_, _, _, _, _, he₁, he₂, -⟩ := id hcorr
    cases he₁; cases he₂
    obtain ⟨k, hk₀, hlink⟩ := ctor_field_link hcorr hd hk hnp hix hpK'
    exact finish k hk₀ hlink
  · exact (hstr _ _ _ _ _ _ _ hf hK hK' (Or.inr ⟨trivial, _, rfl⟩) (by omega)).elim
  · exact (hstr _ _ _ _ _ _ _ hf hK hK' (Or.inl ⟨⟨_, rfl⟩, trivial⟩) (by omega)).elim
  · cases hlit _ _ _ _ _ _ _ hf hK hK' trivial trivial (by omega)
    rcases str_field_link (arg := arg) hwf hpK hpK' with hlink | hi | hi
    · exact finish 0 (Nat.zero_le _) hlink
    · exact (hi.apply_no_pi ha₀ hqA hP).elim
    · exact (hi.apply_no_pi ha₀' hqB hP').elim

end Kernel.Proof.Nbe
