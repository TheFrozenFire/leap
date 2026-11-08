import Proof.Nbe.ProvenanceCases

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # The projection case of the Π simulation

Run A holds a suspended projection `(h es).proj n i`, possibly applied to `x`;
run B holds the field `F` that a supplied projection took from the constructor
a supplied reduction of the linked major `m` exposed (`projLinked`), possibly
applied to a linked `x'` (`appRel`).

A's projection stays suspended until A's own run resolves it: every step of a
neutral with a trailing projection steps its major and re-projects
(`DerivesS.step_proj_split`), and a stuck projection (`neutralProj`) leaves the
projection at the end of the spine. Since A's run ends in a Π, which is not
neutral, some later re-projection succeeds: `proj_exposure` finds it inside A's
supplied run, together with a weak head reduction of the major `h es` to the
constructor (or string literal) it projected, regrouped from the steps A took.
Its size and the parts of A's run after the projection fit in A's run plus one.

The case lemmas `pi_projLinked` and `pi_projApp` then call the constructor
simulation on the two exposures of the linked majors, link A's field to B's,
match the applications (β against β through `beta_beta`; a neutral field
through `appRel`; a successor literal cannot reach a Π), and call the Π
simulation on the remaining runs. Every call is below the parent measure,
which `omega` checks. A string literal exposed by A against B's constructor is
excluded by `StrCtorExcl` at a smaller measure. -/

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

/-- **The projection case of the Π simulation**: run A reduces the suspended
projection `(h es).proj n i` to a Π; run B reduces the field `F` its supplied
projection took (`projLinked`) to a Π. The exposures correspond within the
link's evidence and both runs. The calls to the constructor, λ and Π
simulations and the string exclusion are all below this measure. -/
theorem pi_projLinked {W : World} {Δ arg} {h es m ctor cus ces n i F nm sw sp P P' s s'}
    (hpi : PiSim W Δ arg (nm + sw + sp + s + s')) (hctor : CtorSim W Δ arg (nm + sw + sp + s + s'))
    (hstr : StrCtorExcl W Δ arg (nm + sw + sp + s + s'))
    (hm : Prov W Δ arg (.neutral h es) m nm)
    (hw : DerivesS W Δ (.whnf m (.neutral (.const ctor cus .Constructor) ces)) sw)
    (hp : DerivesS W Δ (.project (.neutral (.const ctor cus .Constructor) ces) n i F) sp)
    (hA : DerivesS W Δ (.whnf (.neutral h (es ++ [.proj n i])) P) s)
    (hB : DerivesS W Δ (.whnf F P') s') (hP : IsPi P) (hP' : IsPi P') :
    PiCorrB W Δ arg P P' (nm + sw + sp + s + s') := by
  have hPn : ¬ P.IsNeutral := by cases P <;> simp_all [IsPi, CVal.IsNeutral]
  obtain ⟨K, F₀, v, sK, sp₀, sr, sq, hK, hpK, hshape, hr, hq, hle⟩ :=
    proj_exposure (rest := []) (fun _ h => by cases h) s hA hPn
  have := hpK.pos; have := hr.pos; have := hp.pos
  cases hr
  rcases hshape with ⟨c, us, es₀, d, p, f, rfl, hd, hk, hnp, hix⟩ | ⟨e, rfl⟩
  · have hcorr := hctor _ _ _ _ _ _ _ hm hK hw trivial trivial (by omega)
    obtain ⟨_, _, _, _, _, he₁, he₂, -⟩ := id hcorr
    cases he₁; cases he₂
    obtain ⟨k, hk', hlink⟩ := ctor_field_link hcorr hd hk hnp hix hp
    exact (hpi _ _ _ _ _ _ _ hlink hq hB hP hP' (by omega)).mono (by omega)
  · exact (hstr _ _ _ _ _ _ _ hm hK hw trivial (by omega)).elim

/-- **The projection-versus-field application case of the Π simulation**: run A
reduces `(h es).proj n i` applied to `x` to a Π; run B reduces the result `r'`
of its supplied application of the projected field `F` to a linked `x'`
(`appRel` over `projLinked`). After the constructor exposures, A applies its
field `F₀` to `x` inside its run: β against B's β goes through `beta_beta`; a
neutral `F₀` gives an `appRel` link to B's result; a successor literal cannot
reach a Π. -/
theorem pi_projApp {W : World} {Δ arg} {h es m ctor cus ces n i F x x' r' nm sw sp nx sa P P' s s'}
    (hpi : PiSim W Δ arg (max (nm + sw + sp) nx + sa + s + s'))
    (hctor : CtorSim W Δ arg (max (nm + sw + sp) nx + sa + s + s'))
    (hlam : LamSim W Δ arg (max (nm + sw + sp) nx + sa + s + s'))
    (hstr : StrCtorExcl W Δ arg (max (nm + sw + sp) nx + sa + s + s'))
    (hm : Prov W Δ arg (.neutral h es) m nm)
    (hw : DerivesS W Δ (.whnf m (.neutral (.const ctor cus .Constructor) ces)) sw)
    (hp : DerivesS W Δ (.project (.neutral (.const ctor cus .Constructor) ces) n i F) sp)
    (hx : Prov W Δ arg x x' nx) (hap : DerivesS W Δ (.apply F x' r') sa)
    (hA : DerivesS W Δ (.whnf (.neutral h ((es ++ [.proj n i]) ++ [.app x])) P) s)
    (hB : DerivesS W Δ (.whnf r' P') s') (hP : IsPi P) (hP' : IsPi P') :
    PiCorrB W Δ arg P P' (max (nm + sw + sp) nx + sa + s + s') := by
  have hPn : ¬ P.IsNeutral := by cases P <;> simp_all [IsPi, CVal.IsNeutral]
  rw [List.append_assoc, List.singleton_append] at hA
  obtain ⟨K, F₀, v, sK, sp₀, sr, sq, hK, hpK, hshape, hr, hq, hle⟩ :=
    proj_exposure (rest := [.app x]) (fun e h => ⟨x, by simpa using h⟩) s hA hPn
  have := hpK.pos; have := hp.pos; have := hap.pos
  -- A applies its field to `x`.
  obtain ⟨v₀, sa₀, ha₀, rfl, hsr⟩ : ∃ v₀ sa₀, DerivesS W Δ (.apply F₀ x v₀) sa₀ ∧ v = v₀ ∧
      sa₀ + 2 ≤ sr := by
    cases hr with
    | elimsApp ha hn => cases hn; exact ⟨_, _, ha, rfl, by omega⟩
  rcases hshape with ⟨c, us, es₀, d, p, f, rfl, hd, hk, hnp, hix⟩ | ⟨e, rfl⟩
  · have hcorr := hctor _ _ _ _ _ _ _ hm hK hw trivial trivial (by omega)
    obtain ⟨_, _, _, _, _, he₁, he₂, -⟩ := id hcorr
    cases he₁; cases he₂
    obtain ⟨k, hk', hlink⟩ := ctor_field_link hcorr hd hk hnp hix hp
    rcases ha₀.apply_inv with ⟨d₀, σ, b, _, _, t₁, rfl, rfl, rfl, rfl, _⟩ |
        ⟨_, _, k₀, rfl, rfl, rfl, rfl, _⟩ | ⟨h₀, es₁, _, rfl, rfl, rfl, rfl, _⟩
    · -- β against β.
      obtain ⟨n', hn', hlt⟩ := beta_beta hlam hlink trivial (by omega) hx ha₀ hap
      exact (hpi _ _ _ _ _ _ _ hn' hq hB hP hP' (by omega)).mono (by omega)
    · -- A successor literal is no Π.
      rw [WhnfD.of_not_neutral hq.derives (by simp [CVal.IsNeutral])] at hP
      exact absurd hP (by simp [IsPi])
    · -- A neutral field: B's result is linked by `appRel`.
      exact (hpi _ _ _ _ _ _ _ (.appRel hlink hx hap) hq hB hP hP' (by omega)).mono (by omega)
  · exact (hstr _ _ _ _ _ _ _ hm hK hw trivial (by omega)).elim

end Kernel.Proof.Nbe
