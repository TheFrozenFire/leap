import Proof.Nbe.ProvenanceCodomain

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Structure η on a neutral major, rigid included

Run A's iota step η-expands its neutral major `m0` (a rigid variable, say):
the constructor of the structure applied to the parameters from `m0`'s type and
to the projections `m0.f` (`structEta`, `etaFields`). Run B's major `m0'`,
linked to `m0`, reduces to a constructor directly. The rule's right-hand side
receives only the fields, so the parameters taken from the two types never
need linking. Each projection `m0.f` is linked to B's field `f` by
`projLinked`, with B's reduction of `m0'` and B's projection of its
constructor, a one-node derivation from the facts B's iota step recorded
(`eta_field_link`). Both steps select one rule: the structure has one
constructor, and every rule's constructor belongs to the recursor's inductive
(`ReductionWF.ruleCtor`). The results are then linked as for constructor
majors (`iota_eta_ctor_link`). -/

/-- **A projection of A's η-expansion against B's field.** A neutral major that
is not a constructor projects to a suspended projection, linked by
`projLinked` to the field of the constructor B's linked major reduces to. -/
theorem eta_field_link {W : World} {Δ arg m m' nm induct f p ctor cus ces cd cparams fields F sp sw}
    (hm : Prov W Δ arg m m' nm) (hnc : ¬ IsCtorV m) (hneu : m.IsNeutral)
    (hp : DerivesS W Δ (.project m induct f p) sp)
    (hw : DerivesS W Δ (.whnf m' (.neutral (.const ctor cus .Constructor) ces)) sw)
    (hd : W.decl ctor = some cd) (hk : cd.kind = .Constructor induct cparams fields)
    (hnp : NoProj ces) (hix : ces[cparams.val + f]? = some (.app F)) :
    Prov W Δ arg p F (nm + sw + 1) := by
  cases hp with
  | ctorProj => exact absurd trivial hnc
  | neutralProj => exact .projLinked hm hw (.ctorProj hd hk hnp hix)
  | strProj => exact hneu.elim

/-- Application-only eliminations of a neutral extend its spine, unless the
successor applied to a literal gave a literal. -/
theorem DerivesS.applyElims_neutral_appElims {W : World} {Δ h} : ∀ {es : List CElim} {xs : List CVal} {v s},
    DerivesS W Δ (.applyElims (.neutral h es) (appElims xs) v) s →
    v = .neutral h (es ++ appElims xs) ∨ ∃ k, v = .nat k
  | es, [], v, s, hd => by cases hd; simp [appElims]
  | es, x :: xs, v, s, hd => by
    rw [appElims_cons] at hd
    cases hd with
    | elimsApp ha hrest =>
      cases ha with
      | succLit =>
        cases xs with
        | nil => cases hrest; exact Or.inr ⟨_, rfl⟩
        | cons y ys => rw [appElims_cons] at hrest; cases hrest with | elimsApp hy => cases hy
      | neutralApp =>
        rcases applyElims_neutral_appElims hrest with rfl | hnat
        · exact Or.inl (by simp [appElims_cons])
        · exact Or.inr hnat

/-- A projection of a neutral major that is not a constructor is stuck. -/
theorem DerivesS.project_stuck {W : World} {Δ m n i p s} (hp : DerivesS W Δ (.project m n i p) s)
    (hnc : ¬ IsCtorV m) (hneu : m.IsNeutral) :
    ∃ h es, m = .neutral h es ∧ p = .neutral h (es ++ [.proj n i]) := by
  cases hp with
  | ctorProj => exact absurd trivial hnc
  | neutralProj => exact ⟨_, _, rfl, rfl⟩
  | strProj => exact hneu.elim

theorem List.eq_singleton_of_getElem?_zero {α} {l : List α} {x : α} (h1 : l.length = 1)
    (h0 : l[0]? = some x) : l = [x] := by
  match l, h1 with
  | [y], _ => simp at h0; simp [h0]

/-- **The fields of an η-expansion**: from field `f` on, `etaFields` applies
the accumulated neutral to the projections of the major, each from a supplied
projection. -/
theorem etaFields_spine {W : World} {Δ m induct} (hnc : ¬ IsCtorV m) (hneu : m.IsNeutral) :
    ∀ k {f h es r s}, DerivesS W Δ (.etaFields m induct f (f + k) (.neutral h es) r) s →
    ∃ ps : List CVal, ps.length = k ∧
      (∀ (j : Nat) p, ps[j]? = some p → ∃ sp, DerivesS W Δ (.project m induct (f + j) p) sp) ∧
      r = .neutral h (es ++ appElims ps)
  | 0, f, h, es, r, s, hd => by
    cases hd with
    | etaFieldsDone => exact ⟨[], rfl, by simp, by simp [appElims]⟩
    | etaFieldsNext hlt => omega
  | k + 1, f, h, es, r, s, hd => by
    cases hd with
    | etaFieldsNext _ hp ha hrest =>
      obtain ⟨h', es', _, rfl⟩ := hp.project_stuck hnc hneu
      cases ha with
      | neutralApp =>
        rw [show f + (k + 1) = (f + 1) + k by omega] at hrest
        obtain ⟨ps, hlen, hps, rfl⟩ := etaFields_spine hnc hneu k hrest
        refine ⟨.neutral h' (es' ++ [.proj induct f]) :: ps, by simp [hlen], fun j p hj => ?_,
          by simp [appElims_cons]⟩
        cases j with
        | zero => simp at hj; subst hj; exact ⟨_, hp⟩
        | succ j =>
          obtain ⟨sp, hsp⟩ := hps j p (by simpa using hj)
          exact ⟨sp, by rwa [show f + (j + 1) = f + 1 + j by omega]⟩

theorem appElims_append (xs ys : List CVal) : appElims xs ++ appElims ys = appElims (xs ++ ys) := by
  simp [appElims]

/-- A constant-headed neutral of a class that does not reduce is in weak head
normal form. -/
theorem DerivesS.whnf_inert {W : World} {Δ k us cl es r s}
    (hcl : cl ≠ .Definition ∧ cl ≠ .Recursor ∧ cl ≠ .QuotLift ∧ cl ≠ .QuotInd)
    (h : DerivesS W Δ (.whnf (.neutral (.const k us cl) es) r) s) : r = .neutral (.const k us cl) es := by
  cases h with
  | whnfRefl => rfl
  | whnfStep hs => rcases hs.step_const_class with rfl | rfl | rfl | rfl <;> simp_all

/-- A rule found for a constructor is that constructor's rule. -/
theorem find?_ctor {rules : List env.Rule} {c rule} (h : rules.find? (·.ctor = c) = some rule) :
    rule ∈ rules ∧ rule.ctor = c := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

/-- **Iota on an η-expanded major against a constructor major.** Run A's iota
step η-expands its neutral major `m0`; run B's major `m0'`, linked to `m0`,
reduces to a constructor. Both select one rule, and the rule's right-hand side
receives A's projections of `m0` and B's fields, linked by `eta_field_link`;
the parameters from the two types are dropped. The results are linked within
the larger of the rule evaluations and the argument and field bounds, plus
both applications, less two; or run A's result is a literal. -/
theorem iota_eta_ctor_link {W : World} {Δ arg M} (hwf : ReductionWF W) (hlam : LamSim W Δ arg M)
    {n d np ni nm nmin rulesV k induct} (hd : W.decl n = some d)
    (hk : d.kind = .Recursor np ni nm nmin rulesV k induct)
    {xs xs' : List CVal} {m idx pre post : Nat} {ps₀ : List ConLeche.Name} {us : List Lvl}
    {m0 m0' m2 m3 c cus ces c' cus' ces' cargs cargs' rule rule' cd cd' cparent cparent' cparams
      cparams' fields fields' rhs rhs' r r' s2 s3 s3' s4 s6 s6' s7 s7'}
    (hl : ArgsLinked W Δ arg xs xs' m) (hm0 : xs[idx]? = some m0) (hm0' : xs'[idx]? = some m0')
    (hnc : ¬ IsCtorV m0) (hη : DerivesS W Δ (.structEta induct m0 m2) s2)
    (h3 : DerivesS W Δ (.whnf m2 m3) s3)
    (h4 : DerivesS W Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) ces)) s4)
    (hc : appArgs ces = some cargs) (hr : rulesV.val.find? (·.ctor = c) = some rule)
    (hcd : W.decl c = some cd) (hkc : cd.kind = .Constructor cparent cparams fields)
    (hf : fields = rule.nfields)
    (h3' : DerivesS W Δ (.whnf m0' (.neutral (.const c' cus' .Constructor) ces')) s3')
    (hc' : appArgs ces' = some cargs') (hr' : rulesV.val.find? (·.ctor = c') = some rule')
    (hcd' : W.decl c' = some cd') (hkc' : cd'.kind = .Constructor cparent' cparams' fields')
    (hf' : fields' = rule'.nfields) (hlen' : cargs'.length = cparams'.val + fields'.val)
    (h6 : DerivesS W Δ (.eval (CEnv.root ps₀ us) rule.rhs rhs) s6)
    (h6' : DerivesS W Δ (.eval (CEnv.root ps₀ us) rule'.rhs rhs') s6')
    (h7 : DerivesS W Δ (.applyElims rhs (appElims (xs.take pre ++
      cargs.drop (cargs.length - rule.nfields.val) ++ xs.drop post)) r) s7)
    (h7' : DerivesS W Δ (.applyElims rhs' (appElims (xs'.take pre ++
      cargs'.drop (cargs'.length - rule'.nfields.val) ++ xs'.drop post)) r') s7')
    (hM : m + s3' + 1 + s6 + s6' + s7 + s7' < M) :
    (∃ n', n' + 2 ≤ max (s6 + s6') (m + s3' + 1) + s7 + s7' ∧ Prov W Δ arg r r' n') ∨
      ∃ k, r = .nat k := by
  obtain ⟨k₀, hk₀, hlink⟩ := hl.2 idx m0 m0' hm0 hm0'
  cases hη with
  | structEta hns hneu _ _ _ _ hd₁ hk₁ hc0 hcd0 hk0 _ hcc ha0 hef =>
  -- The structure's one constructor is the rule's on both sides.
  obtain ⟨d₂, _, ctors₂, _, hd₂, hk₂, hl₂⟩ := hns
  rw [hd₁] at hd₂; cases hd₂
  rw [hk₁] at hk₂; cases hk₂
  have hctors : _ = [_] := List.eq_singleton_of_getElem?_zero hl₂ hc0
  obtain ⟨hmem, rfl⟩ := find?_ctor hr
  obtain ⟨hmem', rfl⟩ := find?_ctor hr'
  obtain ⟨id, _, _, ctors, _, _, cd₂, cparams₂, fields₂, hid, hidk, hin, hcd₂, hk₂⟩ :=
    hwf.ruleCtor _ _ _ _ _ _ _ _ _ _ hd hk hmem
  obtain ⟨id', _, _, ctors', _, _, cd₂', cparams₂', fields₂', hid', hidk', hin', hcd₂', hk₂'⟩ :=
    hwf.ruleCtor _ _ _ _ _ _ _ _ _ _ hd hk hmem'
  rw [hd₁] at hid hid'; cases hid; cases hid'
  rw [hk₁] at hidk hidk'; cases hidk; cases hidk'
  rw [hctors] at hin hin'
  simp only [List.mem_singleton] at hin hin'
  rw [hin] at hcd hcd₂; rw [hin'] at hcd' hcd₂'
  rw [hcd0] at hcd hcd' hcd₂ hcd₂'; cases hcd; cases hcd'; cases hcd₂; cases hcd₂'
  rw [hk0] at hkc hkc' hk₂ hk₂'; cases hkc; cases hkc'; cases hk₂; cases hk₂'
  have hrr : rule' = rule := by rw [hin, ← hin'] at hr; rw [hr] at hr'; cases hr'; rfl
  subst hrr
  -- B's used arguments are its fields.
  have hB : cargs'.drop (cargs'.length - rule'.nfields.val) = cargs'.drop cparams.val := by
    rw [hlen', ← hf']; congr 1; omega
  rw [hB] at h7'
  have hnp' : NoProj ces' := by rw [appArgs_eq hc']; intro e he; simp [appElims] at he; grind
  -- A's used arguments are its projections of the major.
  obtain ⟨cc0, hcl, rfl⟩ := hcc
  rcases ha0.applyElims_neutral_appElims with rfl | ⟨k₁, rfl⟩
  · simp only [List.nil_append] at hef
    obtain ⟨ps, hpl, hps, rfl⟩ := etaFields_spine hnc hneu fields.val (f := 0) (by simpa using hef)
    have hcl' : cc0 = .Constructor ∨ cc0 = .Opaque := by
      rcases hcl with h | h
      · left; rw [h]; simp [World.cls, classOf, hcd0, hk0]
      · right; exact h
    rw [h3.whnf_inert (by rcases hcl' with rfl | rfl <;> simp)] at h4
    cases h4 with
    | litSame =>
      rw [appElims_append, appArgs_appElims] at hc
      cases hc
      have hA : ∀ A : List CVal, (A ++ ps).drop ((A ++ ps).length - rule'.nfields.val) = ps := by
        intro A; rw [← hf, List.length_append, hpl, Nat.add_sub_cancel, List.drop_left]
      rw [hA] at h7
      have hfld : ArgsLinked W Δ arg ps (cargs'.drop cparams.val) (k₀ + s3' + 1) := by
        refine ⟨by simp [hpl, hlen'], fun j p F hp hF => ⟨k₀ + s3' + 1, le_refl _, ?_⟩⟩
        obtain ⟨sp, hsp⟩ := hps j p hp
        rw [List.getElem?_drop] at hF
        exact eta_field_link hlink hnc hneu (by simpa using hsp) h3' hcd0 hk0 hnp'
          (by rw [appArgs_eq hc', appElims_getElem?, hF]; rfl)
      have hall := (((hl.take pre).mono (Nat.le_max_left _ (k₀ + s3' + 1))).append
        (hfld.mono (Nat.le_max_right m _))).append ((hl.drop post).mono (Nat.le_max_left _ _))
      rcases elims_sim_apps hlam hall (root_link (arg := arg) h6 h6') h7 h7' (by omega) with
        ⟨n', hle, hp⟩ | hnat
      · exact Or.inl ⟨n', by omega, hp⟩
      · exact Or.inr hnat
  · -- The successor gave a literal: no fields, nothing used on either side.
    have hf0 : fields.val = 0 := by
      generalize hfv : fields.val = F at hef
      cases hef with
      | etaFieldsDone => first | rfl | exact hfv
      | etaFieldsNext _ _ ha => cases ha
    have hA : cargs.drop (cargs.length - rule'.nfields.val) = [] := by simp [← hf, hf0]
    have hB0 : cargs'.drop cparams.val = [] := by simp [hlen', hf0]
    rw [hA] at h7; rw [hB0] at h7'
    have hall := (((hl.take pre).mono (Nat.le_max_left m (k₀ + s3' + 1))).append
      (show ArgsLinked W Δ arg [] [] _ from ⟨rfl, by simp⟩)).append
      ((hl.drop post).mono (Nat.le_max_left _ _))
    rcases elims_sim_apps hlam hall (root_link (arg := arg) h6 h6') h7 h7' (by omega) with
      ⟨n', hle, hp⟩ | hnat
    · exact Or.inl ⟨n', by omega, hp⟩
    · exact Or.inr hnat

end Kernel.Proof.Nbe
