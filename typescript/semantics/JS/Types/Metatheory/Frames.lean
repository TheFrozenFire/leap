import JS.Types.Metatheory.Facts

namespace JS.Types

/-- Array lengths may grow while an existing reference remains valid. -/
def LengthsGrow (s s' : State) : Prop :=
  ∀ loc len w, (s.obj? loc).map (·.kind) = some (.array len w) →
    ∃ len' w', (s'.obj? loc).map (·.kind) = some (.array len' w') ∧ len ≤ len'

theorem EnvMatches.IdxValue.frame {s s' : State} {env : EnvLoc}
    (hb : ∀ x l b, BindingAt s env x l b → BindingAt s' env x l b) {i : Idx} {n : Nat}
    (h : EnvMatches.IdxValue s env i n) : EnvMatches.IdxValue s' env i n := by
  cases i with
  | lit _ => exact h
  | var x =>
    obtain ⟨l, b, v, hx, hv, hn⟩ := h
    exact ⟨l, b, v, hb x l b hx, hv, hn⟩

theorem BoundHolds.frame {s s' : State} {env : EnvLoc}
    (hb : ∀ x l b, BindingAt s env x l b → BindingAt s' env x l b)
    (hl : LengthsGrow s s') {i : Idx} {a : String} (h : BoundHolds s env i a) :
    BoundHolds s' env i a := by
  obtain ⟨la, ba, loc, len, w, n, ha, hv, ho, hi, hn⟩ := h
  obtain ⟨len', w', ho', hg⟩ := hl loc len w ho
  exact ⟨la, ba, loc, len', w', n, hb a la ba ha, hv, ho', hi.frame hb, Nat.lt_of_lt_of_le hn hg⟩

/-- Property writes preserve flow facts when bindings and storage types are stable and lengths do not shrink. -/
theorem EnvMatches.frame {W W' : StoreTy} {s s' : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) (hw : W ≼ W')
    (hb : ∀ x l b, BindingAt s env x l b → BindingAt s' env x l b)
    (hl : LengthsGrow s s')
    (hc : ∀ x, Φ.uninit.contains x = true →
      EnvMatches.ClosureMayRead s' env x → EnvMatches.ClosureMayRead s env x)
    (ht : ∀ v, ThisIs s env v → ThisIs s' env v) :
    EnvMatches W' s' env Γ σ (some Φ) := by
  refine ⟨?_, ?_, fun x hx hc' => h.2.2.1 x hx (hc x hx hc'), ?_⟩
  · intro x vt hx
    obtain ⟨l, b, bs, hbind, hworld, hmem, hmut, hval⟩ := h.1 x vt hx
    obtain ⟨bs', hworld', hsub⟩ := hw.2 l bs hworld
    refine ⟨l, b, bs', hb x l b hbind, hworld', hsub _ hmem, hmut, fun hi => ?_⟩
    obtain ⟨v, hv, hvty⟩ := hval hi
    exact ⟨v, hv, fun t ht => ValueHasType.mono hw _ (hvty t ht)⟩
  · intro i a hi
    exact BoundHolds.frame hb hl (h.2.1 i a hi)
  · obtain ⟨v, hv, hty⟩ := h.2.2.2
    exact ⟨v, ht v hv, ValueHasType.mono hw _ hty⟩

/-- Calls preserve values of stable bindings and initialization of every binding. -/
def CallBindings (Γ : Ctx) (s s' : State) (env : EnvLoc) : Prop :=
  ∀ x l b, BindingAt s env x l b → ∃ b', BindingAt s' env x l b' ∧
    (b.mutable = true → b'.mutable = true) ∧
    (b.value.isSome = true → b'.value.isSome = true) ∧
    (Γ.stable x = true → b'.value = b.value)

theorem CallBindings.same_value {Γ : Ctx} {s s' : State} {env : EnvLoc}
    (h : CallBindings Γ s s' env) {x : String} {l : EnvLoc} {b : Binding} {v : Value}
    (hb : BindingAt s env x l b) (hv : b.value = some v) (hx : Γ.stable x = true) :
    ∃ b', BindingAt s' env x l b' ∧ b'.value = some v := by
  obtain ⟨b', hb', _, _, hh⟩ := h x l b hb
  exact ⟨b', hb', (hh hx).trans hv⟩

theorem CallBindings.idx {Γ : Ctx} {s s' : State} {env : EnvLoc}
    (h : CallBindings Γ s s' env) {i : Idx} {n : Nat}
    (hstable : match i with | .var x => Γ.stable x = true | .lit _ => True)
    (hi : EnvMatches.IdxValue s env i n) : EnvMatches.IdxValue s' env i n := by
  cases i with
  | lit _ => exact hi
  | var x =>
    obtain ⟨l, b, v, hb, hv, hn⟩ := hi
    obtain ⟨b', hb', hv'⟩ := h.same_value hb hv hstable
    exact ⟨l, b', v, hb', hv', hn⟩

/-- The facts retained by a call hold after its permitted binding and heap effects. -/
theorem EnvMatches.afterCall_frame {W W' : StoreTy} {s s' : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) (hw : W ≼ W') (hs' : StoreOK W' s')
    (hb : CallBindings Γ s s' env) (hl : LengthsGrow s s')
    (hc : ∀ x, Φ.uninit.contains x = true →
      EnvMatches.ClosureMayRead s' env x → EnvMatches.ClosureMayRead s env x)
    (ht : ∀ v, ThisIs s env v → ThisIs s' env v) :
    EnvMatches W' s' env Γ σ (some (Φ.afterCall Γ)) := by
  refine ⟨?_, ?_, fun x hx hc' => h.2.2.1 x hx (hc x hx hc'), ?_⟩
  · intro x vt hx
    obtain ⟨l, b, bs, hbind, hworld, hmem, hmut, hval⟩ := h.1 x vt hx
    obtain ⟨bs', hworld', hsub⟩ := hw.2 l bs hworld
    obtain ⟨b', hbind', hmut', hinit, hstable⟩ := hb x l b hbind
    refine ⟨l, b', bs', hbind', hworld', hsub _ hmem, fun hm => hmut' (hmut hm), fun hi => ?_⟩
    obtain ⟨v, hv, hvty⟩ := hval hi
    have hi' : b'.value.isSome = true := hinit (by simp [hv])
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp hi'
    refine ⟨v', hv', fun t hty => ?_⟩
    rw [Flow.afterCall_typeOf] at hty
    split at hty
    · rename_i hxstable
      have hvv : v' = v := Option.some.inj (hv'.symm.trans ((hstable hxstable).trans hv))
      subst v'
      exact ValueHasType.mono hw _ (hvty t hty)
    · simp only [hx, Option.map_some, Option.some.injEq] at hty
      subst t
      exact hs'.binding hbind' hworld' (hsub _ hmem) hv'
  · intro i a hi
    obtain ⟨hi, hp⟩ := List.mem_filter.mp hi
    simp only [Bool.and_eq_true] at hp
    obtain ⟨la, ba, loc, len, w, n, ha, hv, ho, hi, hn⟩ := h.2.1 i a hi
    obtain ⟨ba', ha', hv'⟩ := hb.same_value ha hv hp.1
    obtain ⟨len', w', ho', hg⟩ := hl loc len w ho
    refine ⟨la, ba', loc, len', w', n, ha', hv', ho', ?_, Nat.lt_of_lt_of_le hn hg⟩
    apply hb.idx ?_ hi
    cases i <;> simp_all
  · obtain ⟨v, hv, hty⟩ := h.2.2.2
    exact ⟨v, ht v hv, ValueHasType.mono hw _ hty⟩

/-- Binding assignment changes the target value and preserves the bindings of other names. -/
def AssignmentBindings (x : String) (v : Value) (s s' : State) (env : EnvLoc) : Prop :=
  ∀ y l b, BindingAt s env y l b →
    BindingAt s' env y l (if y == x then { b with value := some v } else b)

/-- Assigning a binding keeps exactly the facts that do not depend on its old value. -/
theorem EnvMatches.assign_frame {W W' : StoreTy} {s s' : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) (hw : W ≼ W') {x : String} {v : Value} {t : Ty}
    (hv : ValueHasType W' v (t.subst σ)) (hb : AssignmentBindings x v s s' env)
    (hl : LengthsGrow s s')
    (hc : ∀ y, Φ.uninit.contains y = true →
      EnvMatches.ClosureMayRead s' env y → EnvMatches.ClosureMayRead s env y)
    (ht : ∀ v, ThisIs s env v → ThisIs s' env v) :
    EnvMatches W' s' env Γ σ (some (Φ.assign x t)) := by
  have other {y l b} (hy : y ≠ x) (hbind : BindingAt s env y l b) : BindingAt s' env y l b := by
    simpa only [show (y == x) = false by simp [hy], Bool.false_eq_true, ↓reduceIte]
      using hb y l b hbind
  refine ⟨?_, ?_, fun y hy hc' => h.2.2.1 y hy (hc y hy hc'), ?_⟩
  · intro y vt hy
    obtain ⟨l, b, bs, hbind, hworld, hmem, hmut, hval⟩ := h.1 y vt hy
    obtain ⟨bs', hworld', hsub⟩ := hw.2 l bs hworld
    by_cases hyx : y = x
    · subst y
      have hb' : BindingAt s' env x l { b with value := some v } := by simpa using hb x l b hbind
      refine ⟨l, { b with value := some v }, bs', hb', hworld', hsub _ hmem, hmut, fun _ => ?_⟩
      refine ⟨v, rfl, fun u hu => ?_⟩
      rw [Flow.assign_typeOf_self] at hu
      cases Option.some.inj hu
      exact hv
    · refine ⟨l, b, bs', other hyx hbind, hworld', hsub _ hmem, hmut, fun hi => ?_⟩
      obtain ⟨u, hu, huty⟩ := hval hi
      refine ⟨u, hu, fun ty hty => ?_⟩
      rw [Flow.assign_typeOf_other Γ Φ x y t hyx] at hty
      exact ValueHasType.mono hw _ (huty ty hty)
  · intro i a hi
    change (i, a) ∈ (Φ.forget [x]).bounds at hi
    obtain ⟨hi, hp⟩ := List.mem_filter.mp hi
    have ha : a ≠ x := by
      have hh := (by simpa only [Bool.and_eq_true] using hp : _ ∧ _).1
      simpa using hh
    obtain ⟨la, ba, loc, len, w, n, hab, habv, ho, hidx, hn⟩ := h.2.1 i a hi
    obtain ⟨len', w', ho', hg⟩ := hl loc len w ho
    refine ⟨la, ba, loc, len', w', n, other ha hab, habv, ho', ?_, Nat.lt_of_lt_of_le hn hg⟩
    cases i with
    | lit _ => exact hidx
    | var y =>
      have hy : y ≠ x := by
        have hh := (by simpa only [Bool.and_eq_true] using hp : _ ∧ _).2
        simpa [Idx.mentions] using hh
      obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
      exact ⟨li, bi, ni, other hy hbi, hvi, hni⟩
  · obtain ⟨u, hu, huty⟩ := h.2.2.2
    exact ⟨u, ht u hu, ValueHasType.mono hw _ huty⟩

end JS.Types
