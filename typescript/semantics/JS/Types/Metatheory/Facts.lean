import JS.Types.Metatheory.Unions
import JS.Types.Metatheory.World

namespace JS.Types

theorem lookup_filter_key (p : String → Bool) (xs : List (String × α)) (x : String) :
    (xs.filter fun e => p e.1).lookup x = if p x then xs.lookup x else none := by
  induction xs with
  | nil => cases p x <;> rfl
  | cons e xs ih =>
    rcases e with ⟨y, v⟩
    by_cases he : x = y
    · subst y
      cases hx : p x <;>
        simp only [List.filter_cons, List.lookup_cons, hx, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> assumption
    · cases hp : p y <;> cases hx : p x <;>
        simp only [List.filter_cons, List.lookup_cons, hp, hx,
          show (x == y) = false by simp [he], Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;>
          assumption

theorem Flow.typeOf_filter (Γ : Ctx) (Φ : Flow) (p : String → Bool) (x : String) :
    ({ Φ with types := Φ.types.filter fun e => p e.1 } : Flow).typeOf Γ x =
      if p x then Φ.typeOf Γ x else (Γ.lookup x).map (·.ty) := by
  simp only [Flow.typeOf, lookup_filter_key]
  cases p x <;> simp

theorem Flow.forget_typeOf (Γ : Ctx) (Φ : Flow) (xs : List String) (x : String) :
    (Φ.forget xs).typeOf Γ x =
      if xs.contains x then (Γ.lookup x).map (·.ty) else Φ.typeOf Γ x := by
  unfold Flow.typeOf Flow.forget
  dsimp only
  rw [lookup_filter_key (fun y => !xs.contains y) Φ.types x]
  cases xs.contains x <;> rfl

theorem Flow.afterCall_typeOf (Γ : Ctx) (Φ : Flow) (x : String) :
    (Φ.afterCall Γ).typeOf Γ x =
      if Γ.stable x then Φ.typeOf Γ x else (Γ.lookup x).map (·.ty) :=
  Flow.typeOf_filter Γ Φ (Γ.stable ·) x

theorem Flow.assign_typeOf_self (Γ : Ctx) (Φ : Flow) (x : String) (t : Ty) :
    (Φ.assign x t).typeOf Γ x = some t := by
  simp [Flow.assign, Flow.typeOf]

theorem Flow.assign_typeOf_other (Γ : Ctx) (Φ : Flow) (x y : String) (t : Ty) (h : y ≠ x) :
    (Φ.assign x t).typeOf Γ y = Φ.typeOf Γ y := by
  simp only [Flow.assign, Flow.typeOf, List.lookup_cons]
  simp only [show (y == x) = false by simp [h]]
  change (Φ.forget [x]).typeOf Γ y = _
  simp only [Flow.forget_typeOf, List.contains_cons, List.contains_nil,
    show (y == x) = false by simp [h], Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem Resolves.unique {s : State} {env l l' : EnvLoc} {x : String}
    (h : Resolves s env x l) (h' : Resolves s env x l') : l = l' := by
  induction h with
  | here he hx =>
    cases h' with
    | here => rfl
    | outer he' hx' =>
      have ee := Option.some.inj (he.symm.trans he')
      cases ee
      have hf := Option.isSome_eq_false_iff.mpr hx'
      rw [hx] at hf
      contradiction
  | outer he hx hu ho hr ih =>
    cases h' with
    | here he' hx' =>
      have ee := Option.some.inj (he.symm.trans he')
      cases ee
      have hf := Option.isSome_eq_false_iff.mpr hx
      rw [hx'] at hf
      contradiction
    | outer he' hx' hu' ho' hr' =>
      have ee := Option.some.inj (he.symm.trans he')
      subst ee
      have oo := Option.some.inj (ho.symm.trans ho')
      subst oo
      exact ih hr'

theorem BindingAt.unique {s : State} {env l l' : EnvLoc} {x : String} {b b' : Binding}
    (h : BindingAt s env x l b) (h' : BindingAt s env x l' b') : l = l' ∧ b = b' := by
  have hl := h.1.unique h'.1
  subst l'
  obtain ⟨e, he, hb⟩ := h.2
  obtain ⟨e', he', hb'⟩ := h'.2
  have hh := Option.some.inj (he.symm.trans he')
  subst e'
  exact ⟨rfl, Option.some.inj (hb.symm.trans hb')⟩

theorem StoreOK.binding {W : StoreTy} {s : State} (hs : StoreOK W s)
    {env l : EnvLoc} {x : String} {b : Binding} {bs : List (String × Ty)} {t : Ty} {v : Value}
    (hb : BindingAt s env x l b) (hw : W.envs l = some bs) (ht : (x, t) ∈ bs)
    (hv : b.value = some v) : ValueHasType W v t := by
  obtain ⟨_, e, he, hvars⟩ := hs.envs l bs hw
  obtain ⟨e', he', hx⟩ := hb.2
  have hh := Option.some.inj (he.symm.trans he')
  subst e'
  obtain ⟨b', hb', htyped⟩ := hvars x t ht
  have hh := Option.some.inj (hx.symm.trans hb')
  subst b'
  exact htyped v hv

/-- A current type gives an initialized binding's value its type under the context
substitution. -/
theorem EnvMatches.current_value {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {x : String} {vt : VarTy} {t : Ty}
    {l : EnvLoc} {b : Binding} {v : Value} (hx : Γ.lookup x = some vt)
    (ht : Φ.typeOf Γ x = some t) (hb : BindingAt s env x l b) (hv : b.value = some v) :
    ValueHasType W v (t.subst σ) := by
  have h : FlowOK W s env Γ σ Φ := h
  obtain ⟨l', b', bs, hb', _, _, _, hval, _⟩ := h.vars x vt hx
  have hh := (hb.unique hb').2
  subst b'
  exact hval v hv t ht

/-- Flow facts with other current types and fewer bounds hold when the current types hold. -/
theorem FlowOK.retype {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ Ψ : Flow}
    (h : FlowOK W s env Γ σ Φ) (hbounds : ∀ i a, (i, a) ∈ Ψ.bounds → (i, a) ∈ Φ.bounds)
    (hfacts : ∀ x t, (x, t) ∈ Ψ.types → (Γ.lookup x).isSome = true)
    (htypes : ∀ x vt l b v t, Γ.lookup x = some vt → BindingAt s env x l b → b.value = some v →
      Ψ.typeOf Γ x = some t → ValueHasType W v (t.subst σ)) :
    FlowOK W s env Γ σ Ψ := by
  refine ⟨fun x vt hx => ?_, h.scope, hfacts, fun i a hi => h.bounds i a (hbounds i a hi), h.this⟩
  obtain ⟨l, b, bs, hb, hw, hm, hmut, _, hst, hsh⟩ := h.vars x vt hx
  exact ⟨l, b, bs, hb, hw, hm, hmut, fun v hv t ht => htypes x vt l b v t hx hb hv ht, hst, hsh⟩

/-- Removing current types restores the declared storage types. -/
theorem EnvMatches.forget {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) (hs : StoreOK W s) (xs : List String) :
    EnvMatches W s env Γ σ (some (Φ.forget xs)) := by
  have h' : FlowOK W s env Γ σ Φ := h
  refine h'.retype (fun i a hi => (List.mem_filter.mp hi).1)
    (fun x t hx => h'.types x t (List.mem_filter.mp hx).1) ?_
  intro x vt l b v t hx hb hv ht
  rw [Flow.forget_typeOf] at ht
  split at ht
  · simp only [hx, Option.map_some, Option.some.injEq] at ht
    subst t
    obtain ⟨l', b', bs, hb', hw, hm, _⟩ := h'.vars x vt hx
    obtain ⟨rfl, rfl⟩ := hb.unique hb'
    exact hs.binding hb hw hm hv
  · exact h.current_value hx ht hb hv

/-- Dropping unstable current types restores their declared storage types. -/
theorem EnvMatches.afterCall {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) (hs : StoreOK W s) :
    EnvMatches W s env Γ σ (some (Φ.afterCall Γ)) := by
  have h' : FlowOK W s env Γ σ Φ := h
  refine h'.retype (fun i a hi => (List.mem_filter.mp hi).1)
    (fun x t hx => h'.types x t (List.mem_filter.mp hx).1) ?_
  intro x vt l b v t hx hb hv ht
  rw [Flow.afterCall_typeOf] at ht
  split at ht
  · exact h.current_value hx ht hb hv
  · simp only [hx, Option.map_some, Option.some.injEq] at ht
    subst t
    obtain ⟨l', b', bs, hb', hw, hm, _⟩ := h'.vars x vt hx
    obtain ⟨rfl, rfl⟩ := hb.unique hb'
    exact hs.binding hb hw hm hv

theorem Flow.refined_typeOf_self (Γ : Ctx) (Φ : Flow) (x : String) (t : Ty) :
    ({ Φ with types := (x, t) :: Φ.types.filter (·.1 != x) } : Flow).typeOf Γ x = some t := by
  simp [Flow.typeOf]

theorem Flow.refined_typeOf_other (Γ : Ctx) (Φ : Flow) (x y : String) (t : Ty) (h : y ≠ x) :
    ({ Φ with types := (x, t) :: Φ.types.filter (·.1 != x) } : Flow).typeOf Γ y =
      Φ.typeOf Γ y := by
  unfold Flow.typeOf
  dsimp only
  rw [List.lookup_cons, lookup_filter_key (fun z => z != x) Φ.types y]
  simp [show (y == x) = false by simp [h], h]

theorem EnvMatches.refine {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {x : String} {t : Ty} (hx : (Γ.lookup x).isSome = true)
    (hne : t.members.isEmpty = false)
    (hv : ∀ l b v, BindingAt s env x l b → b.value = some v → ValueHasType W v (t.subst σ)) :
    EnvMatches W s env Γ σ (Φ.refine x t) := by
  rw [Flow.refine]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have h' : FlowOK W s env Γ σ Φ := h
  refine h'.retype (fun i a hi => hi) ?_ ?_
  · intro y u hy
    rcases List.mem_cons.mp hy with he | hy
    · cases he; exact hx
    · exact h'.types y u (List.mem_filter.mp hy).1
  intro y vt l b v u hy hb hbv hu
  by_cases he : y = x
  · subst y
    rw [Flow.refined_typeOf_self] at hu
    cases Option.some.inj hu
    exact hv l b v hb hbv
  · rw [Flow.refined_typeOf_other Γ Φ x y t he] at hu
    exact h.current_value hy hu hb hbv

theorem EnvMatches.refine_value {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {x : String} {t : Ty} (hx : (Γ.lookup x).isSome = true)
    {l : EnvLoc} {b : Binding} {v : Value} (hb : BindingAt s env x l b) (hv : b.value = some v)
    (hne : t.members.isEmpty = false) (ht : ValueHasType W v (t.subst σ)) :
    EnvMatches W s env Γ σ (Φ.refine x t) := by
  apply h.refine hx hne
  intro l' b' v' hb' hv'
  have hbb := (hb.unique hb').2
  subst b'
  have hvv := Option.some.inj (hv.symm.trans hv')
  subst v'
  exact ht

theorem EnvMatches.addBound {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {i : Idx} {a : String}
    (ha : (Γ.lookup a).isSome = true) (hi : ∀ y, i = .var y → (Γ.lookup y).isSome = true)
    (hb : BoundHolds s env i a) : EnvMatches W s env Γ σ (some (Φ.addBound i a)) := by
  have h : FlowOK W s env Γ σ Φ := h
  refine ⟨h.vars, h.scope, h.types, ?_, h.this⟩
  intro j b hj
  rcases List.mem_cons.mp hj with he | hj
  · cases he; exact ⟨ha, hi, hb⟩
  · exact h.bounds j b hj

end JS.Types
