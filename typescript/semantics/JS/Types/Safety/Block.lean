import JS.Types.Safety.Decls

/-!
# Blocks

A block's statements run in a new environment record whose bindings are the block's `let` and
`const` names, uninitialized: the store typing gains the record with the declared types, the
facts of the enclosing scope hold in it for the extended context, and the facts after the
block, without its names, hold in the enclosing environment.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- The bindings `instantiateLexical` declares for names. -/
def declared (names : List (String × Bool)) : List (String × Binding) :=
  names.map fun xm => (xm.1, { value := none, mutable := xm.2 })

theorem setIfInBounds_self {α : Type} (a : Array α) (i : Nat) (h : i < a.size) :
    a.setIfInBounds i a[i] = a := by
  apply Array.ext
  · simp
  · intro j h₁ h₂
    rw [Array.getElem_setIfInBounds h₂]
    split
    · rename_i he; subst he; rfl
    · rfl

theorem run_declare_loop {l : EnvLoc} :
    ∀ (names : List (String × Bool)) (s : State) (r : EnvRec), s.env? l = some r →
    (∀ p ∈ names, r.vars.lookup p.1 = none) → (names.map (·.1)).Nodup →
    run (forIn names PUnit.unit fun x _ => do
        declare l x.1 x.2 none
        pure (ForInStep.yield PUnit.unit)) s =
      (.ok PUnit.unit, { s with envs := s.envs.set! l { r with vars := r.vars ++ declared names } })
  | [], s, r, hr, _, _ => by
    simp only [List.forIn_nil, run_pure, declared, List.map_nil, List.append_nil]
    have hlt := Logic.lt_of_env? hr
    have hr' : s.envs[l] = r := by
      simp only [State.env?, Array.getElem?_eq_getElem hlt] at hr
      exact Option.some.inj hr
    have : ({ r with } : EnvRec) = s.envs[l] := by rw [hr']
    rw [this, Array.set!_eq_setIfInBounds, setIfInBounds_self _ _ hlt]
  | (x, m) :: names, s, r, hr, hnew, hnd => by
    rw [List.forIn_cons, run_bind, run_bind, Logic.run_declare hr (hnew (x, m) (by simp))]
    simp only [run_pure]
    have hlt := Logic.lt_of_env? hr
    have hr₁ : ({ s with envs := s.envs.set! l { r with vars := r.vars ++ [(x, { value := none, mutable := m })] } } : State).env? l =
        some { r with vars := r.vars ++ [(x, { value := none, mutable := m })] } := by
      simp [hlt]
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [run_declare_loop names _ _ hr₁ ?_ hnd.2]
    · simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds, declared, List.map_cons,
        List.append_assoc, List.singleton_append]
    · intro p hp
      simp only [List.lookup_append, List.lookup_cons, List.lookup_nil]
      rw [hnew p (by simp [hp])]
      have : (p.1 == x) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro he
        exact hnd.1 (List.mem_map.mpr ⟨p, hp, he⟩)
      simp [this]

/-- The store typing with a record typed. -/
def StoreTy.withEnv (W : StoreTy) (l : EnvLoc) (bs : List (String × Ty)) (sh : List String) : StoreTy :=
  { W with envs := fun l' => if l' = l then some bs else W.envs l',
           shared := fun l' => if l' = l then sh else W.shared l' }

section push

variable {W : StoreTy} {s : State} {r : EnvRec}

/-- The state with a new environment record. -/
abbrev _root_.JS.State.pushEnv (s : State) (r : EnvRec) : State := { s with envs := s.envs.push r }

theorem StoreOK.envs_none (hs : StoreOK W s) : W.envs s.envs.size = none := by
  cases h : W.envs s.envs.size with
  | none => rfl
  | some bs =>
    obtain ⟨_, e, he, _⟩ := hs.envs _ bs h
    exact absurd (Logic.lt_of_env? he) (Nat.lt_irrefl _)

theorem StoreOK.withEnv_ext (hs : StoreOK W s) (bs : List (String × Ty)) (sh : List String) :
    W ≼ W.withEnv s.envs.size bs sh := by
  refine ⟨fun l d h => h, fun l bs' h => ?_⟩
  have hne : l ≠ s.envs.size := by rintro rfl; rw [hs.envs_none] at h; cases h
  simp [StoreTy.withEnv, hne, h]

theorem pushEnv_env?_old {l : EnvLoc} (hl : l < s.envs.size) : (s.pushEnv r).env? l = s.env? l := by
  simp [State.pushEnv, Logic.env?_pushEnv, Nat.ne_of_lt hl]

theorem pushEnv_env?_new : (s.pushEnv r).env? s.envs.size = some r := by
  simp [State.pushEnv, Logic.env?_pushEnv]

theorem Preserves.pushEnv : Preserves W s (s.pushEnv r) where
  objs_size := Nat.le_refl _
  envs_size := by simp
  envs := fun l e he => ⟨e, by rw [pushEnv_env?_old (Logic.lt_of_env? he)]; exact he, rfl, rfl, rfl,
    fun _ => rfl, fun _ b hb hi => ⟨b, hb, hi⟩⟩
  objs := fun _ _ h => .inr h
  lengths := fun _ len w h => ⟨len, w, h, Nat.le_refl _⟩
  intrinsics := rfl
  globalEnv := rfl

theorem Assigns.pushEnv (env : EnvLoc) (sm : Summary) (inits : List String) :
    Assigns W s (s.pushEnv r) env sm inits := by
  intro l bs x t e e' _ _ he he'
  rw [pushEnv_env?_old (Logic.lt_of_env? he), he] at he'
  cases he'
  exact .inl rfl

/-- Flow facts depend only on the current types and the bounds. -/
theorem FlowOK.congr {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ Ψ : Flow}
    (h : FlowOK W s env Γ σ Φ) (ht : Ψ.types = Φ.types) (hb : Ψ.bounds = Φ.bounds) :
    FlowOK W s env Γ σ Ψ := by
  have hty : ∀ x, Ψ.typeOf Γ x = Φ.typeOf Γ x := fun x => by simp [Flow.typeOf, ht]
  refine ⟨fun x vt hx => ?_, h.scope, fun x t hx => h.types x t (ht ▸ hx),
    fun i a hi => h.bounds i a (hb ▸ hi), h.this⟩
  obtain ⟨l, b, bs, hb', hw, hm, hmut, hval, hst, hsh⟩ := h.vars x vt hx
  exact ⟨l, b, bs, hb', hw, hm, hmut, fun v hv t ht' => hval v hv t (hty x ▸ ht'), hst, hsh⟩

theorem Flow.weaken_empty_types (Γ : Ctx) (Φ : Flow) : ((Φ.weaken Γ {}).forget []).types = Φ.types := by
  simp only [Flow.forget, Flow.weaken, Flow.capture, List.contains_nil, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  simp

theorem Flow.weaken_empty_bounds (Γ : Ctx) (Φ : Flow) : ((Φ.weaken Γ {}).forget []).bounds = Φ.bounds := by
  simp only [Flow.forget, Flow.weaken, Flow.capture, List.contains_nil, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, List.any_nil, Bool.and_self]
  simp

theorem BindingAt.pushEnv {env l : EnvLoc} {x : String} {b : Binding} (h : BindingAt s env x l b) :
    BindingAt (s.pushEnv r) env x l b := by
  obtain ⟨hr, e, he, hb⟩ := h
  exact ⟨(Preserves.pushEnv (W := ⟨fun _ => none, fun _ => none, fun _ => []⟩)).resolves hr, e, by
    rw [pushEnv_env?_old (Logic.lt_of_env? he)]; exact he, hb⟩

theorem withEnv_old {l : EnvLoc} {bs : List (String × Ty)} {sh : List String} (hl : l < s.envs.size) :
    (W.withEnv s.envs.size bs sh).envs l = W.envs l ∧ (W.withEnv s.envs.size bs sh).shared l = W.shared l := by
  simp [StoreTy.withEnv, Nat.ne_of_lt hl]

theorem FlowOK.pushEnv {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow} {bs : List (String × Ty)}
    {sh : List String} (hs : StoreOK W s) (h : FlowOK W s env Γ σ Φ) :
    FlowOK (W.withEnv s.envs.size bs sh) (s.pushEnv r) env Γ σ Φ := by
  have hw := hs.withEnv_ext (s := s) bs sh
  refine ⟨fun x vt hx => ?_, fun y l bs' t hr hwl hm => ?_, h.types, fun i a hi => ?_, ?_⟩
  · obtain ⟨l, b, bs, hb, hwl, hm, hmut, hval, hst, hsh⟩ := h.vars x vt hx
    obtain ⟨hwl', hsh'⟩ := hw.2 l bs hwl
    exact ⟨l, b, bs, hb.pushEnv, hwl', hm, hmut, fun v hv t ht => ValueHasType.mono hw _ (hval v hv t ht),
      fun hs => hsh' ▸ hst hs, fun hm hc => hsh' ▸ hsh hm hc⟩
  · have hr0 := (Preserves.pushEnv (W := W) (r := r)).resolves_back hs hr (h.this.elim fun _ hv => hv.1.exists_env)
    obtain ⟨e, he⟩ := hr0.exists_target
    rw [(withEnv_old (Logic.lt_of_env? he)).1] at hwl
    exact h.scope y l bs' t hr0 hwl hm
  · obtain ⟨ha, hgi, la, ba, loc, len, w, n, hba, hbv, ho, hidx, hn⟩ := h.bounds i a hi
    refine ⟨ha, hgi, la, ba, loc, len, w, n, hba.pushEnv, hbv, ho, ?_, hn⟩
    cases i with
    | lit _ => exact hidx
    | var y =>
      obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
      exact ⟨li, bi, ni, hbi.pushEnv, hvi, hni⟩
  · obtain ⟨v, hv, hty⟩ := h.this
    exact ⟨v, (Preserves.pushEnv (W := W)).this hv, ValueHasType.mono hw _ hty⟩

theorem ObjOK.pushEnv {o : Obj} {d : ObjTy} {bs : List (String × Ty)} {sh : List String}
    (hs : StoreOK W s) (h : ObjOK W s o d) :
    ObjOK (W.withEnv s.envs.size bs sh) (s.pushEnv r) o d := by
  have hw := hs.withEnv_ext (s := s) bs sh
  have hg : ∀ {name p}, PrototypeLacks s name p → PrototypeLacks (s.pushEnv r) name p := by
    intro name p h
    induction h with
    | root => exact .root
    | step ho hown hu _ ih => exact .step ho hown hu ih
  cases d with
  | record fs =>
    refine ⟨h.1, h.2.1, fun n m t hm => ?_⟩
    have := h.2.2 n m t hm
    revert this
    split
    · exact fun h => ⟨ValueHasType.mono hw _ h.1, h.2⟩
    · exact id
    · exact fun h => ⟨h.1, h.2.1, hg h.2.2⟩
  | array t =>
    obtain ⟨⟨len, hk, hlen, hel⟩, hp, hext, hunm, hprops⟩ := h
    refine ⟨⟨len, hk, hlen, fun i hi => ?_⟩, hp, hext, hunm, fun k p hkp => ?_⟩
    · obtain ⟨v, hv, hty⟩ := hel i hi
      exact ⟨v, hv, ValueHasType.mono hw _ hty⟩
    · obtain ⟨hk', v, w, e, c, rfl, hty⟩ := hprops k p hkp
      exact ⟨hk', v, w, e, c, rfl, ValueHasType.mono hw _ hty⟩
  | tuple ts =>
    obtain ⟨⟨hk, hlen, hel⟩, hp, hext, hunm, hprops⟩ := h
    refine ⟨⟨hk, hlen, fun i hi => ?_⟩, hp, hext, hunm, fun k p hkp => ?_⟩
    · obtain ⟨v, hv, hty⟩ := hel i hi
      exact ⟨v, hv, ValueHasType.mono hw _ hty⟩
    · obtain ⟨hk', v, w, e, c, rfl, hty⟩ := hprops k p hkp
      exact ⟨hk', v, w, e, c, rfl, ValueHasType.mono hw _ hty⟩
  | function F =>
    refine ⟨h.1, ?_⟩
    have := h.2
    revert this
    split
    · intro ⟨f, Γc, F₀, σ, hc, hk, hf, hF, hσ, henv, hsh⟩
      have henv' : FlowOK W s _ Γc σ (entryFlow []) := henv
      refine ⟨f, Γc, F₀, σ, hc, hk, hf, hF, hσ, henv'.pushEnv hs, fun y hy l bs' t hr hwl hm => ?_⟩
      have hr0 := (Preserves.pushEnv (W := W) (r := r)).resolves_back hs hr
        (henv'.this.elim fun _ hv => hv.1.exists_env)
      obtain ⟨e, he⟩ := hr0.exists_target
      have := withEnv_old (W := W) (bs := bs) (sh := sh) (Logic.lt_of_env? he)
      rw [this.1] at hwl
      rw [this.2]
      exact hsh y hy l bs' t hr0 hwl hm
    · exact id
  | builtin => exact h

theorem StoreOK.pushEnv {bs : List (String × Ty)} {sh : List String} (hs : StoreOK W s)
    (hnd : (bs.map (·.1)).Nodup)
    (hb : ∀ x t, (x, t) ∈ bs → ∃ b, r.vars.lookup x = some b ∧ b.value = none)
    (hwf : Logic.EnvWF s s.envs.size r) :
    StoreOK (W.withEnv s.envs.size bs sh) (s.pushEnv r) := by
  have hw := hs.withEnv_ext (s := s) bs sh
  refine ⟨fun l d hd => ?_, fun l bs' hw' => ?_, hs.cells.pushEnv hwf⟩
  · obtain ⟨o, ho, hok⟩ := hs.objs l d hd
    exact ⟨o, ho, hok.pushEnv hs⟩
  · simp only [StoreTy.withEnv] at hw'
    split at hw'
    · rename_i hl
      subst hl
      cases hw'
      refine ⟨hnd, r, pushEnv_env?_new, fun x t hm => ?_⟩
      obtain ⟨b, hbx, hv⟩ := hb x t hm
      exact ⟨b, hbx, fun v h => by rw [hv] at h; cases h⟩
    · obtain ⟨hnd', e, he, hvars⟩ := hs.envs l bs' hw'
      refine ⟨hnd', e, by rw [pushEnv_env?_old (Logic.lt_of_env? he)]; exact he, fun x t hm => ?_⟩
      obtain ⟨b, hbx, hv⟩ := hvars x t hm
      exact ⟨b, hbx, fun v h => ValueHasType.mono hw _ (hv v h)⟩

end push

end JS.Types
