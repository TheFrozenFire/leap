import JS.Types.Metatheory.Facts

/-!
# Frames

How flow facts survive evaluation: environment structure is preserved (`Preserves`), so
resolution and `this` are stable; the facts that hold anywhere in code with a summary hold
after it, when it changes only the typed bindings its summary allows (`Assigns`).
-/

namespace JS.Types

theorem lookup_map_snd {β : Type} (g : Binding → β) (vs : List (String × Binding)) (x : String) :
    (vs.map fun xb => (xb.1, g xb.2)).lookup x = (vs.lookup x).map g := by
  induction vs with
  | nil => rfl
  | cons xb vs ih =>
    rcases xb with ⟨y, b⟩
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all

/-- Records with the same names and mutability bind the same names, equally mutable. -/
theorem lookup_mutable_eq {vs vs' : List (String × Binding)}
    (h : vs'.map (fun xb => (xb.1, xb.2.mutable)) = vs.map (fun xb => (xb.1, xb.2.mutable)))
    (x : String) : (vs'.lookup x).map (·.mutable) = (vs.lookup x).map (·.mutable) := by
  rw [← lookup_map_snd, ← lookup_map_snd, h]

theorem lookup_isSome_eq {vs vs' : List (String × Binding)}
    (h : vs'.map (fun xb => (xb.1, xb.2.mutable)) = vs.map (fun xb => (xb.1, xb.2.mutable)))
    (x : String) : (vs'.lookup x).isSome = (vs.lookup x).isSome := by
  have := congrArg Option.isSome (lookup_mutable_eq h x)
  simpa using this

theorem Resolves.exists_env {s : State} {env l : EnvLoc} {x : String} (h : Resolves s env x l) :
    ∃ e, s.env? env = some e := by
  cases h with
  | here he => exact ⟨_, he⟩
  | outer he => exact ⟨_, he⟩

theorem Resolves.exists_target {s : State} {env l : EnvLoc} {x : String} (h : Resolves s env x l) :
    ∃ e, s.env? l = some e := by
  induction h with
  | here he => exact ⟨_, he⟩
  | outer _ _ _ _ _ ih => exact ih

theorem ThisIs.exists_env {s : State} {env : EnvLoc} {v : Value} (h : ThisIs s env v) :
    ∃ e, s.env? env = some e := by
  cases h with
  | here he => exact ⟨_, he⟩
  | outer he => exact ⟨_, he⟩
  | global he => exact ⟨_, he⟩

theorem env?_lt {s : State} {l : EnvLoc} {e : EnvRec} (h : s.env? l = some e) : l < s.envs.size := by
  simp only [State.env?] at h
  exact (Array.getElem?_eq_some_iff.1 h).1

theorem env?_of_lt {s : State} {l : EnvLoc} (h : l < s.envs.size) : ∃ e, s.env? l = some e :=
  ⟨s.envs[l], by simp [State.env?, h]⟩

section preserves

variable {W : StoreTy} {s s' : State} (hp : Preserves W s s')
include hp

theorem Preserves.resolves {env l : EnvLoc} {x : String} (h : Resolves s env x l) :
    Resolves s' env x l := by
  induction h with
  | here he hx =>
    obtain ⟨e', he', _, _, _, hvars, _⟩ := hp.envs _ _ he
    exact .here he' (by rw [lookup_isSome_eq hvars]; exact hx)
  | outer he hx hu ho _ ih =>
    obtain ⟨e', he', hout, _, hunm, hvars, _⟩ := hp.envs _ _ he
    refine .outer he' ?_ (by rw [hunm]; exact hu) (by rw [hout]; exact ho) ih
    simp only [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none] at hx ⊢
    rw [lookup_isSome_eq hvars]; exact hx

/-- Resolution in a later state is resolution in the earlier one, for an environment that
existed then, in a state whose environment chains point backwards. -/
theorem Preserves.resolves_back (hs : StoreOK W s) {env l : EnvLoc} {x : String}
    (h : Resolves s' env x l) (he : ∃ e, s.env? env = some e) : Resolves s env x l := by
  induction h with
  | here he' hx =>
    obtain ⟨e, he⟩ := he
    obtain ⟨e'', he'', _, _, _, hvars, _⟩ := hp.envs _ _ he
    cases Option.some.inj (he'.symm.trans he'')
    exact .here he (by rw [← lookup_isSome_eq hvars]; exact hx)
  | outer he' hx hu ho _ ih =>
    obtain ⟨e, he⟩ := he
    obtain ⟨e'', he'', hout, _, hunm, hvars, _⟩ := hp.envs _ _ he
    cases Option.some.inj (he'.symm.trans he'')
    rw [hout] at ho
    have ho' := (hs.cells.envs _ e he).outer _ ho
    refine .outer he ?_ (by rw [← hunm]; exact hu) ho (ih (env?_of_lt (Nat.lt_trans ho' (env?_lt he))))
    simp only [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none] at hx ⊢
    rw [← lookup_isSome_eq hvars]; exact hx

theorem Preserves.binding {env l : EnvLoc} {x : String} {b : Binding} (h : BindingAt s env x l b) :
    ∃ b', BindingAt s' env x l b' ∧ b'.mutable = b.mutable ∧
      (b.value.isSome = true → b'.value.isSome = true) := by
  obtain ⟨hr, e, he, hb⟩ := h
  obtain ⟨e', he', _, _, _, hvars, hinit⟩ := hp.envs _ _ he
  have hm := lookup_mutable_eq hvars x
  rw [hb] at hm
  cases hb' : e'.vars.lookup x with
  | none => rw [hb'] at hm; cases hm
  | some b' =>
    rw [hb'] at hm
    refine ⟨b', ⟨hp.resolves hr, e', he', hb'⟩, Option.some.inj hm, fun hi => ?_⟩
    obtain ⟨b'', hb'', hi'⟩ := hinit x b hb hi
    cases Option.some.inj (hb'.symm.trans hb'')
    exact hi'

theorem Preserves.this {env : EnvLoc} {v : Value} (h : ThisIs s env v) : ThisIs s' env v := by
  induction h with
  | here he ht hv =>
    obtain ⟨e', he', _, hthis, _⟩ := hp.envs _ _ he
    exact .here he' (by rw [hthis]; exact ht) hv
  | outer he ht ho _ ih =>
    obtain ⟨e', he', hout, hthis, _⟩ := hp.envs _ _ he
    exact .outer he' (by rw [hthis]; exact ht) (by rw [hout]; exact ho) ih
  | global he ht ho =>
    obtain ⟨e', he', hout, hthis, _⟩ := hp.envs _ _ he
    exact .global he' (by rw [hthis]; exact ht) (by rw [hout]; exact ho)

end preserves

/-! ## Weakened facts -/

theorem Flow.weaken_typeOf (Γ : Ctx) (Ψ : Flow) (sm : Summary) (inits : List String) (x : String) :
    ((Ψ.weaken Γ sm).forget inits).typeOf Γ x =
      if inits.contains x || sm.assigned.contains x || (sm.calls && !Γ.stable x) then
        (Γ.lookup x).map (·.ty)
      else Ψ.typeOf Γ x := by
  rw [Flow.forget_typeOf]
  by_cases hi : inits.contains x <;> simp only [hi, Bool.true_or, Bool.false_or, ↓reduceIte]
  have hc : ∀ Φ : Flow, (Φ.capture sm.inner).typeOf Γ x = Φ.typeOf Γ x := fun _ => rfl
  simp only [Flow.weaken, hc]
  cases hcalls : sm.calls
  · simp only [Bool.false_eq_true, ↓reduceIte, Flow.forget_typeOf, Bool.false_and, Bool.or_false]
  · simp only [↓reduceIte, Flow.afterCall_typeOf, Flow.forget_typeOf, Bool.true_and]
    by_cases ha : sm.assigned.contains x <;> by_cases hst : Γ.stable x <;> simp_all

theorem Flow.weaken_bounds {Γ : Ctx} {Ψ : Flow} {sm : Summary} {inits : List String} {i : Idx}
    {a : String} (h : (i, a) ∈ ((Ψ.weaken Γ sm).forget inits).bounds) :
    (i, a) ∈ Ψ.bounds ∧ (a ∉ sm.assigned ∧ a ∉ inits) ∧
      (∀ y, i = .var y → y ∉ sm.assigned ∧ y ∉ inits) ∧
      (sm.calls = true → Γ.stable a = true ∧ ∀ y, i = .var y → Γ.stable y = true) := by
  simp only [Flow.forget, Flow.weaken, Flow.capture] at h
  obtain ⟨h, hpi⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hpi
  have hai : a ∉ inits := by simpa using hpi.1
  have hii : ∀ y, i = .var y → y ∉ inits := fun y hy => by subst hy; simpa [Idx.mentions] using hpi.2 y
  cases hc : sm.calls <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨h, hp⟩ := List.mem_filter.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hp
    refine ⟨h, ⟨by simpa using hp.1, hai⟩, fun y hy => ⟨?_, hii y hy⟩, fun h => by cases h⟩
    subst hy
    simpa [Idx.mentions] using hp.2 y
  · simp only [Flow.afterCall] at h
    obtain ⟨h, hst⟩ := List.mem_filter.mp h
    obtain ⟨h, hp⟩ := List.mem_filter.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hp
    simp only [Bool.and_eq_true] at hst
    refine ⟨h, ⟨by simpa using hp.1, hai⟩, fun y hy => ⟨?_, hii y hy⟩, fun _ => ⟨hst.1, fun y hy => ?_⟩⟩
    · subst hy
      simpa [Idx.mentions] using hp.2 y
    · subst hy
      simpa using hst.2

theorem Flow.weaken_types {Γ : Ctx} {Ψ : Flow} {sm : Summary} {inits : List String} {x : String}
    {t : Ty} (h : (x, t) ∈ ((Ψ.weaken Γ sm).forget inits).types) : (x, t) ∈ Ψ.types := by
  simp only [Flow.forget, Flow.weaken, Flow.capture] at h
  obtain ⟨h, _⟩ := List.mem_filter.mp h
  cases hc : sm.calls <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · exact (List.mem_filter.mp h).1
  · simp only [Flow.afterCall] at h
    exact (List.mem_filter.mp (List.mem_filter.mp h).1).1

/-- A typed binding of the context, unchanged or excused by `Assigns`. -/
theorem Assigns.binding {W : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} (ha : Assigns W s s' env sm inits) (hp : Preserves W s s')
    {x : String} {l : EnvLoc} {b : Binding} {bs : List (String × Ty)} {t : Ty}
    (hb : BindingAt s env x l b) (hw : W.envs l = some bs) (hm : (x, t) ∈ bs)
    (hkeep : x ∉ sm.assigned) (hinit : x ∉ inits) (hshared : sm.calls = true → x ∉ W.shared l) :
    BindingAt s' env x l b := by
  obtain ⟨hr, e, he, hxb⟩ := hb
  obtain ⟨e', he', _⟩ := hp.envs _ _ he
  refine ⟨hp.resolves hr, e', he', ?_⟩
  rcases ha l bs x t e e' hw hm he he' with h | ⟨h, _⟩ | ⟨hc, h⟩ | ⟨h, _⟩
  · rw [h, hxb]
  · exact absurd h hkeep
  · exact absurd h (hshared hc)
  · exact absurd h hinit

/-- The facts that hold anywhere in code with summary `sm` hold after it, when it changes only
the typed bindings `Assigns` allows, and the later store typing types no older records. -/
theorem FlowOK.frame {W W' : StoreTy} {s s' : State} {env : EnvLoc} {Γ : Ctx} {σ} {Ψ : Flow}
    {sm : Summary} {inits : List String} (h : FlowOK W s env Γ σ Ψ) (hs : StoreOK W s)
    (hw : W ≼ W') (hs' : StoreOK W' s') (hp : Preserves W s s')
    (ha : Assigns W s s' env sm inits)
    (hnew : ∀ l bs, W'.envs l = some bs → W.envs l = none → s.envs.size ≤ l) :
    FlowOK W' s' env Γ σ ((Ψ.weaken Γ sm).forget inits) := by
  refine ⟨fun x vt hx => ?_, fun y l bs t hr hwl hm => ?_, fun x t hx => h.types x t (Flow.weaken_types hx),
    fun i a hi => ?_, ?_⟩
  · obtain ⟨l, b, bs, hb, hwl, hm, hmut, hval, hst, hsh⟩ := h.vars x vt hx
    obtain ⟨b', hb', hmut', _⟩ := hp.binding hb
    obtain ⟨hwl', hsh'⟩ := hw.2 l bs hwl
    refine ⟨l, b', bs, hb', hwl', hm, fun hm => hmut' ▸ hmut hm, fun v hv t ht => ?_,
      fun hs => hsh' ▸ hst hs, fun hm hc => hsh' ▸ hsh hm hc⟩
    rw [Flow.weaken_typeOf] at ht
    split at ht
    · simp only [hx, Option.map_some, Option.some.injEq] at ht
      subst t
      exact hs'.binding hb' hwl' hm hv
    · rename_i hkeep
      simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, Bool.not_eq_true',
        not_or, not_and, Bool.not_eq_false] at hkeep
      obtain ⟨⟨hi, hasg⟩, hcl⟩ := hkeep
      have hb'' := ha.binding hp hb hwl hm hasg hi (fun hc => hst (by simpa using hcl hc))
      obtain ⟨-, rfl⟩ := hb'.unique hb''
      exact ValueHasType.mono hw _ (hval v hv t ht)
  · have hr0 := hp.resolves_back hs hr (h.this.elim fun _ hv => hv.1.exists_env)
    cases hwl0 : W.envs l with
    | some bs0 =>
      have := (hw.2 l bs0 hwl0).1
      rw [hwl] at this
      exact h.scope y l bs0 t hr0 hwl0 (Option.some.inj this ▸ hm)
    | none =>
      have hge := hnew l bs hwl hwl0
      obtain ⟨e, he⟩ := hr0.exists_target
      exact absurd (env?_lt he) (Nat.not_lt.mpr hge)
  · obtain ⟨hin, ⟨hasg, hainit⟩, hiasg, hcalls⟩ := Flow.weaken_bounds hi
    obtain ⟨hga, hgi, la, ba, loc, len, w, n, hba, hbv, ho, hidx, hn⟩ := h.bounds i a hin
    refine ⟨hga, hgi, ?_⟩
    have keep {y : String} {l : EnvLoc} {b : Binding} (hy : (Γ.lookup y).isSome = true)
        (hyasg : y ∉ sm.assigned) (hyinit : y ∉ inits) (hyst : sm.calls = true → Γ.stable y = true)
        (hyb : BindingAt s env y l b) : BindingAt s' env y l b := by
      obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp hy
      obtain ⟨l', b', bs, hb', hwl, hm, _, _, hst, _⟩ := h.vars y vt hvt
      obtain ⟨rfl, rfl⟩ := hyb.unique hb'
      exact ha.binding hp hyb hwl hm hyasg hyinit (fun hc => hst (hyst hc))
    obtain ⟨len', w', ho', hle⟩ := hp.lengths loc len w ho
    refine ⟨la, ba, loc, len', w', n, keep hga hasg hainit (fun hc => (hcalls hc).1) hba, hbv, ho',
      ?_, Nat.lt_of_lt_of_le hn hle⟩
    cases i with
    | lit _ => exact hidx
    | var y =>
      obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
      exact ⟨li, bi, ni, keep (hgi y rfl) (hiasg y rfl).1 (hiasg y rfl).2
        (fun hc => (hcalls hc).2 y rfl) hbi, hvi, hni⟩
  · obtain ⟨v, hv, hty⟩ := h.this
    exact ⟨v, hp.this hv, ValueHasType.mono hw _ hty⟩

end JS.Types
