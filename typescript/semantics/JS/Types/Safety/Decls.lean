import JS.Types.Safety.Stmt
import JS.Types.Safety.Destructure

/-!
# Initializing declared names

The names a declaration binds are declared in their record by the scope, and initializing one
with a value of a subtype of its declared type makes the value's type its current type. Array
patterns iterate their sources with the iterator records these facts are about.
-/

namespace JS.Types

/-- The names are bound in the record `env` itself and initialized. -/
def InitIn (s : State) (env : EnvLoc) (xs : List String) : Prop :=
  ∃ e, s.env? env = some e ∧ ∀ x ∈ xs, ∃ b, e.vars.lookup x = some b ∧ b.value.isSome = true

theorem InitIn.preserve {W : StoreTy} {s s' : State} {env : EnvLoc} {xs : List String} (h : InitIn s env xs)
    (hp : Preserves W s s') : InitIn s' env xs := by
  obtain ⟨e, he, hx⟩ := h
  obtain ⟨e', he', _, _, _, _, hinit⟩ := hp.envs env e he
  refine ⟨e', he', fun x hxs => ?_⟩
  obtain ⟨b, hb, hv⟩ := hx x hxs
  exact hinit x b hb hv

theorem InitIn.append {s : State} {env : EnvLoc} {xs ys : List String} (h₁ : InitIn s env xs)
    (h₂ : InitIn s env ys) : InitIn s env (xs ++ ys) := by
  obtain ⟨e, he, hx⟩ := h₁
  obtain ⟨e', he', hy⟩ := h₂
  rw [he] at he'
  cases he'
  exact ⟨e, he, fun x hm => (List.mem_append.mp hm).elim (hx x) (hy x)⟩

theorem InitIn.nil {s : State} {env : EnvLoc} (h : ∃ e, s.env? env = some e) : InitIn s env [] := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he, fun _ h => by cases h⟩

/-- The names are declared in the record `env` itself. -/
def DeclaredIn (s : State) (env : EnvLoc) (xs : List String) : Prop :=
  ∃ e, s.env? env = some e ∧ ∀ x ∈ xs, (e.vars.lookup x).isSome = true

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw writeBinding)

section

variable {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}

/-- The names are bound in `env`'s record, which `x` then resolves to. -/
theorem DeclaredIn.resolves {xs : List String} {x : String} (h : DeclaredIn s env xs)
    (hx : x ∈ xs) : Resolves s env x env := by
  obtain ⟨e, he, hd⟩ := h
  exact .here he (hd x hx)

theorem DeclaredIn.preserve {W : StoreTy} {s' : State} {xs : List String} (h : DeclaredIn s env xs)
    (hp : Preserves W s s') : DeclaredIn s' env xs := by
  obtain ⟨e, he, hd⟩ := h
  obtain ⟨e', he', _, _, _, hv, _⟩ := hp.envs env e he
  exact ⟨e', he', fun x hx => by rw [lookup_isSome_eq hv]; exact hd x hx⟩

theorem DeclaredIn.sub {xs ys : List String} (h : DeclaredIn s env xs) (hs : ∀ y ∈ ys, y ∈ xs) :
    DeclaredIn s env ys := by
  obtain ⟨e, he, hd⟩ := h
  exact ⟨e, he, fun y hy => hd y (hs y hy)⟩

/-- Initializing a declared name with a value of a subtype of its declared type. -/
theorem initializeBinding_out {x : String} {vt : VarTy} {v : Value} {τ : Ty}
    (ht : Typed W s env Γ σ Φ) (hx : Γ.lookup x = some vt) (hdecl : DeclaredIn s env [x])
    (hv : ValueHasType W v (τ.subst σ)) (hsub : sub τ vt.ty = true) (hvv : v.Valid s) :
    Out W s env {} [x] (fun W' _ s' => FlowOK W' s' env Γ σ (Φ.init x τ) ∧ InitIn s' env [x])
      (run (initializeBinding env x v) s) := by
  obtain ⟨l, b, bs, hb, hw, hm, _⟩ := ht.flow.vars x vt hx
  have hl : l = env := (hb.1.unique (hdecl.resolves (by simp))).symm ▸ rfl
  subst hl
  obtain ⟨_, e, he, hbe⟩ := hb
  rw [Logic.run_initializeBinding he hbe]
  have hp : Preserves W s (writeBinding s l e x { b with value := some v }) :=
    Preserves.write he hbe rfl rfl
  have hs' := ht.store.write he hbe hw hm (hv.of_subtype (sub_subst σ _ _ hsub)) hvv
  have ha : Assigns W s (writeBinding s l e x { b with value := some v }) l {} [x] := by
    intro l' bs' y t e₁ e₂ _ _ he₁ he₂
    rw [writeBinding_env?' he] at he₂
    split at he₂
    · rename_i hll
      subst hll
      cases Option.some.inj (he.symm.trans he₁)
      cases he₂
      rw [lookup_updateVars]
      split
      · rename_i hy; subst hy; exact .inr (.inr (.inr ⟨by simp, rfl⟩))
      · exact .inl rfl
    · rw [he₁] at he₂; cases he₂; exact .inl rfl
  refine ⟨W, ⟨WorldExtends.refl W, hs', hp, ha, fun _ _ h h' => (by rw [h] at h'; cases h'),
    fun _ _ h h' => (by rw [h] at h'; cases h'), id⟩, ?_⟩
  have hf := ht.flow.frame ht.store (WorldExtends.refl W) hs' hp ha
    (fun _ _ h h' => by rw [h] at h'; cases h')
  have hbind : BindingAt (writeBinding s l e x { b with value := some v }) l x l
      { b with value := some v } := by
    refine ⟨hp.resolves (hdecl.resolves (by simp)),
      { e with vars := Logic.updateVars e.vars x { b with value := some v } }, ?_, ?_⟩
    · rw [writeBinding_env?' he]; simp
    · rw [lookup_updateVars]; simp [hbe]
  dsimp only
  refine ⟨?_, ⟨{ e with vars := Logic.updateVars e.vars x { b with value := some v } },
    by rw [writeBinding_env?' he]; simp, fun y hy => ?_⟩⟩
  rotate_left
  · simp only [List.mem_singleton] at hy
    subst hy
    exact ⟨{ b with value := some v }, by rw [lookup_updateVars]; simp [hbe], rfl⟩
  refine hf.retype (fun i a hi => ?_) (fun y t' hy => ?_) ?_
  · simp only [Flow.init, Flow.assign, Flow.forget, Flow.weaken, Flow.capture, Bool.false_eq_true,
      ↓reduceIte] at hi ⊢
    obtain ⟨hi, hp'⟩ := List.mem_filter.mp hi
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hi, by simp⟩, ?_⟩
    simpa using hp'
  · simp only [Flow.init, Flow.assign] at hy
    rcases List.mem_cons.mp hy with he | hy
    · cases he; simp [hx]
    · exact ht.flow.types y t' (List.mem_filter.mp hy).1
  · intro y vt' l' b' v' t' hy hb' hv' ht'
    have hinit' : (Φ.init x τ).typeOf Γ = (Φ.assign x τ).typeOf Γ := rfl
    by_cases hyx : y = x
    · subst hyx
      rw [hinit', Flow.assign_typeOf_self] at ht'
      cases ht'
      obtain ⟨rfl, rfl⟩ := hb'.unique hbind
      cases hv'; exact hv
    · rw [hinit', Flow.assign_typeOf_other Γ Φ x y τ hyx] at ht'
      have ht'' : ((Φ.weaken Γ {}).forget [x]).typeOf Γ y = some t' := by
        rw [Flow.weaken_typeOf]
        simp [hyx, ht']
      exact EnvMatches.current_value (Φ := (Φ.weaken Γ {}).forget [x]) hf hy ht'' hb' hv'

theorem BindsPattern.ident_inv {Φ₀ : Flow} {x : String} {τ : Ty} {n : Nat} {Φ₁ : Fl}
    (h : BindsPattern Γ (some Φ₀) (.ident x) τ n Φ₁) :
    ∃ vt, Γ.lookup x = some vt ∧ sub τ vt.ty = true ∧ Φ₁ = some (Φ₀.init x τ) := by
  cases h with
  | ident hx hsub _ => exact ⟨_, hx, hsub, rfl⟩

theorem bindPattern_ident {k : Nat} {x : String} {v : Value} :
    bindPattern (k + 1) env .init (.ident x) v = initializeBinding env x v := by
  simp only [bindPattern]

end

/-- The elements of an array pattern after GetIterator: whether the iterator is done after them. -/
def patLoop (k : Nat) (env : EnvLoc) (r : IteratorRecord) : List (Option Pattern) → Bool → M Bool
  | [], d => pure d
  | none :: es, d => do patLoop k env r es (← skipUnlessDone (callFunction k) r d)
  | some q :: es, d => do
    let x ← stepUnlessDone (callFunction k) r d
    closeUnlessDone (callFunction k) r x.2 (bindPattern k env .init q x.1)
    patLoop k env r es x.2

/-- The rest element of an array pattern, or the closing of an iterator that is not done. -/
def patRest (k : Nat) (env : EnvLoc) (r : IteratorRecord) : Option Pattern → Bool → M Unit
  | some p, d => do
    let vals ← if d then pure [] else iteratorToList k (callFunction k) r
    bindPattern k env .init p (.object (← allocArray vals))
  | none, d => if d then pure () else iteratorClose (callFunction k) r

theorem bindPattern_array {k : Nat} {env : EnvLoc} {elems : List (Option Pattern)} {rest : Option Pattern}
    {v : Value} :
    bindPattern (k + 1) env .init (.array elems rest) v = (do
      let r ← getIterator (callFunction k) v
      let d ← patLoop k env r elems false
      patRest k env r rest d) := by
  have hloop : ∀ (r : IteratorRecord) (es : List (Option Pattern)) (d : Bool),
      forIn es d (fun el __s => match el with
        | none => do
          let __x ← skipUnlessDone (callFunction k) r __s
          pure (ForInStep.yield __x)
        | some q => do
          let __x ← stepUnlessDone (callFunction k) r __s
          closeUnlessDone (callFunction k) r __x.snd (bindPattern k env BindMode.init q __x.fst)
          pure (ForInStep.yield __x.snd)) = patLoop k env r es d := by
    intro r es
    induction es with
    | nil => intro d; rfl
    | cons el es ih =>
      intro d
      cases el <;> simp only [List.forIn_cons, patLoop, bind_assoc, pure_bind, ih]
  simp only [bindPattern]
  congr 1
  funext r
  erw [hloop]
  congr 1
  funext d
  cases rest <;> cases d <;> simp [patRest]

section envs

variable {s s' : State} (he : s'.envs = s.envs)
include he

theorem env?_of_envs (e : EnvLoc) : s'.env? e = s.env? e := by simp [State.env?, he]

theorem Resolves.of_envs {env l : EnvLoc} {x : String} (h : Resolves s env x l) : Resolves s' env x l := by
  induction h with
  | here hr hx => exact .here (by rw [env?_of_envs he]; exact hr) hx
  | outer hr hx hu ho _ ih => exact .outer (by rw [env?_of_envs he]; exact hr) hx hu ho ih

theorem BindingAt.of_envs {env l : EnvLoc} {x : String} {b : Binding} (h : BindingAt s env x l b) :
    BindingAt s' env x l b := by
  obtain ⟨hr, e, hl, hb⟩ := h
  exact ⟨hr.of_envs he, e, by rw [env?_of_envs he]; exact hl, hb⟩

theorem ThisIs.of_envs {env : EnvLoc} {v : Value} (h : ThisIs s env v) : ThisIs s' env v := by
  induction h with
  | here hr ht hv => exact .here (by rw [env?_of_envs he]; exact hr) ht hv
  | outer hr ht ho _ ih => exact .outer (by rw [env?_of_envs he]; exact hr) ht ho ih

end envs

/-- The facts carry over to a state with the same environment records whose arrays keep their
lengths. -/
theorem FlowOK.of_envs {W : StoreTy} {s s' : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Ψ : Flow}
    (h : FlowOK W s env Γ σ Ψ) (he : s'.envs = s.envs)
    (ho : ∀ l len w, (s.obj? l).map (·.kind) = some (.array len w) → (s'.obj? l).map (·.kind) = some (.array len w)) :
    FlowOK W s' env Γ σ Ψ := by
  refine ⟨fun x vt hx => ?_, fun y l bs t hr hw hm => h.scope y l bs t (hr.of_envs he.symm) hw hm, h.types,
    fun i a hi => ?_, ?_⟩
  · obtain ⟨l, b, bs, hb, rest⟩ := h.vars x vt hx
    exact ⟨l, b, bs, hb.of_envs he, rest⟩
  · obtain ⟨h1, h2, la, ba, loc, len, w, n, hb, hv, hk, hi', hn⟩ := h.bounds i a hi
    refine ⟨h1, h2, la, ba, loc, len, w, n, hb.of_envs he, hv, ho _ _ _ hk, ?_, hn⟩
    cases i with
    | lit m => exact hi'
    | var y =>
      obtain ⟨l, b, v, hb', hbv, hr⟩ := hi'
      exact ⟨l, b, v, hb'.of_envs he, hbv, hr⟩
  · obtain ⟨v, hv, ht⟩ := h.this
    exact ⟨v, hv.of_envs he, ht⟩

theorem FlowOK.stepped {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Ψ : Flow}
    {it : Loc} {o res : Obj} (h : FlowOK W s env Γ σ Ψ) (hit : it < s.objs.size)
    (hgen : ∀ len w, (s.obj? it).map (·.kind) ≠ some (.array len w)) :
    FlowOK W (Logic.stepped s it o res) env Γ σ Ψ := by
  refine h.of_envs rfl fun l len w hk => ?_
  have hl : l < s.objs.size := by
    cases hs : s.obj? l with
    | none => rw [hs] at hk; cases hk
    | some _ => exact Logic.lt_of_obj? hs
  have hne : l ≠ it := by rintro rfl; exact hgen len w hk
  show ((Logic.stepped s it o res).obj? l).map (·.kind) = _
  rw [Logic.Iterating.obj?_stepped hit]
  simp [Nat.ne_of_lt hl, hne, hk]

theorem run_closeUnlessDone_ok {α : Type} {call : CallFn} {r : IteratorRecord} {d : Bool} {x : M α} {a : α}
    {s s' : State} (h : run x s = (.ok a, s')) : run (closeUnlessDone call r d x) s = (.ok a, s') := by
  cases d <;> simp [closeUnlessDone, closeIfAbrupt, Logic.run_tryCatch, h]

/-- Initializing a declared name: the run, which changes only the record, and its step. -/
theorem initializeBinding_run {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}
    {Φ : Flow} {x : String} {vt : VarTy} {v : Value} {τ : Ty}
    (ht : Typed W s env Γ σ Φ) (hx : Γ.lookup x = some vt) (hdecl : DeclaredIn s env [x])
    (hv : ValueHasType W v (τ.subst σ)) (hsub : sub τ vt.ty = true) (hvv : v.Valid s) :
    ∃ W' s', run (initializeBinding env x v) s = (.ok ⟨⟩, s') ∧ s'.objs = s.objs ∧
      Step W s W' s' env {} [x] ∧ FlowOK W' s' env Γ σ (Φ.init x τ) ∧ InitIn s' env [x] := by
  obtain ⟨e, he, hd⟩ := hdecl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hd x (by simp))
  have hrun := Logic.run_initializeBinding (v := v) he hb
  have hout := initializeBinding_out ht hx ⟨e, he, hd⟩ hv hsub hvv
  rw [hrun] at hout
  obtain ⟨W', hst, hf, hi⟩ := hout
  exact ⟨W', _, hrun, rfl, hst, hf, hi⟩

/-- An outcome after a step from `s` to `s₁` is one from `s`. -/
theorem Out.prefix {α : Type} {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc} {inits : List String}
    {R : StoreTy → α → State → Prop} {o : Except Abort α × State} (hs : StoreOK W s)
    (henv : ∃ e, s.env? env = some e) (h₁ : Step W s W₁ s₁ env {} inits) (h : Out W₁ s₁ env {} inits R o) :
    Out W s env {} inits R o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | a
  · cases e with
    | throw v =>
      obtain ⟨W₂, hst, hv⟩ := h
      exact ⟨W₂, (Step.trans hs henv h₁ hst).mono (fun _ h => by simp at h) (fun h => by simp at h)
        (fun _ h => h), hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W₂, hst, hr⟩ := h
    exact ⟨W₂, (Step.trans hs henv h₁ hst).mono (fun _ h => by simp at h) (fun h => by simp at h)
      (fun _ h => h), hr⟩


end JS.Types
