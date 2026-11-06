import JS.Types.Safety.Stmt
import JS.Types.Safety.Destructure

/-!
# Declarations

`let` and `const` declarations of names and of array patterns of names: each initializer's value,
or each element of it the pattern takes, initializes the binding the scope declared in its own
record, after which the name's current type is the value's. An array pattern iterates its source,
an array, tuple or string, element by element; its rest name receives a new array of the
remaining elements.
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

section arrayPattern

variable {W₀ : StoreTy} {s₀ : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Ψ₀ : Flow}
  {inits : List String} {it nf : Loc} {src : Ty} {n : Nat} {rest : Option Pattern} {Φ' : Fl}

/-- An outcome of destructuring from its start `s₀`. -/
def BOut {α : Type} (W₀ : StoreTy) (s₀ : State) (env : EnvLoc) (inits : List String) (it : Loc)
    (R : StoreTy → α → State → Prop) : Except Abort α × State → Prop
  | (.ok a, s') => ∃ W', Base W₀ s₀ env {} inits it W' s' ∧ R W' a s'
  | (.error (.throw v), s') => ∃ W', Base W₀ s₀ env {} inits it W' s' ∧ v.Valid s'
  | (.error .outOfFuel, _) => True
  | (.error (.limit _), _) => True
  | (.error (.unsupported _), _) => False

/-- Initializing a binding keeps a base. -/
theorem Base.init {W W' : StoreTy} {s s' : State} {x : String} (hb : Base W₀ s₀ env {} inits it W s)
    (hst : Step W s W' s' env {} [x]) (hx : x ∈ inits) (ho : s'.objs = s.objs) :
    Base W₀ s₀ env {} inits it W' s' where
  store := hb.store
  library := hb.library
  henv := hb.henv
  step := (Step.trans hb.store hb.henv hb.step
    (hst.mono (fun _ h => h) (fun h => h) (fun y hy => by simp at hy; subst hy; exact hx))).mono
    (fun _ h => by simp at h) (fun h => by simp at h) (fun _ h => h)
  fresh := hb.fresh
  untyped := by
    cases h : W'.objs it with
    | none => rfl
    | some d => exact absurd (hst.newObjs it d h hb.untyped).1 (Nat.not_le.mpr hb.lt)
  lt := by rw [ho]; exact hb.lt

theorem safe_patLoop (hT : Typed W₀ s₀ env Γ σ Ψ₀) (k : Nat) :
    ∀ (es : List (Option Pattern)) (i : Nat) (Ψ : Flow) (d : Bool) (W : StoreTy) (s : State) (pre : List String),
    InitIn s env pre →
    (∀ el ∈ es, ∃ x, el = some (.ident x)) → BindsElems Γ (some Ψ) src n i es rest Φ' →
    Base W₀ s₀ env {} inits it W s → FlowOK W s env Γ σ Ψ →
    (d = false → SrcAt W s it nf σ src n i) →
    (∀ j, i ≤ j → d = true → ValueHasType W .undefined (elemTy σ src n j)) →
    DeclaredIn s env (Pattern.optNames es) → (∀ x ∈ Pattern.optNames es, x ∈ inits) →
    BOut W₀ s₀ env inits it (fun W' d' s' => ∃ Ψ', BindsElems Γ (some Ψ') src n (i + es.length) [] rest Φ' ∧
      FlowOK W' s' env Γ σ Ψ' ∧ (d' = false → SrcAt W' s' it nf σ src n (i + es.length)) ∧
      (∀ j, i + es.length ≤ j → d' = true → ValueHasType W' .undefined (elemTy σ src n j)) ∧
      InitIn s' env (pre ++ Pattern.optNames es))
      (run (patLoop (k + 1) env ⟨it, .object nf⟩ es d) s)
  | [], i, Ψ, d, W, s, pre, hpre, _, hb, hbase, hf, hsrc, hund, _, _ => by
    simp only [patLoop, run_pure]
    exact ⟨W, hbase, Ψ, hb, hf, hsrc, hund, by simpa [Pattern.optNames] using hpre⟩
  | el :: es, i, Ψ, d, W, s, pre, hpre, hes, hb, hbase, hf, hsrc, hund, hdecl, hin => by
    obtain ⟨x, rfl⟩ := hes el (by simp)
    have hes' : ∀ el ∈ es, ∃ x, el = some (.ident x) := fun el h => hes el (by simp [h])
    cases hb with
    | elem hτ hbp hrest =>
    rename_i τ Φ₁
    obtain ⟨vt, hx, hsub, rfl⟩ := hbp.ident_inv
    have hety : elemTy σ src n i = τ.subst σ := by simp [elemTy, hτ]
    have hstep : ∃ val d' s₁, run (stepUnlessDone (callFunction (k + 1)) ⟨it, .object nf⟩ d) s =
          (.ok (val, d'), s₁) ∧
        ValueHasType W val (τ.subst σ) ∧ val.Valid s₁ ∧ Base W₀ s₀ env {} inits it W s₁ ∧
        FlowOK W s₁ env Γ σ Ψ ∧ s₁.envs = s.envs ∧
        (d' = false → SrcAt W s₁ it nf σ src n (i + 1)) ∧
        (∀ j, i + 1 ≤ j → d' = true → ValueHasType W .undefined (elemTy σ src n j)) := by
      cases d with
      | true =>
        exact ⟨.undefined, true, s, by simp [stepUnlessDone, run_pure], hety ▸ hund i (Nat.le_refl _) rfl, trivial,
          hbase, hf, rfl, by simp, fun j hj _ => hund j (by omega) rfl⟩
      | false =>
        rcases (hsrc rfl).stepBase hbase k with ⟨v, s₁, hrun, hv, _, hvv, h₁, hb₁, he₁, _, hk₁⟩ |
            ⟨s₁, hrun, hu, hb₁, he₁, _, hk₁⟩
        · exact ⟨v, false, s₁, by simp [stepUnlessDone, run_bind, hrun, run_pure], hety ▸ hv, hvv, hb₁,
            hf.of_envs he₁ hk₁, he₁, fun _ => h₁, by simp⟩
        · exact ⟨.undefined, true, s₁, by simp [stepUnlessDone, run_bind, hrun, run_pure], hety ▸ hu i (Nat.le_refl _),
            trivial, hb₁, hf.of_envs he₁ hk₁, he₁, by simp, fun j hj _ => hu j (by omega)⟩
    obtain ⟨val, d', s₁, hrun₁, hval, hvv, hb₁, hf₁, he₁, hsrc₁, hund₁⟩ := hstep
    have hnames : Pattern.optNames (some (Pattern.ident x) :: es) = x :: Pattern.optNames es := by
      simp [Pattern.optNames, Pattern.restNames, Pattern.names]
    rw [hnames] at hdecl hin
    have hdecl₁ : DeclaredIn s₁ env (x :: Pattern.optNames es) := by
      obtain ⟨e, he, hd⟩ := hdecl
      exact ⟨e, by rw [env?_of_envs he₁]; exact he, hd⟩
    have ht₁ : Typed W s₁ env Γ σ Ψ :=
      ⟨hT.tvars, hb₁.step.ok, hb₁.lib, hf₁, hT.closed, hb₁.step.closures hT.closures, hT.wf⟩
    obtain ⟨W₂, s₂, hrun₂, ho₂, hst₂, hf₂, hi₂⟩ :=
      initializeBinding_run ht₁ hx (hdecl₁.sub (by simp)) hval hsub hvv
    have hb₂ := hb₁.init hst₂ (hin x (by simp)) ho₂
    have hpre₁ : InitIn s₁ env pre := by
      obtain ⟨e, he, hx'⟩ := hpre
      exact ⟨e, by rw [env?_of_envs he₁]; exact he, hx'⟩
    have hrec := safe_patLoop hT k es (i + 1) (Ψ.init x τ) d' W₂ s₂ (pre ++ [x])
      ((hpre₁.preserve hst₂.preserves).append hi₂) hes' hrest hb₂ hf₂
      (fun h => (hsrc₁ h).transfer hst₂.ext (by rw [ho₂]) hst₂.preserves.intrinsics hst₂.ok.cells)
      (fun j hj h => ValueHasType.mono hst₂.ext _ (hund₁ j hj h))
      ((hdecl₁.preserve hst₂.preserves).sub (fun y hy => by simp [hy]))
      (fun y hy => hin y (by simp [hy]))
    have hrun : run (patLoop (k + 1) env ⟨it, .object nf⟩ (some (.ident x) :: es) d) s =
        run (patLoop (k + 1) env ⟨it, .object nf⟩ es d') s₂ := by
      simp only [patLoop, run_bind, hrun₁, bindPattern_ident]
      rw [run_closeUnlessDone_ok hrun₂]
    rw [hrun]
    simpa [Nat.add_assoc, Nat.add_comm 1, Pattern.optNames, Pattern.restNames, Pattern.names] using hrec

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

/-- The rest element of an array pattern: a new array of the rest values initializes its name. -/
theorem safe_restBind {W : StoreTy} {s : State} {Ψ : Flow} {y : String} {vt : VarTy} {u : Ty}
    (ht : Typed W s env Γ σ Ψ) (hy : Γ.lookup y = some vt) (hsub : sub (.array u false) vt.ty = true)
    (hdecl : DeclaredIn s env [y]) (vs : List Value) (hvs : ∀ v ∈ vs, ValueHasType W v (u.subst σ) ∧ v.Valid s)
    (k : Nat) :
    Out W s env {} [y] (fun W' _ s' => FlowOK W' s' env Γ σ (Ψ.init y (.array u false)) ∧ InitIn s' env [y])
      (run (do let l ← allocArray vs; bindPattern (k + 1) env .init (.ident y) (.object l)) s) := by
  by_cases hbig : vs.length > 4294967295
  · simp [allocArray, hbig, run_throw]; trivial
  have hl : vs.length ≤ 2^32 - 1 := by omega
  rw [run_bind, Logic.run_allocArray hl]
  dsimp only
  rw [bindPattern_ident]
  have hs := ht.store
  have hcells := cells_dense hs ht.library.toRealmOK hl fun v hv => (hvs v hv).2
  have hd : ObjOK (W.withObj s.objs.size (.array (u.subst σ))) { s with objs := s.objs.push (Logic.denseArray s.intrinsics.arrayPrototype vs) }
      (Logic.denseArray s.intrinsics.arrayPrototype vs) (.array (u.subst σ)) :=
    ObjOK.dense_array hl fun v hv => ValueHasType.mono (StoreTy.withObj_ext hs.objs_none) _ (hvs v hv).1
  have h₁ : Step W s _ _ env {} [y] :=
    Step.alloc_storage hs hcells (fun _ h => by simp [Logic.denseArray, Logic.arrayPrefix] at h) rfl hd
  have ht₁ : Typed _ _ env Γ σ Ψ := ht.next h₁ (((Grows.push s _).flowOK ht.flow).withObj hs.objs_none)
  refine Out.prefix hs ht.env h₁ (initializeBinding_out ht₁ hy (hdecl.preserve h₁.preserves) ?_ hsub
    (by simp [Value.Valid]))
  rw [Ty.subst_array]
  exact ⟨_, .array (u.subst σ), rfl, by simp [StoreTy.withObj], sub_refl _⟩

/-- An array pattern of names, with an optional rest name, bound to a value of a source type
with at least `n` elements. -/
theorem safe_bindArray {W : StoreTy} {s : State} {Ψ : Flow} {elems : List (Option Pattern)} {v : Value}
    (ht : Typed W s env Γ σ Ψ) (hes : ∀ el ∈ elems, ∃ x, el = some (.ident x))
    (hrs : ∀ p, rest = some p → ∃ y, p = .ident y)
    (hb : BindsElems Γ (some Ψ) src n 0 elems rest Φ') (hr : src.restElem 0 ≠ none)
    (hv : ValueHasType W v (src.subst σ))
    (hn : ∀ t ro l o len w, src = .array t ro → v = .object l → s.obj? l = some o → o.kind = .array len w →
      n ≤ len)
    (hdecl : DeclaredIn s env (Pattern.array elems rest).names) (k : Nat) :
    Out W s env {} (Pattern.array elems rest).names
      (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧ InitIn s' env (Pattern.array elems rest).names)
      (run (bindPattern (k + 1) env .init (.array elems rest) v) s) := by
  cases k with
  | zero =>
    rw [bindPattern_array, run_bind, run_getIterator_zero ht.store ht.library hv hr]; trivial
  | succ k =>
  rw [bindPattern_array, run_bind]
  obtain ⟨nf, o, hrun, hk, hwf, hsrc⟩ := SrcAt.start ht.store ht.library hv hr hn k
  rw [hrun]
  dsimp only
  have hnames : (Pattern.array elems rest).names = Pattern.optNames elems ++ Pattern.restNames rest := rfl
  have hbase : Base W s env {} (Pattern.array elems rest).names s.objs.size W { s with objs := s.objs.push o } :=
    ⟨ht.store, ht.library, ht.env, (Grows.push s o).step ht.store hsrc.2.1 (ClosuresFrom.push s o hk) env {} _,
      Nat.le_refl _, ht.store.objs_none, by simp⟩
  have hdecl₁ : DeclaredIn { s with objs := s.objs.push o } env (Pattern.array elems rest).names := by
    obtain ⟨e, he, hd⟩ := hdecl
    exact ⟨e, he, hd⟩
  have hloop := safe_patLoop ht k elems 0 Ψ false W _ [] (InitIn.nil (s := { s with objs := s.objs.push o }) ht.env)
    hes hb hbase ((Grows.push s o).flowOK ht.flow)
    (fun _ => hsrc) (by simp) (hdecl₁.sub fun x hx => by simp [hnames, hx]) (fun x hx => by simp [hnames, hx])
  rw [run_bind]
  generalize run (patLoop (k + 1) env ⟨s.objs.size, .object nf⟩ elems false) { s with objs := s.objs.push o } = r
    at hloop ⊢
  rcases r with ⟨res, s₂⟩
  cases res with
  | error a =>
    cases a with
    | throw v' => obtain ⟨W₂, hb₂, hv'⟩ := hloop; exact ⟨W₂, hb₂.step, hv'⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported _ => exact hloop
  | ok d =>
  obtain ⟨W₂, hb₂, Ψ', hb', hf', hsrc', hund', hinit'⟩ := hloop
  rw [List.nil_append] at hinit'
  simp only [Nat.zero_add] at hb' hsrc'
  dsimp only
  have ht₂ : Typed W₂ s₂ env Γ σ Ψ' :=
    ⟨ht.tvars, hb₂.step.ok, hb₂.lib, hf', ht.closed, hb₂.step.closures ht.closures, ht.wf⟩
  cases rest with
  | none =>
    cases hb'
    cases d with
    | true =>
      simp only [patRest, ↓reduceIte, run_pure]
      exact ⟨W₂, hb₂.step, hf', by simpa [Pattern.names, Pattern.restNames] using hinit'⟩
    | false =>
      simp only [patRest, Bool.false_eq_true, ↓reduceIte]
      rw [(hsrc' rfl).close hb₂.lib]
      exact ⟨W₂, hb₂.step, hf', by simpa [Pattern.names, Pattern.restNames] using hinit'⟩
  | some p =>
    obtain ⟨y, rfl⟩ := hrs p rfl
    cases hb' with
    | rest hu hbr =>
    rename_i u
    obtain ⟨vty, hy, hsuby, rfl⟩ := hbr.ident_inv
    have hdecl₂ : DeclaredIn s₂ env [y] :=
      (hdecl.preserve hb₂.step.preserves).sub fun x hx => by simp at hx; simp [hx, Pattern.restNames, Pattern.names]
    have hiy : ∀ x ∈ [y], x ∈ (Pattern.array elems (some (.ident y))).names := fun x hx => by
      simp at hx; simp [hx, Pattern.restNames, Pattern.names]
    have hrestTy : restTy σ src elems.length = u.subst σ := by simp [restTy, hu]
    cases d with
    | true =>
      simp only [patRest, ↓reduceIte, run_bind, run_pure]
      exact Out.prefix ht.store ht.env hb₂.step ((safe_restBind ht₂ hy hsuby hdecl₂ [] (by simp) k).mono
        (fun _ h => h) (fun h => h) hiy (fun _ _ _ hst ⟨hf, hi⟩ =>
          ⟨hf, by simpa [Pattern.names, Pattern.restNames] using (hinit'.preserve hst.preserves).append hi⟩))
    | false =>
      simp only [patRest, Bool.false_eq_true, ↓reduceIte]
      rw [run_bind]
      rcases (hsrc' rfl).toList k (k + 1) hb₂ with hfuel | ⟨vs, s₃, hrun₃, hvs, hb₃, he₃, _, hk₃⟩
      · revert hfuel
        rcases run (iteratorToList (k + 1) (callFunction (k + 1)) ⟨s.objs.size, .object nf⟩) s₂ with ⟨r, s'⟩
        intro h; simp only at h; subst h; trivial
      · rw [hrun₃]
        dsimp only
        have ht₃ : Typed W₂ s₃ env Γ σ Ψ' :=
          ⟨ht.tvars, hb₃.step.ok, hb₃.lib, hf'.of_envs he₃ hk₃, ht.closed, hb₃.step.closures ht.closures, ht.wf⟩
        have hdecl₃ : DeclaredIn s₃ env [y] := by
          obtain ⟨e, he, hd⟩ := hdecl₂
          exact ⟨e, by rw [env?_of_envs he₃]; exact he, hd⟩
        have hinit₃ : InitIn s₃ env (Pattern.optNames elems) := by
          obtain ⟨e, he, hx⟩ := hinit'
          exact ⟨e, by rw [env?_of_envs he₃]; exact he, hx⟩
        exact Out.prefix ht.store ht.env hb₃.step ((safe_restBind ht₃ hy hsuby hdecl₃ vs
          (fun v hv => ⟨hrestTy ▸ (hvs v hv).1, (hvs v hv).2⟩) k).mono
          (fun _ h => h) (fun h => h) hiy (fun _ _ _ hst ⟨hf, hi⟩ =>
            ⟨hf, by simpa [Pattern.names, Pattern.restNames] using (hinit₃.preserve hst.preserves).append hi⟩))

end arrayPattern

section

variable {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}

/-- A declaration of the fragment: a name, or an array pattern of names with an optional rest
name and an initializer; the initializer is of the fragment. -/
def DeclFO (d : Pattern × Option Expr) : Prop :=
  ((∃ x, d.1 = .ident x) ∨ ∃ elems rest e, d.1 = .array elems rest ∧ d.2 = some e ∧
    (∀ el ∈ elems, ∃ x, el = some (.ident x)) ∧ ∀ p, rest = some p → ∃ y, p = .ident y) ∧
  ∀ e, d.2 = some e → e.inFragment = true

theorem minLength_foldl (a : String) : ∀ (bs : List (Idx × String)) (acc : Nat),
    bs.foldl (fun n => fun | (.lit m, b) => if b == a then max n (m + 1) else n | _ => n) acc = acc ∨
      ∃ m, (.lit m, a) ∈ bs ∧
        bs.foldl (fun n => fun | (.lit m, b) => if b == a then max n (m + 1) else n | _ => n) acc = m + 1
  | [], acc => .inl rfl
  | (i, b) :: bs, acc => by
    simp only [List.foldl_cons]
    rcases minLength_foldl a bs _ with h | ⟨m, hm, h⟩
    · rw [h]
      cases i with
      | var _ => exact .inl rfl
      | lit m =>
        by_cases hb : b = a
        · subst hb
          simp only [beq_self_eq_true, ↓reduceIte]
          rcases Nat.le_total acc (m + 1) with hle | hle
          · exact .inr ⟨m, by simp, Nat.max_eq_right hle⟩
          · exact .inl (Nat.max_eq_left hle)
        · simp [hb]
    · exact .inr ⟨m, by simp [hm], h⟩

/-- A positive minimum length comes from a bounds fact about the variable the expression is. -/
theorem minLength_pos {Φ : Flow} {e : Expr} (h : minLength Φ e ≠ 0) :
    ∃ a, e = .ident a ∧ ∃ m, (.lit m, a) ∈ Φ.bounds ∧ minLength Φ e = m + 1 := by
  cases e with
  | ident a =>
    refine ⟨a, rfl, ?_⟩
    rcases minLength_foldl a Φ.bounds 0 with h' | h'
    · exact absurd h' h
    · exact h'
  | _ => simp [minLength] at h

theorem declSummaries_cons (p : Pattern) (e : Option Expr) (ds : List (Pattern × Option Expr)) :
    Stmt.declSummaries ((p, e) :: ds) = p.summary ++ Expr.optSummary e ++ Stmt.declSummaries ds := by
  simp only [Stmt.declSummaries]

/-- `let` and `const` declarations of the fragment evaluate to typed outcomes. -/
theorem safe_decls {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) {kind : DeclKind}
    (hk : kind ≠ .var) :
    ∀ {ds : List (Pattern × Option Expr)} {n : Nat} {Φ : Flow} {Φ' : Fl} {W : StoreTy} {s : State},
    n ≤ k + 1 → (∀ d ∈ ds, DeclFO d) → HasDecls Γ (some Φ) kind ds Φ' →
    Γ.Covers (Stmt.declSummaries ds) → DeclaredIn s env (declNames ds) → Typed W s env Γ σ Φ →
    Out W s env (Stmt.declSummaries ds) (declNames ds)
      (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧ InitIn s' env (declNames ds))
      (run (evalDecls n env kind ds) s)
  | [], n, Φ, Φ', W, s, _, _, hd, _, _, ht => by
    cases hd
    cases n with
    | zero => simp only [evalDecls, run_throw]; trivial
    | succ n =>
      simp only [evalDecls]
      exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Φ) ∧ InitIn s env (declNames []) from
        ⟨ht.flow, InitIn.nil ht.env⟩)
  | (p, init) :: ds, n, Φ, Φ', W, s, hn, hfo, hd, hc, hdecl, ht => by
    obtain ⟨hpat, he⟩ := hfo (p, init) (by simp)
    have hrest : ∀ d ∈ ds, DeclFO d := fun d hd => hfo d (by simp [hd])
    rcases hpat with ⟨x, hp⟩ | ⟨elems, rest, e, hp, hinit, hes, hrs⟩
    rotate_left
    · dsimp only at hp hinit he
      subst hp hinit
      have hnames : declNames ((.array elems rest, some e) :: ds) =
          (Pattern.array elems rest).names ++ declNames ds := by
        simp [declNames, Pattern.listNames]
      rw [hnames] at hdecl ⊢
      rw [declSummaries_cons] at hc ⊢
      have hmode : (if kind = .var then BindMode.assign else .init) = .init := by simp [hk]
      cases n with
      | zero => simp only [evalDecls, run_throw]; trivial
      | succ n =>
      cases hd with
      | init hde hb hds =>
      rename_i sv t f Φ₁
      cases n with
      | zero =>
        simp only [evalDecls, hmode, evalNamed]
        simp only [run_bind, run_throw]; trivial
      | succ n =>
      have hfoe : e.inFragment = true := he e rfl
      simp only [evalDecls, hmode]
      have ihn : NamedSafe FragmentExpr n := namedSafe (ihe n (by omega))
      have hce : Γ.Covers e.summary := by simpa [Expr.optSummary] using hc.left.right
      have hout := ihn (Pattern.array elems rest).name hfoe hde hce ht
      have hout₁ : Out W s env e.summary [] (fun W₁ v s₁ => ExprR env Γ σ sv t f W₁ v s₁ ∧
          ∀ l o len w, v = .object l → s₁.obj? l = some o → o.kind = .array len w → minLength Φ e ≤ len)
          (run (evalNamed (n + 1) env e (Pattern.array elems rest).name) s) := by
        by_cases h0 : minLength Φ e = 0
        · exact hout.mono (fun _ h => h) (fun h => h) (fun _ h => h) fun _ _ _ _ h => ⟨h, fun _ _ _ _ _ _ _ => by omega⟩
        obtain ⟨a, rfl, m, hm, hlen⟩ := minLength_pos h0
        obtain ⟨_, _, la, ba, loc, len', w', n', hba, hbv, hk', hidx, hlt⟩ := ht.flow.bounds _ a hm
        cases n with
        | zero => simp only [evalNamed, evalExpr, run_throw]; trivial
        | succ n =>
        have hrun : run (evalNamed (n + 2) env (.ident a) (Pattern.array elems rest).name) s = (.ok (.object loc), s) := by
          simp only [evalNamed, evalExpr_ident]
          exact Logic.run_getBinding (hba.lookupBinding ht.store) hbv
        rw [hrun] at hout ⊢
        obtain ⟨W₁, hst, hR⟩ := hout
        refine ⟨W₁, hst, hR, fun l o len w hl ho hok => ?_⟩
        cases hl
        rw [ho] at hk'
        simp only [Option.map_some, Option.some.injEq, hok, ObjKind.array.injEq] at hk'
        simp only [IdxValue] at hidx
        omega
      refine (Out.bind (sm₂ := {} ++ Stmt.declSummaries ds) ht.store ht.env
        (hout₁.mono (fun _ h => h) (fun h => h) (fun _ h => by simp at h) (fun _ _ _ _ h => h))
        (fun W₁ v s₁ hst ⟨⟨hvv, hty, hf⟩, hmin⟩ => ?_)).mono ?_ ?_ (fun _ h => h) (fun _ _ _ _ h => h)
      · obtain ⟨Φv, heq, hfv⟩ := (hf.val hst.ok).some_of
        rw [heq] at hb
        cases hb with
        | array hr hbe =>
        have ht₁ := ht.next hst hfv
        have hdecl₁ := hdecl.preserve hst.preserves
        refine Out.bind (sm₁ := {}) ht₁.store ht₁.env
          ((safe_bindArray ht₁ hes hrs hbe hr hty (fun _ _ l o len w _ hl ho hok => hmin l o len w hl ho hok)
            (hdecl₁.sub fun y hy => by simp [hy]) n).mono (fun _ h => h) (fun h => h)
            (fun y hy => by simp [hy]) (fun _ _ _ _ h => h))
          (fun W₂ _ s₂ hst₂ hf₂ => ?_)
        cases Φ₁ with
        | none => exact absurd hf₂.1 id
        | some Ψ =>
        exact (safe_decls ihe hk (by omega) hrest hds hc.right
          ((hdecl₁.preserve hst₂.preserves).sub fun _ h => by simp [h])
          (ht₁.next hst₂ hf₂.1)).mono (fun _ h => h) (fun h => h) (fun _ h => by simp [h])
          (fun _ _ _ hst ⟨hf, hi⟩ => ⟨hf, (hf₂.2.preserve hst.preserves).append hi⟩)
      · intro y hy
        simp only [Summary.append_assigned, List.mem_append, Expr.optSummary] at hy ⊢
        rcases hy with hy | hy | hy <;> simp_all
      · intro h
        simp only [Summary.append_calls, Bool.or_eq_true, Expr.optSummary] at h ⊢
        rcases h with h | h | h
        · exact .inl (.inr h)
        · cases h
        · exact .inr h
    dsimp only at hp he
    subst hp
    have hnames : declNames ((.ident x, init) :: ds) = x :: declNames ds := by
      simp [declNames, Pattern.listNames, Pattern.names]
    rw [hnames] at hdecl ⊢
    rw [declSummaries_cons] at hc ⊢
    cases n with
    | zero => simp only [evalDecls, run_throw]; trivial
    | succ n =>
      have hmode : (if kind = .var then BindMode.assign else .init) = .init := by simp [hk]
      have initThen : ∀ {W₁ : StoreTy} {s₁ : State} {v : Value} {τ : Ty} {vt : VarTy} {Ψ : Flow}
          {Φ₁ : Fl}, Typed W₁ s₁ env Γ σ Ψ → Γ.lookup x = some vt → ValueHasType W₁ v (τ.subst σ) →
          sub τ vt.ty = true → v.Valid s₁ → Φ₁ = some (Ψ.init x τ) → HasDecls Γ Φ₁ kind ds Φ' →
          DeclaredIn s₁ env (x :: declNames ds) →
          Out W₁ s₁ env ({} ++ Stmt.declSummaries ds) (x :: declNames ds)
            (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧ InitIn s' env (x :: declNames ds))
            (run (initializeBinding env x v >>= fun _ => evalDecls n env kind ds) s₁) := by
        intro W₁ s₁ v τ vt Ψ Φ₁ ht₁ hx hv hsub hvv hΦ₁ hds hdecl₁
        refine Out.bind ht₁.store ht₁.env
          ((initializeBinding_out ht₁ hx (hdecl₁.sub (by simp)) hv hsub hvv).mono (fun _ h => h)
            (fun h => h) (fun _ h => by simp_all) (fun _ _ _ _ h => h))
          (fun W₂ _ s₂ hst₂ hf₂ => ?_)
        rw [hΦ₁] at hds
        exact (safe_decls ihe hk (by omega) hrest hds hc.right
          ((hdecl₁.preserve hst₂.preserves).sub fun _ h => List.mem_cons_of_mem _ h)
          (ht₁.next hst₂ hf₂.1)).mono
          (fun _ h => h) (fun h => h) (fun _ h => by simp [h])
          (fun _ _ _ hst ⟨hf, hi⟩ => ⟨hf, (hf₂.2.preserve hst.preserves).append hi⟩)
      cases hd with
      | init hde hb hds =>
        rename_i e sv t f Φ₁
        cases n with
        | zero =>
          simp only [evalDecls, hmode, evalNamed]
          simp only [run_bind, run_throw]; trivial
        | succ n =>
          have hfoe : e.inFragment = true := he e rfl
          simp only [evalDecls, hmode, Pattern.name, bindPattern_ident]
          have ihn : NamedSafe FragmentExpr n := namedSafe (ihe n (by omega))
          have hce : Γ.Covers e.summary := by simpa [Expr.optSummary] using hc.left.right
          refine (Out.bind (sm₂ := {} ++ Stmt.declSummaries ds) ht.store ht.env
            ((ihn _ hfoe hde hce ht).mono (fun _ h => h) (fun h => h) (fun _ h => by simp at h)
              (fun _ _ _ _ h => h)) (fun W₁ v s₁ hst ⟨hvv, hty, hf⟩ => ?_)).mono ?_ ?_
            (fun _ h => h) (fun _ _ _ _ h => h)
          · obtain ⟨Φv, heq, hfv⟩ := (hf.val hst.ok).some_of
            rw [heq] at hb
            obtain ⟨vt, hx, hsub, hΦ₁⟩ := hb.ident_inv
            exact initThen (ht.next hst hfv) hx hty hsub hvv hΦ₁ hds (hdecl.preserve hst.preserves)
          · intro y hy
            simp only [Summary.append_assigned, List.mem_append, Expr.optSummary] at hy ⊢
            simp only [Pattern.summary] at hy ⊢
            rcases hy with hy | hy | hy <;> simp_all
          · intro h
            simp only [Summary.append_calls, Bool.or_eq_true, Expr.optSummary] at h ⊢
            simp only [Pattern.summary] at h ⊢
            simp_all
      | uninit hb hds =>
        cases n with
        | zero =>
          simp only [evalDecls, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, bindPattern]
          simp only [run_bind, run_throw]; trivial
        | succ n =>
          simp only [evalDecls, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, bindPattern_ident]
          obtain ⟨vt, hx, hsub, hΦ₁⟩ := hb.ident_inv
          refine (initThen (v := .undefined) ht hx (by rw [Ty.subst_undefined]; rfl) hsub trivial hΦ₁
            hds hdecl).mono ?_ ?_ (fun _ h => h) (fun _ _ _ _ h => h)
          · intro y hy
            simp only [Summary.append_assigned, List.mem_append, Expr.optSummary] at hy ⊢
            simp_all
          · intro h
            simp only [Summary.append_calls, Bool.or_eq_true, Expr.optSummary] at h ⊢
            simp_all

end

end JS.Types
