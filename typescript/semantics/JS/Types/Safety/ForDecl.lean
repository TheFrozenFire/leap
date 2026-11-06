import JS.Types.Safety.Try
import JS.Types.Safety.Body

/-!
# `for` loops with declarations

`for (let …; test; update) body` and `for (const …; test; update) body`: the declarations get a
record of their own after the enclosing one, and a `let` loop copies it for each iteration, so
that closures of one iteration keep its values. A copy holds the same names with the same values,
so the flow facts of the record it copies hold in it.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-! ## The per-iteration copy -/

/-- The bindings of a copy of a loop's record: its names, mutable, with their current values. -/
def copyVars (r : EnvRec) (names : List String) : List (String × Binding) :=
  names.map fun x => (x, { value := (r.vars.lookup x).bind (·.value), mutable := true })

/-- The record of a loop's next iteration. -/
def copyRec (r : EnvRec) (names : List String) : EnvRec := { outer := r.outer, vars := copyVars r names }

theorem lookup_copyVars {r : EnvRec} {x : String} :
    ∀ {names : List String}, x ∈ names →
      (copyVars r names).lookup x = some { value := (r.vars.lookup x).bind (·.value), mutable := true }
  | y :: ys, hx => by
    simp only [copyVars, List.map_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : (x == y) = false := by simpa using hxy
      simp only [this]
      exact lookup_copyVars (List.mem_of_ne_of_mem hxy hx)

theorem lookup_copyVars_none {r : EnvRec} {names : List String} {x : String} (hx : x ∉ names) :
    (copyVars r names).lookup x = none :=
  Logic.lookup_none_of_not_mem (by simpa [copyVars] using hx)

theorem copyVars_append (r : EnvRec) (xs ys : List String) :
    copyVars r (xs ++ ys) = copyVars r xs ++ copyVars r ys := by
  simp [copyVars]

section copy

variable {W : StoreTy} {s : State} {env le : EnvLoc} {re : EnvRec} {names : List String}

theorem run_copy_loop (hr : s.env? le = some re) (hnd : names.Nodup)
    (hinit : ∀ x ∈ names, ∃ b, re.vars.lookup x = some b ∧ b.value.isSome = true) :
    ∀ (pre xs : List String) (st : State), pre ++ xs = names →
    st = s.pushEnv { outer := re.outer, vars := copyVars re pre } →
    run (forIn xs PUnit.unit fun x _ => do
        let v ← getBinding le x
        declare s.envs.size x true (some v)
        pure (ForInStep.yield PUnit.unit)) st =
      (.ok PUnit.unit, s.pushEnv (copyRec re names))
  | pre, [], st, h, hst => by
    simp only [List.append_nil] at h
    subst h hst
    simp only [List.forIn_nil, run_pure]
    rfl
  | pre, x :: xs, st, h, hst => by
    subst hst
    have hx : x ∈ names := by rw [← h]; simp
    obtain ⟨b, hb, hv⟩ := hinit x hx
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hv
    have hlt := Logic.lt_of_env? hr
    have hr₁ : (s.pushEnv { outer := re.outer, vars := copyVars re pre }).env? le = some re := by
      rw [pushEnv_env?_old hlt]; exact hr
    have hxpre : x ∉ pre := by
      intro hm
      rw [← h] at hnd
      exact (List.nodup_append.mp hnd).2.2 x hm x (by simp) rfl
    rw [List.forIn_cons, run_bind, run_bind,
      Logic.run_getBinding (Logic.lookupBinding_here hr₁ hb) hv']
    dsimp only
    rw [run_bind, Logic.run_declare pushEnv_env?_new (lookup_copyVars_none hxpre)]
    dsimp only
    rw [run_pure]
    dsimp only
    refine run_copy_loop hr hnd hinit (pre ++ [x]) xs _ (by rw [← h]; simp) ?_
    simp [State.pushEnv, Logic.push_setIfInBounds, copyVars, hb, hv']

/-- A `let` loop's copy of its record: a new record with the record's names and values. -/
theorem run_perIterationEnv (hr : s.env? le = some re) (hne : names ≠ []) (hnd : names.Nodup)
    (hinit : ∀ x ∈ names, ∃ b, re.vars.lookup x = some b ∧ b.value.isSome = true) :
    run (perIterationEnv le names) s = (.ok s.envs.size, s.pushEnv (copyRec re names)) := by
  have hemp : names.isEmpty = false := by cases names <;> simp_all
  simp only [perIterationEnv, hemp, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind, Logic.run_getEnv hr]
  dsimp only
  rw [run_bind, Logic.run_allocEnv]
  dsimp only
  have hcl := run_copy_loop hr hnd hinit [] names { s with envs := s.envs.push { outer := re.outer } } rfl rfl
  rw [run_bind, hcl]
  rfl

/-- The copy is a typed step from the enclosing environment, typed like the record it copies, in
which the record's flow facts hold. -/
theorem copy_typed {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {bs : List (String × Ty)}
    (hs : StoreOK W s) (hr : s.env? le = some re) (hro : re.outer = some env)
    (hrt : re.thisBinding = none) (hru : re.unmodelled = [])
    (hkeys : ∀ x, (re.vars.lookup x).isSome = true ↔ x ∈ names)
    (hW : W.envs le = some bs) (h : FlowOK W s le Γ σ Φ) :
    Step W s (W.withEnv s.envs.size bs (W.shared le)) (s.pushEnv (copyRec re names)) env {} [] ∧
      FlowOK (W.withEnv s.envs.size bs (W.shared le)) (s.pushEnv (copyRec re names)) s.envs.size Γ σ Φ := by
  let rn := copyRec re names
  let s' := s.pushEnv rn
  let W' := W.withEnv s.envs.size bs (W.shared le)
  have hlt := Logic.lt_of_env? hr
  have hwf := hs.cells.envs le re hr
  have henv : ∃ e, s.env? env = some e := by
    have hel : env < s.envs.size := Nat.lt_trans (hwf.outer env hro) hlt
    exact ⟨_, Array.getElem?_eq_getElem hel⟩
  have hw : W ≼ W' := hs.withEnv_ext bs (W.shared le)
  have hold : ∀ l, l < s.envs.size → W'.envs l = W.envs l ∧ W'.shared l = W.shared l := by
    intro l hl
    have hne : l ≠ s.envs.size := Nat.ne_of_lt hl
    simp [W', StoreTy.withEnv, hne]
  have hnew : W'.envs s.envs.size = some bs ∧ W'.shared s.envs.size = W.shared le := by
    simp [W', StoreTy.withEnv]
  have hrn : s'.env? s.envs.size = some rn := pushEnv_env?_new
  have hnone : ∀ x, x ∉ names → re.vars.lookup x = none := fun x hx => by
    cases hl : re.vars.lookup x with
    | none => rfl
    | some _ => exact absurd ((hkeys x).mp (by simp [hl])) hx
  -- the bindings of the copy
  have tb : ∀ {x l b}, BindingAt s le x l b →
      BindingAt s' le x l b ∧
        (BindingAt s' s.envs.size x l b ∨
          (l = le ∧ BindingAt s' s.envs.size x s.envs.size { value := b.value, mutable := true })) := by
    intro x l b hb
    obtain ⟨hres, e, he, hbe⟩ := hb
    refine ⟨⟨Preserves.pushEnv.resolves (W := W) hres, e, by rw [pushEnv_env?_old (Logic.lt_of_env? he)]; exact he,
      hbe⟩, ?_⟩
    cases hres with
    | here he₀ hsome =>
      rw [hr] at he₀; cases he₀
      rw [hr] at he; cases he
      have hx : x ∈ names := (hkeys x).mp hsome
      refine .inr ⟨rfl, .here hrn (by simp [rn, copyRec, lookup_copyVars hx]), rn, hrn, ?_⟩
      simp [rn, copyRec, lookup_copyVars hx, hbe]
    | outer he₀ hx hu ho hres' =>
      rw [hr] at he₀; cases he₀
      rw [hro] at ho; cases ho
      have hxn : x ∉ names := fun hm => by
        have h1 := (hkeys x).mpr hm
        rw [Option.isNone_iff_eq_none.mp hx] at h1
        cases h1
      refine .inl ⟨.outer hrn (by simp [rn, copyRec, lookup_copyVars_none hxn]) (by simp [rn, copyRec])
        (by simp [rn, copyRec, hro]) (Preserves.pushEnv.resolves (W := W) hres'), e,
        by rw [pushEnv_env?_old (Logic.lt_of_env? he)]; exact he, hbe⟩
  have hok : StoreOK W' s' := by
    obtain ⟨hndb, e, he, hbt⟩ := hs.envs le bs hW
    rw [hr] at he; cases he
    refine hs.pushEnv hndb (fun x t hm => ?_) ⟨fun o ho => ?_, fun xb hxb v hv => ?_, fun _ h => by
      simp [rn, copyRec] at h⟩
    · obtain ⟨b, hb, hbv⟩ := hbt x t hm
      have hx : x ∈ names := (hkeys x).mp (by simp [hb])
      exact ⟨{ value := b.value, mutable := true }, by simp [rn, copyRec, lookup_copyVars hx, hb], hbv⟩
    · simp only [rn, copyRec, hro, Option.some.injEq] at ho
      subst ho
      exact Nat.lt_trans (hwf.outer env hro) hlt
    · simp only [rn, copyRec, copyVars, List.mem_map] at hxb
      obtain ⟨x, _, rfl⟩ := hxb
      simp only [Option.bind_eq_some_iff] at hv
      obtain ⟨b, hb, hbv⟩ := hv
      exact hwf.vars (x, b) (lookup_mem_beq hb) v hbv
  refine ⟨Step.call_entry hs (Grows.refl s) (fun l o c ho hk => ⟨o, ho, hk⟩) hok, ?_⟩
  refine ⟨fun x vt hx => ?_, fun y l bs' t hres hwl hm => ?_, h.types, fun i a hi => ?_, ?_⟩
  · obtain ⟨l, b, bs', hb, hwl, hm, hmut, hval, hst, hsh⟩ := h.vars x vt hx
    have hl : l < s.envs.size := by
      obtain ⟨_, e, he, _⟩ := hb; exact Logic.lt_of_env? he
    rcases (tb hb).2 with hb' | ⟨rfl, hb'⟩
    · obtain ⟨h1, h2⟩ := hold l hl
      exact ⟨l, b, bs', hb', by rw [h1]; exact hwl, hm, hmut,
        fun v hv t ht => ValueHasType.mono hw _ (hval v hv t ht), fun hs' => by rw [h2]; exact hst hs',
        fun hm' hc => by rw [h2]; exact hsh hm' hc⟩
    · rw [hW] at hwl; cases hwl
      exact ⟨s.envs.size, _, bs, hb', hnew.1, hm, fun _ => rfl,
        fun v hv t ht => ValueHasType.mono hw _ (hval v hv t ht), fun hs' => by rw [hnew.2]; exact hst hs',
        fun hm' hc => by rw [hnew.2]; exact hsh hm' hc⟩
  · cases hres with
    | here he hy =>
      rw [hrn] at he; cases he
      rw [hnew.1] at hwl; cases hwl
      have hy' : y ∈ names := by
        by_cases hn : y ∈ names
        · exact hn
        · simp [rn, copyRec, lookup_copyVars_none hn] at hy
      exact h.scope y le bs t (.here hr ((hkeys y).mpr hy')) hW hm
    | outer he hy hu ho hres' =>
      rw [hrn] at he; cases he
      simp only [rn, copyRec, hro, Option.some.injEq] at ho
      subst ho
      have hyn : y ∉ names := fun hm' => by simp [rn, copyRec, lookup_copyVars hm'] at hy
      have hr0 := Preserves.pushEnv.resolves_back (W := W) hs hres' henv
      obtain ⟨e, he⟩ := hr0.exists_target
      rw [(hold l (Logic.lt_of_env? he)).1] at hwl
      exact h.scope y l bs' t (.outer hr (by simp [hnone y hyn]) (by simp [hru]) hro hr0) hwl hm
  · obtain ⟨ha, hgi, la, ba, loc, len, w, m, hba, hbv, hko, hidx, hlt'⟩ := h.bounds i a hi
    have move : ∀ {x l b}, BindingAt s le x l b → ∃ l' b', BindingAt s' s.envs.size x l' b' ∧ b'.value = b.value :=
      fun hb => by
        rcases (tb hb).2 with h' | ⟨_, h'⟩
        · exact ⟨_, _, h', rfl⟩
        · exact ⟨_, _, h', rfl⟩
    obtain ⟨la', ba', hba', hv'⟩ := move hba
    refine ⟨ha, hgi, la', ba', loc, len, w, m, hba', by rw [hv']; exact hbv, hko, ?_, hlt'⟩
    cases i with
    | lit _ => exact hidx
    | var y =>
      obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
      obtain ⟨li', bi', hbi', hvi'⟩ := move hbi
      exact ⟨li', bi', ni, hbi', by rw [hvi']; exact hvi, hni⟩
  · obtain ⟨v, hv, hty⟩ := h.this
    refine ⟨v, ?_, ValueHasType.mono hw _ hty⟩
    cases hv with
    | here he ht => rw [hr] at he; cases he; rw [hrt] at ht; cases ht
    | outer he ht ho hv' =>
      rw [hr] at he; cases he
      rw [hro] at ho; cases ho
      exact .outer hrn rfl (by simp [rn, copyRec, hro]) (Preserves.pushEnv.this (W := W) hv')

end copy

/-! ## Outcomes from before an iteration record -/

/-- An outcome after a step is one from before the step. -/
theorem Out.of_step {α : Type} {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc} {sm₁ sm₂ : Summary}
    {inits : List String} {R : StoreTy → α → State → Prop} {o : Except Abort α × State}
    (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e) (h₁ : Step W s W₁ s₁ env sm₁ inits)
    (h : Out W₁ s₁ env sm₂ inits R o) : Out W s env (sm₁ ++ sm₂) inits R o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | a
  · cases e with
    | throw v => obtain ⟨W₂, hst, hv⟩ := h; exact ⟨W₂, Step.trans hs henv h₁ hst, hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W₂, hst, hr⟩ := h; exact ⟨W₂, Step.trans hs henv h₁ hst, hr⟩

/-- An outcome in a record entered at `s`, seen from the enclosing environment at `s`; its
results keep the step within the record. -/
theorem Out.scope {α : Type} {W W₁ W₂ : StoreTy} {s s₁ s₂ : State} {env : EnvLoc} {r : EnvRec}
    {sm₁ sm₂ : Summary} {inits : List String} {R : StoreTy → α → State → Prop}
    {o : Except Abort α × State} (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e)
    (hen : Step W s W₁ s₁ env {} []) (hn₁ : s₁.env? s.envs.size = some r) (hr : r.outer = some env)
    (hin : Step W₁ s₁ W₂ s₂ s.envs.size sm₁ inits) (h : Out W₂ s₂ s.envs.size sm₂ inits R o) :
    Out W s env (sm₁ ++ sm₂) []
      (fun W' a s' => Step W₁ s₁ W' s' s.envs.size (sm₁ ++ sm₂) inits ∧
        Step W₂ s₂ W' s' s.envs.size sm₂ inits ∧ R W' a s') o := by
  have hfull : ∀ W' s', Step W₂ s₂ W' s' s.envs.size sm₂ inits →
      Step W₁ s₁ W' s' s.envs.size (sm₁ ++ sm₂) inits :=
    fun W' s' hst => Step.trans hen.ok ⟨r, hn₁⟩ hin hst
  rcases o with ⟨res, s'⟩
  rcases res with e | a
  · cases e with
    | throw v =>
      obtain ⟨W', hst, hv⟩ := h
      exact ⟨W', Step.scope hs henv hen hn₁ hr (hfull W' s' hst), hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, hRa⟩ := h
    exact ⟨W', Step.scope hs henv hen hn₁ hr (hfull W' s' hst), hfull W' s' hst, hst, hRa⟩

/-- Outcomes from a fixed earlier state compose along `bind`. -/
theorem Out.bindFrom {α β : Type} {W : StoreTy} {s s₀ : State} {env : EnvLoc} {sm₁ sm : Summary}
    {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop} {c : M α} {d : α → M β}
    (h₁ : Out W s env sm₁ [] R₁ (run c s₀))
    (h₂ : ∀ W₁ a s₁, Step W s W₁ s₁ env sm₁ [] → R₁ W₁ a s₁ → Out W s env sm [] R (run (d a) s₁))
    (ha : ∀ x ∈ sm₁.assigned, x ∈ sm.assigned) (hc : sm₁.calls = true → sm.calls = true) :
    Out W s env sm [] R (run (c >>= d) s₀) := by
  rw [run_bind]
  generalize run c s₀ = o at h₁ ⊢
  rcases o with ⟨res, s₁⟩
  rcases res with e | a
  · cases e with
    | throw v => obtain ⟨W', hst, hv⟩ := h₁; exact ⟨W', hst.mono ha hc (fun _ h => h), hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h₁
  · obtain ⟨W', hst, hR⟩ := h₁; exact h₂ W' a s₁ hst hR

/-- A record of a loop iteration for the names `names`: after the enclosing record `env`, without
`this`, holding exactly the names. -/
def IterRec (s : State) (env e : EnvLoc) (names : List String) : Prop :=
  ∃ r, s.env? e = some r ∧ r.outer = some env ∧ r.thisBinding = none ∧ r.unmodelled = [] ∧
    ∀ x, (r.vars.lookup x).isSome = true ↔ x ∈ names

theorem IterRec.preserve {W : StoreTy} {s s' : State} {env e : EnvLoc} {names : List String}
    (h : IterRec s env e names) (hp : Preserves W s s') : IterRec s' env e names := by
  obtain ⟨r, hr, ho, ht, hu, hk⟩ := h
  obtain ⟨r', hr', ho', ht', hu', hmut, _⟩ := hp.envs e r hr
  refine ⟨r', hr', ho'.trans ho, ht'.trans ht, hu'.trans hu, fun x => ?_⟩
  have := congrArg Option.isSome (hmut x)
  simp only [Option.isSome_map] at this
  rw [this]; exact hk x

/-- A loop's result in an iteration record, seen from the enclosing environment. -/
theorem StmtR.leave {W₀ W' : StoreTy} {s₀ s' : State} {env e : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}
    {Φ₀ : Flow} {decls : List (String × VarTy)} {Ψ : Fl} {J : Jumps} {sm : Summary} {c : Completion}
    (hfresh : Γ.fresh (decls.map (·.1)) = true) (hs₀ : StoreOK W₀ s₀) (h0 : FlowOK W₀ s₀ env Γ σ Φ₀)
    (hst : Step W₀ s₀ W' s' env sm []) (hir : IterRec s' env e (decls.map (·.1)))
    (hR : StmtR e (Γ.extend decls) σ Ψ J W' c s') :
    StmtR env Γ σ (Ψ.map (·.drop (decls.map (·.1)))) (J.mapFlows (·.drop (decls.map (·.1)))) W' c s' := by
  obtain ⟨r, hr, ho, ht, _, hk⟩ := hir
  have hnames : ∀ x, decls.lookup x = none → r.vars.lookup x = none := by
    intro x hx
    cases hl : r.vars.lookup x with
    | none => rfl
    | some _ =>
      obtain ⟨p, hp, hpx⟩ := List.mem_map.mp ((hk x).mp (by simp [hl]))
      have := List.lookup_eq_none_iff.mp hx p hp
      simp [hpx] at this
  have hexit : ∀ Ψ', FlowOK W' s' e (Γ.extend decls) σ Ψ' →
      FlowOK W' s' env Γ σ (Ψ'.drop (decls.map (·.1))) := fun Ψ' h =>
    FlowOK.exit hr ho ht hnames hfresh h h0 hs₀ hst.preserves hst.ext hst.newEnvs
  cases c with
  | normal =>
    cases Ψ with
    | none => exact hR.elim
    | some Ψ => exact hexit Ψ hR
  | brk l =>
    obtain ⟨Ψ', hm, hf⟩ := hR
    exact ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, hexit Ψ' hf⟩
  | cont l =>
    obtain ⟨Ψ', hm, hf⟩ := hR
    exact ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, hexit Ψ' hf⟩
  | ret v => exact hR

/-! ## The loop -/

/-- What follows the copy in an iteration of a `for` loop: the update and the next iteration. -/
def forNext (n : Nat) (e : EnvLoc) (L per : List String) (test update : Option Expr) (body : Stmt) :
    M Completion :=
  match update with
  | some u => do
    let _ ← evalExpr n e u
    forBody n e L per test update body
  | none => forBody n e L per test update body

/-- An iteration of a `for` loop after its test: the body, then the copy and what follows. -/
def forIter (n : Nat) (e : EnvLoc) (L per : List String) (test update : Option Expr) (body : Stmt) :
    M Completion := do
  let c ← evalStmt n e body
  if (!loopContinues c L) = true then pure (exitBreakable c)
  else do
    let e' ← perIterationEnv e per
    forNext n e' L per test update body

theorem forBody_succ (n : Nat) (e : EnvLoc) (L per : List String) (test update : Option Expr) (body : Stmt) :
    forBody (n + 1) e L per test update body =
      match test with
      | some c => do
        let v ← evalExpr n e c
        if (!toBoolean v) = true then pure Completion.normal else forIter n e L per test update body
      | none => forIter n e L per test update body := by
  cases test <;> cases update <;> simp only [forBody, forIter, forNext]

/-- The iterations of a `for` loop with declarations, from the state before the current
iteration's record: each iteration runs in a record holding the declared names, a `let` loop's
next one in a copy. -/
theorem safe_forDeclBody {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j)
    (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j) {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc}
    {L : List String} {init : Option ForInit} {test update : Option Expr} {body : Stmt}
    {decls : List (String × VarTy)} {per : List String} {Φh : Flow} {t f Φe Φu : Fl} {J : Jumps}
    {W₀ : StoreTy} {s₀ : State} {Φ₀ : Flow} {bs₀ : List (String × Ty)}
    (hfresh : Γ.fresh (decls.map (·.1)) = true) (hper : per = [] ∨ (per = decls.map (·.1) ∧ per ≠ []))
    (hPt : ∀ c, test = some c → FragmentExpr c) (hPu : ∀ u, update = some u → FragmentExpr u)
    (hQ : FragmentStmt body) (hdt : HasTest (Γ.extend decls) Φh test t f)
    (hdb : HasStmt ((Γ.extend decls).pushJump (.loop L)) t [] body Φe J)
    (hdu : HasUpdate (Γ.extend decls) (Fl.join Φe (J.flow (isContinue L))) update Φu)
    (hle : Fl.le (Γ.extend decls) Φu (some Φh) = true)
    (hc : (Γ.extend decls).Covers (Stmt.for init test update body).summary)
    (hs₀ : StoreOK W₀ s₀) (henv₀ : ∃ e, s₀.env? env = some e) (h0 : FlowOK W₀ s₀ env Γ σ Φ₀) :
    ∀ n ≤ k, ∀ {Wb W₁ W : StoreTy} {sb s₁ s : State} {r : EnvRec} {S₁ : Summary} {inits : List String},
    Step W₀ s₀ Wb sb env (Stmt.for init test update body).summary [] → Step Wb sb W₁ s₁ env {} [] →
    s₁.env? sb.envs.size = some r → r.outer = some env → IterRec s₁ env sb.envs.size (decls.map (·.1)) →
    W₁.envs sb.envs.size = some bs₀ → Step W₁ s₁ W s sb.envs.size S₁ inits →
    (∀ x ∈ S₁.assigned, x ∈ (Stmt.for init test update body).summary.assigned) →
    (S₁.calls = true → (Stmt.for init test update body).summary.calls = true) →
    InitIn s sb.envs.size (decls.map (·.1)) → Typed W s sb.envs.size (Γ.extend decls) σ Φh →
    Out Wb sb env (Stmt.for init test update body).summary []
      (StmtR env Γ σ ((Fl.join f (J.flow isBreak)).map (·.drop (decls.map (·.1))))
        ((J.rest (isLoopJump L)).mapFlows (·.drop (decls.map (·.1)))))
      (run (forBody n sb.envs.size L per test update body) s) := by
  generalize hS : (Stmt.for init test update body).summary = S at hc ⊢
  have hS' : S = ForInit.optSummary init ++ Expr.optSummary test ++ Expr.optSummary update ++ body.summary := by
    rw [← hS]; simp only [Stmt.summary]
  have hbodyS : (∀ x ∈ body.summary.assigned, x ∈ S.assigned) ∧ (body.summary.calls = true → S.calls = true) :=
    ⟨fun x hx => by rw [hS']; simp [hx], fun h => by rw [hS']; simp [h]⟩
  have hcovb : (Γ.extend decls).Covers body.summary := fun y hy => hc y (by rw [hS']; simp [hy])
  have hupd : ∀ u, update = some u → (Γ.extend decls).Covers u.summary ∧
      (∀ x ∈ u.summary.assigned, x ∈ S.assigned) ∧ (u.summary.calls = true → S.calls = true) := by
    intro u hu; subst hu
    exact ⟨fun y hy => hc y (by rw [hS']; simp [Expr.optSummary, hy]),
      fun x hx => by rw [hS']; simp [Expr.optSummary, hx], fun h => by rw [hS']; simp [Expr.optSummary, h]⟩
  have htst : ∀ c, test = some c → (Γ.extend decls).Covers c.summary ∧
      (∀ x ∈ c.summary.assigned, x ∈ S.assigned) ∧ (c.summary.calls = true → S.calls = true) := by
    intro c hc'; subst hc'
    exact ⟨fun y hy => hc y (by rw [hS']; simp [Expr.optSummary, hy]),
      fun x hx => by rw [hS']; simp [Expr.optSummary, hx], fun h => by rw [hS']; simp [Expr.optSummary, h]⟩
  have hSS : (∀ x ∈ (S ++ S).assigned, x ∈ S.assigned) ∧ ((S ++ S).calls = true → S.calls = true) :=
    ⟨fun x hx => by rw [Summary.append_assigned, List.mem_append] at hx; rcases hx with h | h <;> exact h,
      fun h => by rw [Summary.append_calls, Bool.or_eq_true] at h; rcases h with h | h <;> exact h⟩
  have hnd : (decls.map (·.1)).Nodup := fresh_nodup hfresh
  intro n
  induction n with
  | zero => intros; simp only [forBody, run_throw]; trivial
  | succ n ih =>
  -- the update and the next iteration, in a record entered from the base `sb`
  have tail : ∀ {Wb W₁ W : StoreTy} {sb s₁ s : State} {r : EnvRec} {S₁ : Summary} {inits : List String}
      {Φm : Flow}, Step W₀ s₀ Wb sb env S [] → Step Wb sb W₁ s₁ env {} [] →
      s₁.env? sb.envs.size = some r → r.outer = some env → IterRec s₁ env sb.envs.size (decls.map (·.1)) →
      W₁.envs sb.envs.size = some bs₀ → Step W₁ s₁ W s sb.envs.size S₁ inits →
      (∀ x ∈ S₁.assigned, x ∈ S.assigned) →
      (S₁.calls = true → S.calls = true) → InitIn s sb.envs.size (decls.map (·.1)) →
      Fl.join Φe (J.flow (isContinue L)) = some Φm → Typed W s sb.envs.size (Γ.extend decls) σ Φm →
      n + 1 ≤ k →
      Out Wb sb env S []
        (StmtR env Γ σ ((Fl.join f (J.flow isBreak)).map (·.drop (decls.map (·.1))))
          ((J.rest (isLoopJump L)).mapFlows (·.drop (decls.map (·.1)))))
        (run (forNext n sb.envs.size L per test update body) s) := by
    intro Wb W₁ W sb s₁ s r S₁ inits Φm hpre hen hn₁ hro hir hWe hin hS₁a hS₁c hinit hΦm ht hn
    have hsb : StoreOK Wb sb := hpre.ok
    have henvb : ∃ e, sb.env? env = some e := by
      obtain ⟨e, he⟩ := henv₀
      obtain ⟨e', he', _⟩ := hpre.preserves.envs env e he
      exact ⟨e', he'⟩
    cases hdu with
    | none =>
      simp only [forNext]
      rw [hΦm] at hle
      exact ih (by omega) hpre hen hn₁ hro hir hWe hin hS₁a hS₁c hinit
        (ht.next (Step.refl ht.store _ {} []) (EnvMatches.le (show EnvMatches W s _ _ σ (some Φm) from ht.flow)
          ht.store hle))
    | some hdu' =>
      rename_i u
      simp only [forNext]
      rw [hΦm] at hdu'
      obtain ⟨hcu, huS₁, huS₂⟩ := hupd _ rfl
      cases n with
      | zero => simp only [run_bind, run_evalExpr_zero]; trivial
      | succ m =>
      have ho := Out.scope hsb henvb hen hn₁ hro hin
        ((ihe (m + 1) (by omega) (hPu _ rfl) hdu' hcu ht).mono (fun _ h => h) (fun h => h)
          (fun _ h => by cases h) (fun _ _ _ _ h => h))
      refine Out.bindFrom (ho.mono (sm' := S) (fun x hx => by
          simp only [Summary.append_assigned, List.mem_append] at hx
          rcases hx with h | h
          · exact hS₁a x h
          · exact huS₁ x h) (fun h => by
          simp only [Summary.append_calls, Bool.or_eq_true] at h
          rcases h with h | h
          · exact hS₁c h
          · exact huS₂ h) (fun _ h => h) (fun _ _ _ _ h => h))
        (fun W₂ v s₂ _ ⟨hin₂, hst₂, _, _, hf₂⟩ => ?_) (fun _ h => h) (fun h => h)
      exact ih (by omega) hpre hen hn₁ hro hir hWe hin₂
        (fun x hx => by
          simp only [Summary.append_assigned, List.mem_append] at hx
          rcases hx with h | h
          · exact hS₁a x h
          · exact huS₁ x h)
        (fun h => by
          simp only [Summary.append_calls, Bool.or_eq_true] at h
          rcases h with h | h
          · exact hS₁c h
          · exact huS₂ h)
        (hinit.preserve hst₂.preserves) (ht.next hst₂ (EnvMatches.le (hf₂.val hst₂.ok) hst₂.ok hle))
  intro hn Wb W₁ W sb s₁ s r S₁ inits hpre hen hn₁ hro hir hWe hin hS₁a hS₁c hinit ht
  have hsb : StoreOK Wb sb := hpre.ok
  have henvb : ∃ e, sb.env? env = some e := by
    obtain ⟨e, he⟩ := henv₀
    obtain ⟨e', he', _⟩ := hpre.preserves.envs env e he
    exact ⟨e', he'⟩
  have sub2 : ∀ {a b : Summary}, (∀ x ∈ a.assigned, x ∈ S.assigned) → (a.calls = true → S.calls = true) →
      (∀ x ∈ b.assigned, x ∈ S.assigned) → (b.calls = true → S.calls = true) →
      (∀ x ∈ (a ++ b).assigned, x ∈ S.assigned) ∧ ((a ++ b).calls = true → S.calls = true) :=
    fun ha hca hb hcb => ⟨fun x hx => by
      rw [Summary.append_assigned, List.mem_append] at hx; rcases hx with h | h
      · exact ha x h
      · exact hb x h, fun h => by
      rw [Summary.append_calls, Bool.or_eq_true] at h; rcases h with h | h
      · exact hca h
      · exact hcb h⟩
  -- an outcome in the iteration's record, from the base
  have lift : ∀ {α : Type} {W₂ : StoreTy} {s₂ : State} {S₂ sm : Summary} {R : StoreTy → α → State → Prop}
      {o : Except Abort α × State}, Step W₁ s₁ W₂ s₂ sb.envs.size S₂ inits →
      (∀ x ∈ S₂.assigned, x ∈ S.assigned) → (S₂.calls = true → S.calls = true) →
      (∀ x ∈ sm.assigned, x ∈ S.assigned) → (sm.calls = true → S.calls = true) →
      Out W₂ s₂ sb.envs.size sm [] R o →
      Out Wb sb env S [] (fun W' a s' => Step W₁ s₁ W' s' sb.envs.size (S₂ ++ sm) inits ∧
        Step W₂ s₂ W' s' sb.envs.size sm inits ∧ R W' a s') o := by
    intro α W₂ s₂ S₂ sm R o hin₂ ha₂ hc₂ ha hc h
    have hsub := sub2 ha₂ hc₂ ha hc
    exact (Out.scope hsb henvb hen hn₁ hro hin₂ (h.mono (fun _ h => h) (fun h => h) (fun _ h => by cases h)
      (fun _ _ _ _ h => h))).mono hsub.1 hsub.2 (fun _ h => h) (fun _ _ _ _ h => h)
  -- a result of the loop in the iteration's record, from the enclosing environment
  have leave : ∀ {W' : StoreTy} {s' : State} {S' : Summary} {inits' : List String} {c : Completion} {Ψ : Fl}
      {J' : Jumps}, Step Wb sb W' s' env S [] → Step W₁ s₁ W' s' sb.envs.size S' inits' →
      StmtR sb.envs.size (Γ.extend decls) σ Ψ J' W' c s' →
      StmtR env Γ σ (Ψ.map (·.drop (decls.map (·.1)))) (J'.mapFlows (·.drop (decls.map (·.1)))) W' c s' :=
    fun hstb hsti hR => StmtR.leave hfresh hs₀ h0 (Step.trans hs₀ henv₀ hpre hstb) (hir.preserve hsti.preserves) hR
  -- the body and what follows it, from the facts the test establishes
  have rest : ∀ {W₂ : StoreTy} {s₂ : State} {S₂ : Summary} {Φb : Flow}, t = some Φb →
      Step W₁ s₁ W₂ s₂ sb.envs.size S₂ inits → (∀ x ∈ S₂.assigned, x ∈ S.assigned) →
      (S₂.calls = true → S.calls = true) → InitIn s₂ sb.envs.size (decls.map (·.1)) →
      Typed W₂ s₂ sb.envs.size (Γ.extend decls) σ Φb →
      Out Wb sb env S []
        (StmtR env Γ σ ((Fl.join f (J.flow isBreak)).map (·.drop (decls.map (·.1))))
          ((J.rest (isLoopJump L)).mapFlows (·.drop (decls.map (·.1)))))
        (run (forIter n sb.envs.size L per test update body) s₂) := by
    intro W₂ s₂ S₂ Φb hΦb hin₂ ha₂ hc₂ hinit₂ ht₂
    rw [hΦb] at hdb
    simp only [forIter]
    cases n with
    | zero => simp only [evalStmt, run_bind, run_throw]; trivial
    | succ m =>
    rw [evalStmt_succ]
    refine Out.bindFrom (lift hin₂ ha₂ hc₂ hbodyS.1 hbodyS.2 (ihs m (by omega) hQ hdb hcovb ht₂.pushJump))
      (fun W₃ c' s₃ hstb ⟨hin₃, hst₃, hR⟩ => ?_) (fun _ h => h) (fun h => h)
    have hs₃ := hst₃.ok
    have pop : ∀ j Ψ, (j, Ψ) ∈ J → isLoopJump L j = false →
        FlowOK W₃ s₃ sb.envs.size ((Γ.extend decls).pushJump (.loop L)) σ Ψ →
        StmtR sb.envs.size (Γ.extend decls) σ (Fl.join f (J.flow isBreak)) (J.rest (isLoopJump L)) W₃
          (match j with | (true, l) => .brk l | (false, l) => .cont l) s₃ := by
      intro j Ψ hm hj hf
      rcases j with ⟨_ | _, l⟩ <;> exact ⟨Ψ, List.mem_filter.mpr ⟨hm, by simp [hj]⟩, hf.popJump⟩
    cases hlc : loopContinues c' L
    · simp only [Bool.not_false, ↓reduceIte]
      rw [run_pure]
      refine ⟨W₃, hstb, leave hstb hin₃ ?_⟩
      cases c' with
      | normal => simp [loopContinues] at hlc
      | brk l =>
        obtain ⟨Ψ, hm, hf⟩ := hR
        cases l with
        | none => exact (Jumps.flow_mem (p := isBreak) hs₃ hm rfl hf.popJump).join_right _ hs₃
        | some l => exact pop _ Ψ hm (by simp [isLoopJump, isBreak, isContinue]) hf
      | cont l =>
        obtain ⟨Ψ, hm, hf⟩ := hR
        cases l with
        | none => simp [loopContinues] at hlc
        | some l =>
          simp only [loopContinues] at hlc
          have hl : l ∉ L := by simpa using hlc
          exact pop _ Ψ hm (by simp [isLoopJump, isBreak, isContinue, hl]) hf
      | ret v => exact hR
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmid : EnvMatches W₃ s₃ sb.envs.size (Γ.extend decls) σ (Fl.join Φe (J.flow (isContinue L))) := by
        cases c' with
        | normal => exact (EnvMatches.popJump hR).join_left _ hs₃
        | brk l => simp [loopContinues] at hlc
        | cont l =>
          obtain ⟨Ψ, hm, hf⟩ := hR
          have hp : isContinue L (false, l) = true := by
            cases l with
            | none => rfl
            | some l => simpa [isContinue, loopContinues] using hlc
          exact (Jumps.flow_mem hs₃ hm hp hf.popJump).join_right _ hs₃
        | ret v => simp [loopContinues] at hlc
      obtain ⟨Φm, hΦm, hfm⟩ := hmid.some_of
      have hsub₃ := sub2 ha₂ hc₂ hbodyS.1 hbodyS.2
      have hinit₃ := hinit₂.preserve hst₃.preserves
      rcases hper with hper | ⟨hper, hne⟩
      · subst hper
        rw [perIterationEnv_nil, pure_bind]
        exact tail hpre hen hn₁ hro hir hWe hin₃ hsub₃.1 hsub₃.2 hinit₃ hΦm (ht₂.next hst₃ hfm) (by omega)
      · subst hper
        obtain ⟨r₃, hr₃, ho₃, ht₃, hu₃, hk₃⟩ := hir.preserve hin₃.preserves
        obtain ⟨r₃', hr₃', hx₃⟩ := hinit₃
        rw [hr₃] at hr₃'; cases hr₃'
        have hW₃ : W₃.envs sb.envs.size = some bs₀ := (hin₃.ext.2 _ _ hWe).1
        obtain ⟨hcs, hcf⟩ := copy_typed (env := env) hs₃ hr₃ ho₃ ht₃ hu₃ hk₃ hW₃ hfm
        have hpre' : Step W₀ s₀ W₃ s₃ env S [] :=
          (Step.trans hs₀ henv₀ hpre hstb).mono hSS.1 hSS.2 (fun _ h => h)
        have hro' : (copyRec r₃ (decls.map (·.1))).outer = some env := by simp [copyRec, ho₃]
        have hir' : IterRec (s₃.pushEnv (copyRec r₃ (decls.map (·.1)))) env s₃.envs.size (decls.map (·.1)) := by
          refine ⟨_, pushEnv_env?_new, hro', rfl, rfl, fun x => ⟨fun h => ?_, fun hx => by
            simp [copyRec, lookup_copyVars hx]⟩⟩
          by_cases hx : x ∈ decls.map (·.1)
          · exact hx
          · simp [copyRec, lookup_copyVars_none hx] at h
        have hinit' : InitIn (s₃.pushEnv (copyRec r₃ (decls.map (·.1)))) s₃.envs.size (decls.map (·.1)) := by
          refine ⟨_, pushEnv_env?_new, fun x hx => ⟨{ value := (r₃.vars.lookup x).bind (·.value), mutable := true },
            by simp [copyRec, lookup_copyVars hx], ?_⟩⟩
          obtain ⟨b, hb, hbv⟩ := hx₃ x hx
          simp [hb, hbv]
        have ht' : Typed (W₃.withEnv s₃.envs.size bs₀ (W₃.shared sb.envs.size))
            (s₃.pushEnv (copyRec r₃ (decls.map (·.1)))) s₃.envs.size (Γ.extend decls) σ Φm :=
          ⟨ht₂.tvars, hcs.ok, (ht₂.library.step hst₃).step hcs, hcf, ht₂.closed,
            hcs.closures (hst₃.closures ht₂.closures), ht₂.wf⟩
        rw [run_bind, run_perIterationEnv hr₃ hne hnd (fun x hx => hx₃ x hx)]
        dsimp only
        exact (Out.of_step hsb henvb hstb (tail hpre' hcs pushEnv_env?_new hro' hir'
          (by simp [StoreTy.withEnv]) (Step.refl hcs.ok _ {} []) (fun _ h => by cases h) (fun h => by cases h)
          hinit' hΦm ht' (by omega))).mono hSS.1 hSS.2 (fun _ h => h) (fun _ _ _ _ h => h)
  rw [forBody_succ]
  cases hdt with
  | none => exact rest rfl hin hS₁a hS₁c hinit ht
  | some hdc =>
    cases n with
    | zero => simp only [run_bind, run_evalExpr_zero]; trivial
    | succ m =>
    obtain ⟨hct, htS₁, htS₂⟩ := htst _ rfl
    refine Out.bindFrom (lift hin hS₁a hS₁c htS₁ htS₂ (ihe (m + 1) (by omega) (hPt _ rfl) hdc hct ht))
      (fun W₂ v s₂ hstb ⟨hin₂, hst₂, _, _, hf₂⟩ => ?_) (fun _ h => h) (fun h => h)
    have hsub₂ := sub2 hS₁a hS₁c htS₁ htS₂
    cases hbv : toBoolean v
    · simp only [hbv, Bool.not_false, ↓reduceIte] at hf₂ ⊢
      rw [run_pure]
      exact ⟨W₂, hstb, leave (c := .normal) hstb hin₂
        (show EnvMatches W₂ s₂ _ _ σ (Fl.join f (J.flow isBreak)) from hf₂.join_left _ hst₂.ok)⟩
    · simp only [hbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf₂ ⊢
      obtain ⟨Φt, hΦt, hft⟩ := hf₂.some_of
      exact rest hΦt hin₂ hsub₂.1 hsub₂.2 (hinit.preserve hst₂.preserves) (ht.next hst₂ hft)

end JS.Types
