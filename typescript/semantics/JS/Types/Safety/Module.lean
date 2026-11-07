import JS.Types.Safety.Fuel
import JS.Types.Safety.RealmInit

/-!
# Modules

A typed module of the fragment, evaluated from the initial realm, runs its body in a record of
its own after the global one: the scope's declarations and function objects enter it typed, the
body runs typed, and its normal completion leaves every declaration initialized, so its exports
hold values of their types.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)

/-- The record a module's body runs in, after the global one, with `this` undefined. -/
def moduleRec (s : State) : EnvRec :=
  { outer := some s.globalEnv,
    thisBinding := some { value := some .undefined, functionObject := none, newTarget := .undefined } }

theorem run_evalModule {k : Nat} {m : Module} {s : State} (hv : varNames m.body = [])
    (hnd : ((lexicalNames m.body).map (·.1) ++ (functionDecls m.body).map (·.1)).Nodup)
    (hnorm : ∀ p ∈ functionDecls m.body, Logic.IsNormalFunction p.2) :
    run (evalModule k m) s = run (do
      match ← evalStmts k s.envs.size m.body with
      | .normal => pure s.envs.size
      | _ => unsupported "a module body that completes abruptly") (scopeState s (moduleRec s) m.body) := by
  have hi := run_instantiate (s := s) (r₀ := moduleRec s) rfl hnd hnorm
  simp only [evalModule, hv, List.forIn_nil]
  simp only [run_bind, Logic.run_get, Logic.run_allocEnv]
  simp only [run_pure]
  simp only [State.pushEnv, moduleRec] at hi
  rw [hi]
  rfl

/-- The context of a module before its declarations: the globals, with the bindings closures of
its body assign. -/
def moduleOuter (cw : List String) : Ctx := { moduleCtx with closureWritten := cw }

theorem nodup_keys_eq {α β : Type} {l : List (α × β)} (h : (l.map (·.1)).Nodup) {a : α} {b c : β}
    (hb : (a, b) ∈ l) (hc : (a, c) ∈ l) : b = c := by
  induction l with
  | nil => cases hb
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.mem_cons] at hb hc
    rcases hb with rfl | hb <;> rcases hc with hc | hc
    · simp only [Prod.mk.injEq] at hc; exact hc.2.symm
    · exact absurd (List.mem_map.mpr ⟨(a, c), hc, rfl⟩) h.1
    · subst hc; exact absurd (List.mem_map.mpr ⟨(a, b), hb, rfl⟩) h.1
    · exact ih h.2 hb hc

/-- A typed module of the fragment evaluates, from the initial realm, to exports of their types. -/
theorem moduleOuter_WF (cw : List String) : (moduleOuter cw).WF := by
  refine ⟨fun x vt hx => ?_, show moduleCtx.wf moduleCtx.this = true by simp [Ctx.wf, moduleCtx, Ty.freeVars],
    show moduleCtx.lookup "arguments" = none by simp [Ctx.lookup, moduleCtx, globals]⟩
  have hmem := lookup_mem_beq hx
  simp only [moduleOuter, moduleCtx, globals, List.mem_cons, List.not_mem_nil, or_false] at hmem
  show moduleCtx.wf vt.ty = true
  rcases hmem with h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp [Ctx.wf, moduleCtx, mathFields, numberFn, Ty.freeVars]

theorem globals_immutable {x : String} {vt : VarTy} (h : globals.lookup x = some vt) : vt.mutable = false := by
  have hmem := lookup_mem_beq h
  simp only [globals, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

/-- A typed module evaluates, from the initial realm, to exports of their types, in a state whose
closures run functions of the fragment. -/
theorem typed_moduleSafety {m : Module} {sig : List (String × Ty)} (hm : HasModule m sig) (k : Nat) :
    ModuleOutcome m sig ((evalModule k m).run initialState) ∧
      ∀ menv s', (evalModule k m).run initialState = (.ok menv, s') → FragmentClosures s' := by
  have hfo := hm.fragment
  obtain ⟨hs₀, hl₀, hfc₀⟩ := initial_realm
  generalize hs : initialState = s at hs₀ hl₀ hfc₀ ⊢
  cases hm with
  | mk hn hmu hfresh hdw hΓ hfun hbody hsig he hexn =>
  subst hΓ
  rename_i decls Φend
  let W₀ := realmStoreTy s
  let Γ₀ := moduleOuter (Stmt.summaries m.body).innerAssigned
  have hfresh₀ : Γ₀.fresh (decls.map (·.1)) = true := hfresh
  have hndd := fresh_nodup hfresh
  have hpairs := map_pair_eq _ _ decls _ hn hmu
  have hperm := scopeNames_perm hfo
  have hmem : ∀ x m', (x, m') ∈ scopeNames m.body → ∃ vt, decls.lookup x = some vt ∧ vt.mutable = m' := by
    intro x m' h
    rw [← hpairs] at h
    obtain ⟨⟨y, vt⟩, hy, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨vt, nodup_mem_lookup hndd hy, rfl⟩
  have hnd : ((lexicalNames m.body).map (·.1) ++ (functionDecls m.body).map (·.1)).Nodup := by
    have h1 : (scopeNames m.body).map (·.1) = decls.map (·.1) := by rw [← hpairs]; simp
    have h2 := (hperm.map (·.1)).nodup_iff.mp (h1 ▸ hndd)
    simpa [Function.comp_def] using h2
  have hlex : ∀ x m', (x, m') ∈ lexicalNames m.body → ∃ vt, decls.lookup x = some vt ∧ vt.mutable = m' :=
    fun x m' h => hmem x m' (hperm.mem_iff.mpr (List.mem_append_left _ h))
  have hdecl : ∀ x vt, decls.lookup x = some vt →
      x ∈ (lexicalNames m.body).map (·.1) ∨ x ∈ (functionDecls m.body).map (·.1) := by
    intro x vt hx
    have hsn : (x, vt.mutable) ∈ scopeNames m.body := by
      rw [← hpairs]; exact List.mem_map.mpr ⟨(x, vt), lookup_mem hx, rfl⟩
    rcases List.mem_append.mp (hperm.mem_iff.mp hsn) with h | h
    · exact .inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      exact .inr (List.mem_map.mpr ⟨p, hp, he.1⟩)
  have hfd : ∀ p ∈ functionDecls m.body, ∃ vt, decls.lookup p.1 = some vt ∧
      HasFunction (Γ₀.extend decls) p.2 vt.ty := by
    intro p hp
    obtain ⟨vt, hvt, _⟩ := hmem p.1 false
      (hperm.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    exact ⟨vt, hvt, hfun p.1 p.2 vt (functionDecls_mem hp)
      (show (Γ₀.extend decls).lookup p.1 = some vt by rw [Ctx.extend_lookup, hvt]; rfl)⟩
  have hnorm := fun p hp => functionDecls_fragment hfo (p := p) hp
  have hcov : Γ₀.Covers (Stmt.summaries m.body) := fun _ h => h
  rw [show (evalModule k m).run s = run (evalModule k m) s from rfl,
    run_evalModule (varNames_nil hfo) hnd (fun p hp => (hnorm p hp).1)]
  -- the global environment
  obtain ⟨_, g, hg, hgb⟩ := hs₀.envs _ _ hl₀.globalTy
  have hglt := Logic.lt_of_env? hg
  have hwf₀ : Logic.EnvWF s s.envs.size (moduleRec s) := by
    refine ⟨fun o ho => by cases ho; exact hglt, fun _ h => by simp [moduleRec] at h, fun b hb => ?_⟩
    simp only [moduleRec, Option.some.injEq] at hb
    subst hb
    refine ⟨fun v hv => ?_, fun f hf => ?_, trivial⟩
    · simp only [Option.some.injEq] at hv; subst hv; trivial
    · simp at hf
  have hthis : ∃ v, ThisIs (s.pushEnv (scopeRec (moduleRec s) s.objs.size m.body)) s.envs.size v ∧
      ValueHasType W₀ v (Γ₀.this.subst []) :=
    ⟨.undefined, .here pushEnv_env?_new rfl rfl, by simp [Γ₀, moduleOuter, moduleCtx, ValueHasType]⟩
  have hvars : ∀ x vt, Γ₀.lookup x = some vt → ∃ l b bs, BindingAt s s.globalEnv x l b ∧ W₀.envs l = some bs ∧
      (x, vt.ty.subst []) ∈ bs ∧ (vt.mutable = true → b.mutable = true) ∧
      (∀ v, b.value = some v → ∀ t, ({} : Flow).typeOf Γ₀ x = some t → ValueHasType W₀ v (t.subst [])) ∧
      (Γ₀.stable x = true → x ∉ W₀.shared l) ∧
      (vt.mutable = true → x ∈ Γ₀.closureWritten → x ∈ W₀.shared l) := by
    intro x vt hx
    have hx' : globals.lookup x = some vt := hx
    obtain ⟨b, hb, _⟩ := hl₀.globalInit x vt hx'
    have hmemb : (x, vt.ty) ∈ globals.map fun xv => (xv.1, xv.2.ty) :=
      List.mem_map.mpr ⟨(x, vt), lookup_mem_beq hx', rfl⟩
    have hmut := globals_immutable hx'
    refine ⟨s.globalEnv, b, _, hb, hl₀.globalTy, by simpa using hmemb, ?_, ?_, ?_, ?_⟩
    · intro h; rw [hmut] at h; cases h
    rotate_left
    · intro _; simp [W₀, realmStoreTy]
    · intro h; rw [hmut] at h; cases h
    intro v hv t ht
    simp only [Flow.typeOf, hx] at ht
    cases ht
    obtain ⟨b', hb', hv'⟩ := hgb x vt.ty hmemb
    obtain ⟨_, e, he', hbe⟩ := hb
    rw [hg] at he'
    cases he'
    rw [hb'] at hbe
    cases hbe
    simpa using hv' v hv
  have hscope : ∀ y l bs t, Resolves s s.globalEnv y l → W₀.envs l = some bs → (y, t) ∈ bs →
      (Γ₀.lookup y).isSome = true := by
    intro y l bs t _ hl hm
    simp only [W₀, realmStoreTy] at hl
    split at hl
    · cases hl
      obtain ⟨xv, hxv, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, _⟩ := he
      show (globals.lookup xv.1).isSome = true
      exact List.lookup_isSome_iff.mpr ⟨xv, hxv, by simp⟩
    · cases hl
  have hΓwf : (Γ₀.extend decls).WF := (moduleOuter_WF _).extend hdw (fresh_arguments hfresh)
  obtain ⟨hen, hflow⟩ := scope_entry (r₀ := moduleRec s) (env := s.globalEnv) (Γ := Γ₀) (σ := [])
    (Φ := ({} : Flow)) (body := m.body) (decls := decls)
    (Ψ := (Flow.declare {} ((lexicalNames m.body).map (·.1))).capture
      (Stmt.summaries (m.body.filter (· matches .funDecl ..))).inner)
    hs₀ hl₀ ⟨g, hg⟩ rfl rfl hwf₀ rfl (fun _ h => by cases h) hΓwf hfresh₀ hlex hdecl hfd hnd hnorm
    (fun p hp => covers_functionDecls hcov hp) hdw hvars hscope (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) hthis rfl rfl
  have ht₁ : Typed _ (scopeState s (moduleRec s) m.body) s.envs.size (Γ₀.extend decls) []
      ((Flow.declare {} ((lexicalNames m.body).map (·.1))).capture
        (Stmt.summaries (m.body.filter (· matches .funDecl ..))).inner) :=
    have hclosed : Closed [] := fun _ h => by cases h
    ⟨rfl, hen.ok, hl₀.step hen, hflow, hclosed, hen.closures hfc₀, hΓwf⟩
  have hd : DeclaredIn (scopeState s (moduleRec s) m.body) s.envs.size (lexNames m.body) := by
    refine ⟨_, scopeState_env?_new, fun x hx => ?_⟩
    obtain ⟨⟨x', m'⟩, hxm, rfl⟩ := List.mem_map.mp hx
    simp [scopeRec_lexical hnd hxm]
  have hfnInit : InitIn (scopeState s (moduleRec s) m.body) s.envs.size ((functionDecls m.body).map (·.1)) := by
    refine ⟨_, scopeState_env?_new, fun x hx => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨_, scopeRec_fn hnd i hi, rfl⟩
  have ho := safe_stmts (k := k) (fun j _ => (fragment_safe j).1) (fun j _ => (fragment_safe j).2.1) (n := k)
    (Nat.le_succ k) hfo hbody hcov hd ht₁
  rw [run_bind]
  generalize run (evalStmts k s.envs.size m.body) (scopeState s (moduleRec s) m.body) = r at ho ⊢
  rcases r with ⟨res, s'⟩
  cases res with
  | error a =>
    refine ⟨?_, fun _ _ h => by cases h⟩
    cases a with
    | throw _ => trivial
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported _ => exact ho
  | ok c =>
  obtain ⟨W', hst, hR, hI⟩ := ho
  cases c with
  | brk l => obtain ⟨_, hm, _⟩ := hR; cases hm
  | cont l => obtain ⟨_, hm, _⟩ := hR; cases hm
  | ret v => exact absurd hR.2 (by simp [Ctx.extend, moduleCtx, ValueHasType])
  | normal =>
  dsimp only
  refine ⟨⟨W', hst.ok, (hl₀.step hen).step hst, fun e l t hel het => ?_⟩, fun _ _ h => ?_⟩
  rotate_left
  · cases h; exact hst.closures (hen.closures hfc₀)
  rw [hsig] at het
  obtain ⟨⟨e', l'⟩, hel', heq⟩ := List.mem_map.mp het
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hll : l' = l := nodup_keys_eq hexn hel' hel
  subst hll
  obtain ⟨vt, hvm⟩ : ∃ vt, (l', vt) ∈ decls := by simpa using List.all_eq_true.mp he _ hel
  have hvt := nodup_mem_lookup hndd hvm
  rw [hvt]
  have hinit : InitIn s' s.envs.size [l'] := by
    rcases hdecl l' vt hvt with hx | hx
    · obtain ⟨e₁, he₁, hx₁⟩ := hI rfl
      exact ⟨e₁, he₁, fun y hy => by simp at hy; subst hy; exact hx₁ _ hx⟩
    · obtain ⟨e₁, he₁, hx₁⟩ := hfnInit.preserve hst.preserves
      exact ⟨e₁, he₁, fun y hy => by simp at hy; subst hy; exact hx₁ _ hx⟩
  obtain ⟨e₁, he₁, hx₁⟩ := hinit
  obtain ⟨b, hb, hbv⟩ := hx₁ l' (by simp)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hbv
  refine ⟨b, v, ⟨.here he₁ (by simp [hb]), e₁, he₁, hb⟩, hv, ?_⟩
  have hW₁ : ((W₀.withEnv s.envs.size (blockTy [] decls) (blockShared Γ₀ decls)).withFns [] decls s.objs.size
      (functionDecls m.body)).envs s.envs.size = some (blockTy [] decls) := by
    rw [(withFns_envs _ _ _).1]; simp [StoreTy.withEnv]
  obtain ⟨hW', _⟩ := hst.ext.2 _ _ hW₁
  obtain ⟨_, e₂, he₂, hty⟩ := hst.ok.envs _ _ hW'
  rw [he₁] at he₂
  cases he₂
  obtain ⟨b', hb', hbt⟩ := hty l' (vt.ty.subst []) (List.mem_map.mpr ⟨(l', vt), lookup_mem hvt, rfl⟩)
  rw [hb] at hb'
  cases hb'
  simpa using hbt v hv

/-- Every module the checker accepts evaluates, from the initial realm, without reaching an
unmodelled case, to exports of their types. -/
theorem moduleSafety : ModuleSafety := fun _ _ hm k => (typed_moduleSafety hm k).1

end JS.Types
