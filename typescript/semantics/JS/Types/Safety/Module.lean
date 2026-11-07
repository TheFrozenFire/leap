import JS.Types.Safety.Fuel
import JS.Types.Safety.RealmInit
import JS.Logic.Module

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

/-- Linking the program of a module without requests: its environment record after the global
one, with the module's instantiated scope. -/
theorem run_link_module {k : Nat} {file : String} {m : Module} {s : State}
    (hreq : m.requests = []) (himp : m.imports = []) (hind : m.indirectExports = [])
    (hv : varNames m.body = [])
    (hnd : ((lexicalNames m.body).map (·.1) ++ (functionDecls m.body).map (·.1)).Nodup)
    (hnorm : ∀ p ∈ functionDecls m.body, Logic.IsNormalFunction p.2) :
    run (do loadProgram ⟨[⟨file, m, []⟩]⟩; link (k + 1) 0) s =
      (.ok (), { scopeState s (moduleRec s) m.body with modules := #[{ source := m, loaded := [], status := .linked, environment := some s.envs.size }] }) := by
  have hi := run_instantiate (s := { s with modules := #[{ source := m, loaded := [], status := .linking, environment := some s.envs.size }] }) (r₀ := moduleRec s) rfl hnd hnorm
  have hi' : run (instantiateLexical s.envs.size m.body) { s with envs := s.envs.push ⟨[], some s.globalEnv, some ⟨some .undefined, none, .undefined⟩, [], []⟩, modules := #[{ source := m, loaded := [], status := .linking, environment := some s.envs.size }] } = (.ok (), scopeState { s with modules := #[{ source := m, loaded := [], status := .linking, environment := some s.envs.size }] } (moduleRec s) m.body) := hi
  simp [loadProgram, link, innerModuleLinking, initializeEnvironment, moduleEnvironment, getModule,
    modifyModule, setModule, importedModule, hreq, himp, hind, hv, run_bind, Logic.run_get, Logic.run_allocEnv,
    Logic.run_map, Logic.run_tryCatch, hi', scopeState]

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

/-! ## The promise of the evaluation -/

theorem StoreOK.objs_none_of_le {W : StoreTy} {s : State} (hs : StoreOK W s) {l : Loc}
    (hl : s.objs.size ≤ l) : W.objs l = none := by
  cases h : W.objs l with
  | none => rfl
  | some d => obtain ⟨o, ho, _⟩ := hs.objs l d h; exact absurd (Logic.lt_of_obj? ho) (by lomega)

/-- The objects of the promise capability of a module's evaluation at `n`, pending. -/
structure CapabilityAt (s : State) (n : Nat) : Prop where
  promise : s.obj? n = some (Logic.promiseObj s.intrinsics .pending)
  record : s.obj? (n + 1) = some (Logic.alreadyResolvedObj false)
  resolve : s.obj? (n + 2) = some (Logic.resolvingObj s.intrinsics (.promiseResolve n (n + 1)))
  reject : s.obj? (n + 3) = some (Logic.resolvingObj s.intrinsics (.promiseReject n (n + 1)))

/-- Settling the promise of the evaluation, which the store typing does not type, keeps the state
typed. -/
theorem settle_typed {W : StoreTy} {s : State} {n : Nat} {st : PromiseState} (hs : StoreOK W s)
    (hl : LibraryOK W s) (hfc : FragmentClosures s) (hc : CapabilityAt s n)
    (hw : W.objs n = none) (hw₁ : W.objs (n + 1) = none) (hlib : n ∉ libraryObjects s)
    (hlib₁ : n + 1 ∉ libraryObjects s) (hne : s.intrinsics.objectPrototype ≠ n)
    (hne₁ : s.intrinsics.objectPrototype ≠ n + 1) (hpp : s.intrinsics.promisePrototype < n) :
    let s₁ : State := { s with objs := s.objs.set! (n + 1) (Logic.alreadyResolvedObj true) }
    let τ : State := { s₁ with objs := s₁.objs.set! n (Logic.promiseObj s.intrinsics st) }
    StoreOK W τ ∧ LibraryOK W τ ∧ FragmentClosures τ := by
  intro s₁ τ
  have hkr : KindGrows (Logic.alreadyResolvedObj false).kind (Logic.alreadyResolvedObj true).kind :=
    .inr (.inr (.inr ⟨by simp [Logic.alreadyResolvedObj], by simp [Logic.alreadyResolvedObj],
      by simp [Logic.alreadyResolvedObj], by simp [Logic.alreadyResolvedObj]⟩))
  have hkp : KindGrows (Logic.promiseObj s.intrinsics .pending).kind (Logic.promiseObj s.intrinsics st).kind :=
    .inr (.inr (.inr ⟨by simp [Logic.promiseObj], by simp [Logic.promiseObj], by simp [Logic.promiseObj],
      by simp [Logic.promiseObj]⟩))
  have hwfr : Logic.ObjWF s (n + 1) (Logic.alreadyResolvedObj true) :=
    ⟨fun _ h => by simp [Logic.alreadyResolvedObj] at h, fun _ h => by simp [Logic.alreadyResolvedObj] at h, trivial⟩
  have hs₁ : StoreOK W s₁ :=
    setObj_storeOK hc.record hkr hs hl.toRealmOK hne₁ (fun d h => by rw [hw₁] at h; cases h) hwfr
  have hl₁ : LibraryOK W s₁ := hl.setObj_other hc.record (fun b h => by simp [Logic.alreadyResolvedObj] at h) hlib₁
  have hfc₁ : FragmentClosures s₁ := (setObj_closuresFrom hc.record hkr).fragment hfc
  have hp₁ : s₁.obj? n = some (Logic.promiseObj s.intrinsics .pending) := by
    rw [setObj_obj?_ne (show n ≠ n + 1 by omega)]; exact hc.promise
  have hwfp : Logic.ObjWF s₁ n (Logic.promiseObj s.intrinsics st) :=
    ⟨fun q h => by simp [Logic.promiseObj] at h; subst h; exact hpp, fun _ h => by simp [Logic.promiseObj] at h,
      trivial⟩
  exact ⟨setObj_storeOK hp₁ hkp hs₁ hl₁.toRealmOK hne (fun d h => by rw [hw] at h; cases h) hwfp,
    hl₁.setObj_other hp₁ (fun b h => by simp [Logic.promiseObj] at h) hlib,
    (setObj_closuresFrom hp₁ hkp).fragment hfc₁⟩

/-- After the body: the module's record updated and the promise of the evaluation settled, the
state stays typed and keeps its bindings. -/
theorem finish_typed {W : StoreTy} {s₁ : State} {n : Nat} (ms : Array ModuleRecord) (st : PromiseState)
    (hs : StoreOK W s₁) (hl : LibraryOK W s₁) (hfc : FragmentClosures s₁) (hcap : CapabilityAt s₁ n)
    (hw : W.objs n = none) (hw₁ : W.objs (n + 1) = none) (hlib : ∀ l ∈ libraryObjects s₁, l < n)
    (hpp : s₁.intrinsics.promisePrototype < n) :
    let σE : State := { s₁ with modules := ms }
    let objsτ := (σE.objs.set! (n + 1) (Logic.alreadyResolvedObj true)).set! n (Logic.promiseObj s₁.intrinsics st)
    let τ : State := { σE with objs := objsτ }
    StoreOK W τ ∧ LibraryOK W τ ∧ FragmentClosures τ ∧
      ∀ env x l b, BindingAt s₁ env x l b → BindingAt τ env x l b := by
  intro σE objsτ τ
  have hg : Grows s₁ σE := ⟨fun _ => rfl, fun _ _ h => h, Nat.le_refl _, rfl, rfl, rfl⟩
  have hc : Logic.CellsWF σE :=
    ⟨fun l o h => Logic.ObjWF.mono (s := s₁) (Nat.le_refl _) (Nat.le_refl _) (hs.cells.objs l o h),
      fun e r h => Logic.EnvWF.mono (s := s₁) (Nat.le_refl _) (hs.cells.envs e r h)⟩
  have hcE : CapabilityAt σE n := ⟨hcap.promise, hcap.record, hcap.resolve, hcap.reject⟩
  have hnl : n ∉ libraryObjects σE := fun h => Nat.lt_irrefl _ (hlib n h)
  have hnl₁ : n + 1 ∉ libraryObjects σE := fun h => by have := hlib (n + 1) h; lomega
  have hop : s₁.intrinsics.objectPrototype < n := hlib _ (by simp [libraryObjects])
  obtain ⟨h₁, h₂, h₃⟩ := settle_typed (st := st) (hg.storeOK hs hc) (hl.grows hg) (fun l o c h hk => hfc l o c h hk)
    hcE hw hw₁ hnl hnl₁ (Nat.ne_of_lt hop) (show s₁.intrinsics.objectPrototype ≠ n + 1 by lomega) hpp
  refine ⟨h₁, h₂, h₃, fun env x l b hb => ?_⟩
  exact setObj_binding.mpr (setObj_binding.mpr (hg.binding hb))

/-- The program of a typed module evaluates, from the initial realm, to exports of their types, in
a state whose closures run functions of the fragment. -/
theorem typed_moduleSafety {m : Module} {sig : List (String × Ty)} (hm : HasModule m sig) (file : String)
    (k : Nat) :
    ModuleOutcome m sig ((evalProgram k ⟨[⟨file, m, []⟩]⟩).run initialState) ∧
      ∀ v s', (evalProgram k ⟨[⟨file, m, []⟩]⟩).run initialState = (.ok v, s') → FragmentClosures s' := by
  have hfo := hm.fragment
  obtain ⟨hs₀, hl₀, hfc₀⟩ := initial_realm
  generalize hs : initialState = s at hs₀ hl₀ hfc₀ ⊢
  cases hm with
  | mk hreq himp hind hstar hsusp hn hmu hfresh hdw hΓ hfun hbody hsig he hexn =>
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
    hs₀ hl₀ ⟨g, hg⟩ rfl rfl rfl hwf₀ rfl (fun _ h => by cases h) hΓwf hfresh₀ hlex hdecl hfd hnd hnorm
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
  have hclosed : Closed [] := fun _ h => by cases h
  show ModuleOutcome m sig (run (evalProgram k ⟨[⟨file, m, []⟩]⟩) s) ∧
    ∀ v s', run (evalProgram k ⟨[⟨file, m, []⟩]⟩) s = (.ok v, s') → FragmentClosures s'
  rcases k with _ | _ | j
  · have h0 : (run (evalProgram 0 ⟨[⟨file, m, []⟩]⟩) s).1 = .error .outOfFuel := by
      simp [evalProgram, loadProgram, link, innerModuleLinking, run_bind, Logic.run_tryCatch, Logic.run_map]
    rcases hr : run (evalProgram 0 ⟨[⟨file, m, []⟩]⟩) s with ⟨res, s'⟩
    rw [hr] at h0
    cases h0
    exact ⟨trivial, fun _ _ h' => by cases h'⟩
  · have hl := run_link_module (k := 0) (s := s) (file := file) hreq himp hind (varNames_nil hfo) hnd
      (fun p hp => (hnorm p hp).1)
    have hprog : evalProgram (0 + 1) ⟨[⟨file, m, []⟩]⟩ =
        (do loadProgram ⟨[⟨file, m, []⟩]⟩; link (0 + 1) 0) >>= fun _ => evaluate (0 + 1) 0 := by
      simp [evalProgram, bind_assoc]
    have h1 : (run (evalProgram (0 + 1) ⟨[⟨file, m, []⟩]⟩) s).1 = .error .outOfFuel := by
      rw [hprog, run_bind, hl]
      simp [evaluate, innerModuleEvaluation, executeModule, getModule, modifyModule, setModule,
        importedModule, hreq, hsusp, run_bind, Logic.run_get, Logic.run_map, Logic.run_tryCatch,
        Logic.run_newIntrinsicPromiseCapability, Logic.capabilityState]
    rcases hr : run (evalProgram (0 + 1) ⟨[⟨file, m, []⟩]⟩) s with ⟨res, s'⟩
    rw [hr] at h1
    cases h1
    exact ⟨trivial, fun _ _ h' => by cases h'⟩
  · have hl := run_link_module (k := j + 1) (s := s) (file := file) hreq himp hind (varNames_nil hfo) hnd
      (fun p hp => (hnorm p hp).1)
    have hprog : evalProgram (j + 1 + 1) ⟨[⟨file, m, []⟩]⟩ =
        (do loadProgram ⟨[⟨file, m, []⟩]⟩; link (j + 1 + 1) 0) >>= fun _ => evaluate (j + 1 + 1) 0 := by
      simp [evalProgram, bind_assoc]
    rw [hprog, run_bind, hl]
    generalize hX : scopeState s (moduleRec s) m.body = X at hen hflow ht₁ hd hfnInit ⊢
    let objsρ := (((X.objs.push (Logic.promiseObj X.intrinsics .pending)).push (Logic.alreadyResolvedObj false)).push (Logic.resolvingObj X.intrinsics (.promiseResolve X.objs.size (X.objs.size + 1)))).push (Logic.resolvingObj X.intrinsics (.promiseReject X.objs.size (X.objs.size + 1)))
    let recρ : ModuleRecord := { source := m, loaded := [], status := .evaluating, environment := some s.envs.size, topLevelCapability := some (Logic.capabilityAt X.objs.size) }
    let ρ : State := { X with objs := objsρ, modules := #[recρ] }
    -- the state the body runs in: the capability's objects pushed, the module evaluating
    have hXs : s.objs.size ≤ X.objs.size := hen.preserves.objs_size
    have hXi : X.intrinsics = s.intrinsics := hen.preserves.intrinsics
    have hpp₀ : s.intrinsics.promisePrototype < s.objs.size := by
      rw [← hs]; exact Logic.world_initialState.realm.promisePrototype
    have hfp : X.intrinsics.functionPrototype < X.objs.size := ht₁.library.functionPrototype_lt
    let t₁ : State := { X with objs := X.objs.push (Logic.promiseObj X.intrinsics .pending) }
    let t₂ : State := { t₁ with objs := t₁.objs.push (Logic.alreadyResolvedObj false) }
    let t₃ : State := { t₂ with objs := t₂.objs.push (Logic.resolvingObj X.intrinsics (.promiseResolve X.objs.size (X.objs.size + 1))) }
    let t₄ : State := { t₃ with objs := t₃.objs.push (Logic.resolvingObj X.intrinsics (.promiseReject X.objs.size (X.objs.size + 1))) }
    have hgm : Grows t₄ ρ := ⟨fun _ => rfl, fun _ _ h => h, Nat.le_refl _, rfl, rfl, rfl⟩
    have hgρ : Grows X ρ :=
      (((Grows.push X _).trans (Grows.push t₁ _)).trans ((Grows.push t₂ _).trans (Grows.push t₃ _))).trans hgm
    have hresolving : ∀ (t : State) (c : BuiltinClosure) (l : Loc), X.objs.size < l →
        Logic.ObjWF t l (Logic.resolvingObj X.intrinsics c) := by
      intro t c l hl
      refine ⟨fun q hq => ?_, fun kp hkp => ?_, trivial⟩
      · simp only [Logic.resolvingObj, Option.some.injEq] at hq; subst hq; exact Nat.lt_trans hfp hl
      · simp only [Logic.resolvingObj, List.mem_cons, List.mem_nil_iff, or_false] at hkp
        rcases hkp with rfl | rfl <;> trivial
    have hc₁ : Logic.CellsWF t₁ := ht₁.store.cells.pushObj ⟨fun q hq => by
      simp only [Logic.promiseObj, Option.some.injEq] at hq; subst hq; rw [hXi]; exact Nat.lt_of_lt_of_le hpp₀ hXs,
      fun _ h => by simp [Logic.promiseObj] at h, trivial⟩
    have hc₂ : Logic.CellsWF t₂ := hc₁.pushObj ⟨fun q hq => by simp [Logic.alreadyResolvedObj] at hq,
      fun _ h => by simp [Logic.alreadyResolvedObj] at h, trivial⟩
    have hc₃ : Logic.CellsWF t₃ := hc₂.pushObj (hresolving _ _ _ (by simp only [t₂, t₁, Array.size_push]; omega))
    have hc₄ : Logic.CellsWF t₄ := hc₃.pushObj (hresolving _ _ _ (by simp only [t₃, t₂, t₁, Array.size_push]; omega))
    have hcρ : Logic.CellsWF ρ :=
      ⟨fun l o h => Logic.ObjWF.mono (s := t₄) (Nat.le_refl _) (Nat.le_refl _) (hc₄.objs l o h),
        fun e r h => Logic.EnvWF.mono (s := t₄) (Nat.le_refl _) (hc₄.envs e r h)⟩
    have hclρ : ClosuresFrom X ρ := by
      have h₁ := ClosuresFrom.push X (Logic.promiseObj X.intrinsics .pending) (fun c h => by simp [Logic.promiseObj] at h)
      have h₂ := ClosuresFrom.push t₁ (Logic.alreadyResolvedObj false) (fun c h => by simp [Logic.alreadyResolvedObj] at h)
      have h₃ := ClosuresFrom.push t₂ (Logic.resolvingObj X.intrinsics (.promiseResolve X.objs.size (X.objs.size + 1))) (fun c h => by simp [Logic.resolvingObj] at h)
      have h₄ := ClosuresFrom.push t₃ (Logic.resolvingObj X.intrinsics (.promiseReject X.objs.size (X.objs.size + 1))) (fun c h => by simp [Logic.resolvingObj] at h)
      intro l o c h hc
      obtain ⟨o₃, h₃', hc₃⟩ := h₄ l o c h hc
      obtain ⟨o₂, h₂', hc₂⟩ := h₃ l o₃ c h₃' hc₃
      obtain ⟨o₁, h₁', hc₁⟩ := h₂ l o₂ c h₂' hc₂
      exact h₁ l o₁ c h₁' hc₁
    have htρ : Typed _ ρ s.envs.size (Γ₀.extend decls) []
        ((Flow.declare {} ((lexicalNames m.body).map (·.1))).capture
          (Stmt.summaries (m.body.filter (· matches .funDecl ..))).inner) :=
      ⟨rfl, hgρ.storeOK ht₁.store hcρ, ht₁.library.grows hgρ, hgρ.flowOK ht₁.flow, hclosed,
        hclρ.fragment ht₁.closures, ht₁.wf⟩
    have hdρ : DeclaredIn ρ s.envs.size (lexNames m.body) := hd
    have hfnρ : InitIn ρ s.envs.size ((functionDecls m.body).map (·.1)) := hfnInit
    have ho := safe_stmts (k := j) (fun i _ => (fragment_safe i).1) (fun i _ => (fragment_safe i).2.1) (n := j)
      (Nat.le_succ j) hfo hbody hcov hdρ htρ
    rcases hr : run (evalStmts j s.envs.size m.body) ρ with ⟨res, s₁⟩
    rw [hr] at ho
    have hr' := hr
    simp only [ρ, objsρ, recρ] at hr'
    simp [evaluate, innerModuleEvaluation, executeModule, getModule, modifyModule, setModule,
      importedModule, hreq, hsusp, run_bind, Logic.run_get, Logic.run_map, Logic.run_tryCatch,
      Logic.run_newIntrinsicPromiseCapability, Logic.capabilityState, hr']
    -- the capability's objects, which the store typing does not type
    have hcapρ : CapabilityAt ρ X.objs.size := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ρ, objsρ, State.obj?, Array.getElem?_push, Array.size_push]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial]
      · rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
      · rw [if_neg (by omega), if_pos trivial]
      · rw [if_pos trivial]
    let W₁ := (W₀.withEnv s.envs.size (blockTy [] decls) (blockShared Γ₀ decls)).withFns [] decls s.objs.size
      (functionDecls m.body)
    have hWn : ∀ i, X.objs.size ≤ i → W₁.objs i = none := fun i hi => ht₁.store.objs_none_of_le hi
    have hlib₀ : ∀ l ∈ libraryObjects s, l < s.objs.size := by
      intro l hl
      simp only [libraryObjects, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨o, ho, _⟩ := hl₀.objectProto; exact Logic.lt_of_obj? ho
      · obtain ⟨o, ho, _⟩ := hl₀.arrayProto; exact Logic.lt_of_obj? ho
      · obtain ⟨o, ho, _⟩ := hl₀.stringProto; exact Logic.lt_of_obj? ho
      · obtain ⟨o, ho, _⟩ := hl₀.arrayIterProto; exact Logic.lt_of_obj? ho
      · obtain ⟨o, ho, _⟩ := hl₀.iterProto; exact Logic.lt_of_obj? ho
      · obtain ⟨o, ho, _⟩ := hl₀.stringIterProto; exact Logic.lt_of_obj? ho
    -- the state after the body: the store typing, the capability's objects untyped and unchanged
    have after : ∀ {W' : StoreTy} {s₁ : State} {sm : Summary} {inits : List String},
        Step W₁ ρ W' s₁ s.envs.size sm inits →
        s₁.modules = #[recρ] ∧ s₁.intrinsics = s.intrinsics ∧ CapabilityAt s₁ X.objs.size ∧
          W'.objs X.objs.size = none ∧ W'.objs (X.objs.size + 1) = none ∧
          (∀ l ∈ libraryObjects s₁, l < X.objs.size) ∧ s₁.intrinsics.promisePrototype < X.objs.size := by
      intro W' s₁ sm inits hst
      have hi₁ : s₁.intrinsics = s.intrinsics := hst.preserves.intrinsics.trans hXi
      have keep : ∀ l o, ρ.obj? l = some o → X.objs.size ≤ l → s₁.obj? l = some o := fun l o h hl =>
        keep_obj hst.preserves h (fun d hd => by rw [hWn l hl] at hd; cases hd)
      have hnew : ∀ i, X.objs.size ≤ i → i < X.objs.size + 4 → W'.objs i = none := by
        intro i hi hi'
        cases h : W'.objs i with
        | none => rfl
        | some d =>
          exfalso
          have := (hst.newObjs i d h (hWn i hi)).1
          simp only [ρ, objsρ, Array.size_push] at this
          omega
      have hcapX : X.intrinsics = s₁.intrinsics := hXi.trans hi₁.symm
      refine ⟨hst.preserves.modules, hi₁, ⟨?_, ?_, ?_, ?_⟩, hnew _ (Nat.le_refl _) (by omega),
        hnew _ (by omega) (by omega), fun l hl => ?_, ?_⟩
      · rw [← hcapX]; exact keep _ _ hcapρ.promise (Nat.le_refl _)
      · exact keep _ _ hcapρ.record (by omega)
      · rw [← hcapX]; exact keep _ _ hcapρ.resolve (by omega)
      · rw [← hcapX]; exact keep _ _ hcapρ.reject (by omega)
      · have : libraryObjects s₁ = libraryObjects s := by simp [libraryObjects, hi₁]
        rw [this] at hl
        exact Nat.lt_of_lt_of_le (hlib₀ l hl) hXs
      · rw [hi₁]; exact Nat.lt_of_lt_of_le hpp₀ hXs
    rcases res with a | c
    · cases a with
      | throw v =>
        obtain ⟨W', hst, hv⟩ := ho
        obtain ⟨hm₁, hi₁, hcap₁, hw, hw₁, hlibs, hpp₁⟩ := after hst
        have hrej : ∀ ms : Array ModuleRecord,
            run (callValue (callFunction (j + 1 + 1)) (.object (X.objs.size + 3)) .undefined [v]) { s₁ with modules := ms } =
              (.ok .undefined, { ({ s₁ with modules := ms } : State) with objs := (s₁.objs.set! (X.objs.size + 1) (Logic.alreadyResolvedObj true)).set! X.objs.size (Logic.promiseObj s₁.intrinsics (.rejected v)) }) :=
          fun ms => Logic.run_reject_capability hcap₁.promise hcap₁.record hcap₁.reject
        simp [hm₁, recρ, getModule, modifyModule, setModule, run_bind, Logic.run_get, Logic.run_map,
          Logic.capabilityAt, hrej]
        obtain ⟨h₁, h₂, h₃, -⟩ := finish_typed (n := X.objs.size) #[{ source := m, loaded := [], status := .evaluated, environment := some s.envs.size, evaluationError := some v, topLevelCapability := some (Logic.capabilityAt X.objs.size) }] (.rejected v) hst.ok (htρ.library.step hst) (hst.closures htρ.closures) hcap₁ hw hw₁ hlibs hpp₁
        refine ⟨⟨W', h₁, h₂, fun h => by simp at h⟩, fun _ _ h => ?_⟩
        cases h
        simp only [Logic.capabilityAt, Array.set!_eq_setIfInBounds] at h₃
        exact fun ho hk => h₃ _ _ _ ho hk
      | outOfFuel => simp; trivial
      | limit _ => simp; trivial
      | unsupported _ => exact absurd ho id
    · obtain ⟨W', hst, hR, hI⟩ := ho
      cases c with
      | brk l => obtain ⟨_, hm, _⟩ := hR; cases hm
      | cont l => obtain ⟨_, hm, _⟩ := hR; cases hm
      | ret v => exact absurd hR.2 (by simp [Ctx.extend, moduleCtx, ValueHasType])
      | normal =>
        obtain ⟨hm₁, hi₁, hcap₁, hw, hw₁, hlibs, hpp₁⟩ := after hst
        have hres : ∀ ms : Array ModuleRecord,
            run (callValue (callFunction (j + 1 + 1)) (.object (X.objs.size + 2)) .undefined [.undefined]) { s₁ with modules := ms } =
              (.ok .undefined, { ({ s₁ with modules := ms } : State) with objs := (s₁.objs.set! (X.objs.size + 1) (Logic.alreadyResolvedObj true)).set! X.objs.size (Logic.promiseObj s₁.intrinsics (.fulfilled .undefined)) }) :=
          fun ms => Logic.run_resolve_capability hcap₁.promise hcap₁.record hcap₁.resolve
        simp [hm₁, recρ, getModule, modifyModule, setModule, run_bind, Logic.run_get, Logic.run_map,
          Logic.capabilityAt, hres]
        obtain ⟨h₁, h₂, h₃, hbind⟩ := finish_typed (n := X.objs.size) #[{ source := m, loaded := [], status := .evaluated, environment := some s.envs.size, cycleRoot := some 0, topLevelCapability := some (Logic.capabilityAt X.objs.size) }] (.fulfilled .undefined) hst.ok (htρ.library.step hst) (hst.closures htρ.closures) hcap₁ hw hw₁ hlibs hpp₁
        simp only [Logic.capabilityAt, Array.set!_eq_setIfInBounds] at hbind
        refine ⟨⟨W', h₁, h₂, fun _ => ⟨s.envs.size, rfl, fun e l t hel het => ?_⟩⟩, fun _ _ h => ?_⟩
        · rw [hsig] at het
          obtain ⟨⟨e', l'⟩, hel', heq⟩ := List.mem_map.mp het
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hll : l' = l := nodup_keys_eq hexn hel' hel
          subst hll
          obtain ⟨vt, hvm⟩ : ∃ vt, (l', vt) ∈ decls := by simpa using List.all_eq_true.mp he _ hel
          have hvt := nodup_mem_lookup hndd hvm
          rw [hvt]
          have hinit : InitIn s₁ s.envs.size [l'] := by
            rcases hdecl l' vt hvt with hx | hx
            · obtain ⟨e₁, he₁, hx₁⟩ := hI rfl
              exact ⟨e₁, he₁, fun y hy => by simp at hy; subst hy; exact hx₁ _ hx⟩
            · obtain ⟨e₁, he₁, hx₁⟩ := hfnρ.preserve hst.preserves
              exact ⟨e₁, he₁, fun y hy => by simp at hy; subst hy; exact hx₁ _ hx⟩
          obtain ⟨e₁, he₁, hx₁⟩ := hinit
          obtain ⟨b, hb, hbv⟩ := hx₁ l' (by simp)
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hbv
          refine ⟨b, v, hbind _ _ _ _ ⟨.here he₁ (by simp [hb]), e₁, he₁, hb⟩, hv, ?_⟩
          have hW₁ : W₁.envs s.envs.size = some (blockTy [] decls) := by
            simp only [W₁]; rw [(withFns_envs _ _ _).1]; simp [StoreTy.withEnv]
          obtain ⟨hW', _⟩ := hst.ext.2 _ _ hW₁
          obtain ⟨_, e₂, he₂, hty⟩ := hst.ok.envs _ _ hW'
          rw [he₁] at he₂
          cases he₂
          obtain ⟨b', hb', hbt⟩ := hty l' (vt.ty.subst []) (List.mem_map.mpr ⟨(l', vt), lookup_mem hvt, rfl⟩)
          rw [hb] at hb'
          cases hb'
          simpa using hbt v hv
        · cases h
          simp only [Logic.capabilityAt, Array.set!_eq_setIfInBounds] at h₃
          exact fun ho hk => h₃ _ _ _ ho hk

/-- Every module the checker accepts evaluates, from the initial realm, without reaching an
unmodelled case, to exports of their types. -/
theorem moduleSafety : ModuleSafety := fun _ _ hm file k => (typed_moduleSafety hm file k).1

end JS.Types
