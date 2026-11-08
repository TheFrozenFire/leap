import JS.Types.Safety.Fuel
import JS.Types.Safety.RealmInit
import JS.Logic.Module

/-!
# Programs

A typed program evaluates from the initial realm as the spec's Link and Evaluate prescribe, in
depth-first order over its acyclic import graph. Linking a module creates its record after the
global one, with import bindings of the records of the modules it imports, already linked, and the
scope's declarations and function objects, all typed. Evaluating a module first evaluates the
modules it imports, then runs its body typed from the facts that hold in its record, and its normal
completion leaves every declaration initialized, so its exports hold values of their types.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)
open _root_.JS.JSString (ofString)

/-! ## Outcomes -/

/-- An abort that is not an unmodelled case. -/
def Modelled : Abort → Prop
  | .unsupported _ => False
  | _ => True

/-- The outcome of a computation: a normal result satisfies `Q`, and an abort is modelled. -/
def Sat {α : Type} (Q : α → State → Prop) : Except Abort α × State → Prop
  | (.ok a, s) => Q a s
  | (.error e, _) => Modelled e

theorem sat_bind {α β : Type} {c : M α} {d : α → M β} {s : State} {Q₁ : α → State → Prop}
    {Q : β → State → Prop} (h : Sat Q₁ (run c s)) (hd : ∀ a s', Q₁ a s' → Sat Q (run (d a) s')) :
    Sat Q (run (c >>= d) s) := by
  rw [run_bind]
  rcases hr : run c s with ⟨r, s'⟩
  rw [hr] at h
  cases r with
  | ok a => exact hd a s' h
  | error e => exact h

theorem sat_of_eq {α : Type} {c : M α} {s s' : State} {a : α} {Q : α → State → Prop}
    (h : run c s = (.ok a, s')) (hq : Q a s') : Sat Q (run c s) := by
  rw [h]; exact hq

/-- A loop whose body keeps an invariant indexed by the number of elements done. -/
theorem sat_forIn {α β : Type} (P : Nat → β → State → Prop) :
    ∀ (l : List α) (f : α → β → M (ForInStep β)) (j : Nat),
      (∀ i (hi : i < l.length) b σ, P (j + i) b σ →
        Sat (fun r σ' => ∃ b', r = .yield b' ∧ P (j + i + 1) b' σ') (run (f l[i] b) σ)) →
      ∀ b σ, P j b σ → Sat (fun b' σ' => P (j + l.length) b' σ') (run (forIn l b f) σ)
  | [], f, j, _, b, σ, h => by simpa [Sat] using h
  | a :: l, f, j, hf, b, σ, h => by
    rw [List.forIn_cons]
    refine sat_bind (hf 0 (by simp) b σ (by simpa using h)) (fun r σ' hr => ?_)
    obtain ⟨b', rfl, hb'⟩ := hr
    have := sat_forIn P l f (j + 1) (fun i hi b σ hP => by
      have h1 := hf (i + 1) (by simp; omega) b σ (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hP)
      simp only [List.getElem_cons_succ] at h1
      rwa [show j + (i + 1) + 1 = j + 1 + i + 1 by omega] at h1) b' σ' (by simpa using hb')
    rwa [show j + 1 + l.length = j + (a :: l).length by simp; omega] at this

/-- A loop without state whose body runs from the state of the elements done to that of one more. -/
theorem run_forIn_unit {α : Type} (S : Nat → State) :
    ∀ (l : List α) (f : α → PUnit → M (ForInStep PUnit)) (j : Nat),
      (∀ i (hi : i < l.length), run (f l[i] ⟨⟩) (S (j + i)) = (.ok (.yield ⟨⟩), S (j + i + 1))) →
      run (forIn l ⟨⟩ f) (S j) = (.ok ⟨⟩, S (j + l.length))
  | [], f, j, _ => by simp
  | a :: l, f, j, hf => by
    have h0 := hf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    rw [List.forIn_cons, run_bind, h0]
    dsimp only
    rw [run_forIn_unit S l f (j + 1) (fun i hi => by
      have := hf (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [show j + 1 + i = j + (i + 1) by omega, this])]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length ∧
      ∀ i (hi : i < l.length) (hr : i < r.length), f l[i] = some r[i]
  | [], r, h => by simp at h; subst h; exact ⟨rfl, fun _ hi => by simp at hi⟩
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        have h' : b :: bs = r := by simpa [ha, hl] using h
        subst h'
        obtain ⟨hlen, hget⟩ := mapM_some hl
        refine ⟨by simp [hlen], fun i hi hr => ?_⟩
        cases i with
        | zero => exact ha
        | succ i => exact hget i (by simpa using hi) (by simpa using hr)

/-! ## Module records -/

/-- A module record's static fields, on which ResolveExport depends. -/
def _root_.JS.ModuleRecord.static (r : ModuleRecord) : ModuleRecord := { source := r.source, loaded := r.loaded }

theorem resolveExportFrom_static (ms : Array ModuleRecord) :
    ∀ bound, resolveExportFrom ms bound = resolveExportFrom (ms.map (·.static)) bound
  | 0 => by funext m n set; simp [resolveExportFrom]
  | bound + 1 => by
    funext m n set
    have ih := resolveExportFrom_static ms bound
    simp only [resolveExportFrom, ih, Array.getElem?_map]
    cases ms[m]? <;> rfl

theorem resolveBound_static (ms : Array ModuleRecord) : resolveBound (ms.map (·.static)) = resolveBound ms := by
  simp [resolveBound, Function.comp_def, ModuleRecord.static]

/-- The records of a state, whose static fields are those of the program's records. -/
def RecordsOf (p : Program) (ms : Array ModuleRecord) : Prop := ms.map (·.static) = p.records

theorem Program.records_static (p : Program) : p.records.map (·.static) = p.records := by
  simp [Program.records, ModuleRecord.static, Function.comp_def]

theorem RecordsOf.size {p : Program} {ms : Array ModuleRecord} (h : RecordsOf p ms) :
    ms.size = p.modules.length := by
  have := congrArg Array.size h
  simpa [Program.records] using this

/-- ResolveExport in a state whose records are the program's. -/
theorem run_resolveExport {p : Program} {s : State} (h : RecordsOf p s.modules) {m : Nat} {n : String}
    {r : Resolution} (hr : p.resolveExport m n = some r) : run (resolveExport m n) s = (.ok r, s) := by
  have hb : resolveBound s.modules = resolveBound p.records := by rw [← h, resolveBound_static]
  have he : resolveExportFrom s.modules (resolveBound s.modules) m n [] =
      resolveExportFrom p.records (resolveBound p.records) m n [] := by
    rw [hb, resolveExportFrom_static, h]
  unfold Program.resolveExport at hr
  obtain ⟨⟨r', set⟩, hrs, rfl⟩ := Option.map_eq_some_iff.mp hr
  simp only [resolveExport, run_bind, Logic.run_get]
  rw [he, hrs]
  rfl

theorem RecordsOf.set {p : Program} {ms : Array ModuleRecord} (h : RecordsOf p ms) {m : Nat}
    {r r' : ModuleRecord} (hm : ms[m]? = some r) (hs : r'.static = r.static) : RecordsOf p (ms.set! m r') := by
  unfold RecordsOf at *
  rw [← h]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_map, Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    split
    · rename_i hi; subst hi
      simp only [Array.getElem?_eq_some_iff] at hm
      obtain ⟨_, rfl⟩ := hm
      exact hs
    · rfl

/-! ## Reachable modules -/

/-- The module `k` is reachable from the module `m` of a program through module requests. -/
inductive Reaches (p : Program) : Nat → Nat → Prop
  | refl (m : Nat) : Reaches p m m
  | step {m j k : Nat} {pm : ProgramModule} {r : String} : p.modules[m]? = some pm → r ∈ pm.module.requests →
      pm.resolved.lookup r = some j → Reaches p j k → Reaches p m k

/-- The requests of each module of a program cover those of its re-exports, as ParseModule
computes them. -/
def ReexportsRequested (p : Program) : Prop :=
  ∀ (m : Nat) (pm : ProgramModule), p.modules[m]? = some pm →
    (∀ e ∈ pm.module.indirectExports, e.moduleRequest ∈ pm.module.requests) ∧
    ∀ r ∈ pm.module.starExports, r ∈ pm.module.requests

theorem _root_.JS.Program.records_getElem? (p : Program) (m : Nat) :
    p.records[m]? = (p.modules[m]?).map fun pm => { source := pm.module, loaded := pm.resolved } := by
  simp [Program.records]

theorem option_forIn_inv {α β : Type} (P : β → Prop) :
    ∀ (l : List α) (f : α → β → Option (ForInStep β)) (b : β), P b →
      (∀ a ∈ l, ∀ b, P b → ∀ r, f a b = some r → P (match r with | .done b' => b' | .yield b' => b')) →
      ∀ r, forIn l b f = some r → P r
  | [], f, b, hb, _, r, h => by
    have : b = r := by simpa using h
    subst this; exact hb
  | a :: l, f, b, hb, hf, r, h => by
    rw [List.forIn_cons] at h
    cases ha : f a b with
    | none => simp [ha] at h
    | some x =>
      have hx := hf a (by simp) b hb x ha
      rw [ha] at h
      cases x with
      | done b' =>
        have : b' = r := by simpa using h
        subst this; exact hx
      | yield b' =>
        exact option_forIn_inv P l f b' hx (fun a' ha' => hf a' (by simp [ha'])) r (by simpa using h)

/-- An export that resolves to a binding of the module `k` resolves through module requests. -/
theorem resolveExportFrom_reaches {p : Program} (hp : ReexportsRequested p) :
    ∀ bound m n set k y set', resolveExportFrom p.records bound m n set = some (.resolved (.binding k y), set') →
      Reaches p m k
  | 0, _, _, _, _, _, _, h => by simp [resolveExportFrom] at h
  | bound + 1, m, n, set, k, y, set', h => by
    simp only [resolveExportFrom] at h
    split at h
    · simp at h
    cases hr : p.records[m]? with
    | none => simp [hr] at h
    | some r =>
      rw [hr] at h
      have hr' := hr
      rw [p.records_getElem?] at hr'
      obtain ⟨pm, hpm, rfl⟩ := Option.map_eq_some_iff.mp hr'
      obtain ⟨hind, hstar⟩ := hp m pm hpm
      dsimp only [bind, Option.bind] at h
      have ihr := resolveExportFrom_reaches hp bound
      split at h
      · rename_i heq
        simp only [pure, Option.some.injEq, Prod.mk.injEq, Resolution.resolved.injEq,
          ResolvedBinding.binding.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact .refl m
      · split at h
        · rename_i e he
          have hem := List.mem_of_find?_eq_some he
          cases hj : pm.resolved.lookup e.moduleRequest with
          | none => simp [ModuleRecord.importedModule?, hj] at h
          | some j =>
            simp only [ModuleRecord.importedModule?, hj] at h
            split at h
            · simp [pure] at h
            · exact .step hpm (hind e hem) hj (ihr _ _ _ _ _ _ h)
        · split at h
          · simp [pure] at h
          · split at h
            · simp at h
            · rename_i st hl
              have hinv := option_forIn_inv (fun st : Option (Resolution × List (Nat × String)) × Option ResolvedBinding ×
                  List (Nat × String) => (∀ x, st.1 = some x → x.1 = .ambiguous) ∧
                    ∀ k' y', st.2.1 = some (.binding k' y') → Reaches p m k') pm.module.starExports _ _
                ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩ (fun r hr st hst res hres => ?_) st hl
              · simp only at h
                split at h
                · rename_i x hx
                  have := hinv.1 x hx
                  simp only [pure, Option.some.injEq] at h
                  subst h
                  cases this
                · rename_i hx
                  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨h1, _⟩ := h
                  cases hb : st.2.1 with
                  | none => rw [hb] at h1; cases h1
                  | some b =>
                    rw [hb] at h1
                    simp only [Option.elim, Resolution.resolved.injEq] at h1
                    subst h1
                    exact hinv.2 k y hb
              · cases hj : pm.resolved.lookup r with
                | none => simp [ModuleRecord.importedModule?, hj] at hres
                | some j =>
                  simp only [ModuleRecord.importedModule?, hj, Option.bind_some] at hres
                  cases hx : resolveExportFrom p.records bound j n st.2.2 with
                  | none => simp [hx] at hres
                  | some x =>
                    simp only [hx, Option.bind_some] at hres
                    obtain ⟨x₁, x₂⟩ := x
                    simp only at hres
                    split at hres
                    · simp only [pure, Option.some.injEq] at hres
                      subst hres
                      exact ⟨fun z hz => by simp at hz; subst hz; rfl, hst.2⟩
                    · simp only [pure, Option.some.injEq] at hres
                      subst hres
                      exact ⟨fun z hz => by simp at hz, hst.2⟩
                    · rename_i b hb
                      split at hres
                      · simp only [pure, Option.some.injEq] at hres
                        subst hres
                        refine ⟨fun z hz => by simp at hz, fun k' y' hk => ?_⟩
                        simp only [Option.some.injEq] at hk
                        subst hk
                        exact .step hpm (hstar r hr) hj (ihr _ _ _ _ _ _ hx)
                      · split at hres
                        · simp only [pure, Option.some.injEq] at hres
                          subst hres
                          exact ⟨fun z hz => by simp at hz; subst hz; rfl, hst.2⟩
                        · simp only [pure, Option.some.injEq] at hres
                          subst hres
                          exact ⟨fun z hz => by simp at hz, hst.2⟩

/-! ## Instantiating a module's scope -/

/-- The bindings of a module's imports, uninitialized and immutable (CreateImportBinding). -/
def importVars (imports : List (String × (EnvLoc × String))) : List (String × Binding) :=
  imports.map fun i => (i.1, { value := none, mutable := false })

/-- The `this` binding of a module's record. -/
def moduleThis : ThisBinding := { value := some .undefined, functionObject := none, newTarget := .undefined }

/-- The record of a module with its import bindings (NewModuleEnvironment, CreateImportBinding). -/
def importRec (g : EnvLoc) (imports : List (String × (EnvLoc × String))) : EnvRec :=
  { outer := some g, thisBinding := some moduleThis, vars := importVars imports, indirect := imports }

/-- The entry of an import binding a module record's import creates (InitializeEnvironment): a named
import of an export that resolves to a binding of a module whose record exists. -/
def importEntry (p : Program) (ms : Array ModuleRecord) (r : ModuleRecord) (ie : ImportEntry) :
    Option (String × (EnvLoc × String)) :=
  match ie.importName with
  | .name n =>
    match r.loaded.lookup ie.moduleRequest with
    | some j =>
      match p.resolveExport j n with
      | some (.resolved (.binding k y)) => ((ms[k]?).bind (·.environment)).map fun t => (ie.localName, (t, y))
      | _ => none
    | none => none
  | .namespaceObject => none

theorem run_getModule {s : State} {m : Nat} {r : ModuleRecord} (h : s.modules[m]? = some r) :
    run (getModule m) s = (.ok r, s) := by
  simp [getModule, run_bind, Logic.run_get, h]

/-- The state after NewModuleEnvironment of the module `m`: its empty record, and its module record
with the record's location. -/
def newModuleEnv (s : State) (m : Nat) (r : ModuleRecord) : State :=
  { s with envs := s.envs.push (importRec s.globalEnv []),
           modules := s.modules.set! m { r with environment := some s.envs.size } }

theorem run_moduleEnvironment_new {s : State} {m : Nat} {r : ModuleRecord} (hm : s.modules[m]? = some r)
    (henv : r.environment = none) :
    run (moduleEnvironment m) s = (.ok s.envs.size, newModuleEnv s m r) := by
  simp [moduleEnvironment, newModuleEnv, getModule, run_bind, Logic.run_map, hm, henv, Logic.run_get, Logic.run_allocEnv,
    modifyModule, setModule, importRec, importVars, moduleThis]

theorem run_moduleEnvironment_old {s : State} {m : Nat} {r : ModuleRecord} {t : EnvLoc}
    (hm : s.modules[m]? = some r) (henv : r.environment = some t) : run (moduleEnvironment m) s = (.ok t, s) := by
  simp [moduleEnvironment, run_bind, run_getModule hm, henv]

theorem run_initializeEnvironment {p : Program} {s : State} {m : Nat} {r : ModuleRecord}
    {ims : List (String × (EnvLoc × String))} (hrec : RecordsOf p s.modules) (hm : s.modules[m]? = some r)
    (henv : r.environment = none)
    (hind : r.source.indirectExports.all (fun e => p.resolveExport m e.exportName matches some (.resolved _)) = true)
    (hims : r.source.imports.mapM (importEntry p s.modules r) = some ims)
    (hvar : varNames r.source.body = [])
    (hfresh : ∀ x ∈ (lexicalNames r.source.body).map (·.1) ++ (functionDecls r.source.body).map (·.1),
      (importRec s.globalEnv ims).vars.lookup x = none)
    (hnd : ((lexicalNames r.source.body).map (·.1) ++ (functionDecls r.source.body).map (·.1)).Nodup)
    (hnorm : ∀ q ∈ functionDecls r.source.body, Logic.IsNormalFunction q.2) :
    run (initializeEnvironment m) s =
      (.ok (), { scopeState s (importRec s.globalEnv ims) r.source.body with
        modules := s.modules.set! m { r with environment := some s.envs.size } }) := by
  let ms₁ := s.modules.set! m { r with environment := some s.envs.size }
  have hrec₁ : RecordsOf p ms₁ := hrec.set hm rfl
  let S : Nat → State := fun i => { s with envs := s.envs.push (importRec s.globalEnv (ims.take i)), modules := ms₁ }
  obtain ⟨hlen, hget⟩ := mapM_some hims
  unfold initializeEnvironment
  rw [run_bind, run_getModule hm]
  dsimp only
  rw [run_bind, run_forIn_unit (fun _ => s) r.source.indirectExports _ 0 (fun i hi => ?_)]
  · dsimp only
    rw [run_bind, run_moduleEnvironment_new hm henv]
    dsimp only
    rw [run_bind, show newModuleEnv s m r = S 0 by simp [S, newModuleEnv, ms₁], run_forIn_unit S _ _ 0
      (fun i hi => ?_)]
    · dsimp only
      rw [hvar, run_bind, List.forIn_nil, run_pure]
      dsimp only
      have hS : S (0 + r.source.imports.length) = ({ s with modules := ms₁ } : State).pushEnv (importRec s.globalEnv ims) := by
        simp [S, State.pushEnv, ← hlen]
      rw [hS]
      exact run_instantiate (s := { s with modules := ms₁ }) (r₀ := importRec s.globalEnv ims)
        (body := r.source.body) hfresh hnd hnorm
    · simp only [Nat.zero_add] at hi ⊢
      have hie := hget i hi (by rw [hlen]; exact hi)
      generalize hie' : r.source.imports[i] = ie at hie
      unfold importEntry at hie
      rw [run_bind]
      cases hj : r.loaded.lookup ie.moduleRequest with
      | none => cases hn : ie.importName <;> simp [hn, hj] at hie
      | some j =>
        have hij : run (importedModule r ie.moduleRequest) (S i) = (.ok j, S i) := by
          simp [importedModule, ModuleRecord.importedModule?, hj]
        rw [hij]
        dsimp only
        cases hn : ie.importName with
        | namespaceObject => simp [hn] at hie
        | name n =>
          simp only [hn, hj] at hie
          dsimp only
          cases hres : p.resolveExport j n with
          | none => simp [hres] at hie
          | some res =>
            rcases res with (⟨k, y⟩ | ⟨k⟩) | _ | _ <;> simp [hres] at hie
            · obtain ⟨rk, hrk, hrkt⟩ := Option.bind_eq_some_iff.mp hie
              obtain ⟨t, hrkt, hentry⟩ := Option.map_eq_some_iff.mp hrkt
              have hrkt : rk.environment = some t := hrkt
              have hkm : k ≠ m := by
                rintro rfl; rw [hm] at hrk; cases hrk; rw [henv] at hrkt; cases hrkt
              have hrk₁ : (S i).modules[k]? = some rk := by
                simp only [S, ms₁, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hkm)]
                exact hrk
              have hi' : i < ims.length := by rw [hlen]; exact hi
              have htake : ims.take (i + 1) = ims.take i ++ [(ie.localName, (t, y))] := by
                rw [List.take_add_one, List.getElem?_eq_getElem hi', hentry]; rfl
              have hSi : (S i).env? s.envs.size = some (importRec s.globalEnv (ims.take i)) := by
                simp [S, State.env?]
              rw [run_bind, run_resolveExport (s := S i) hrec₁ hres]
              dsimp only
              rw [run_bind]
              have hc : run (createImportBinding s.envs.size ie.localName k y) (S i) = (.ok (), S (i + 1)) := by
                simp only [createImportBinding, run_bind, run_moduleEnvironment_old hrk₁ hrkt, Logic.run_getEnv hSi,
                  setEnv, Logic.run_modify]
                simp only [S, htake, push_set_size, importRec, importVars, List.map_append, List.map_cons,
                  List.map_nil]
              rw [hc]
              rfl
  · have h1 := List.all_eq_true.mp hind _ (List.getElem_mem hi)
    cases hres : p.resolveExport m r.source.indirectExports[i].exportName with
    | none => rw [hres] at h1; cases h1
    | some res =>
      cases res with
      | resolved b =>
        rw [run_bind, run_resolveExport hrec hres]
        rfl
      | _ => rw [hres] at h1; cases h1

/-! ## The facts in a module's record -/

/-- The context of a module before its declarations: the globals, with the bindings closures of
its body assign. -/
def moduleOuter (cw : List String) : Ctx := { moduleCtx with closureWritten := cw }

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

/-- The global record is the outermost. -/
def GlobalOuter (s : State) : Prop := ∃ g, s.env? s.globalEnv = some g ∧ g.outer = none

/-- The facts without current types or bounds hold in a module's record, from its structure: it
binds exactly the module's declarations `ds`, typed, after the global record; the globals are
typed in the realm. -/
theorem module_flow {W : StoreTy} {s : State} {n : EnvLoc} {e : EnvRec} {ds : List (String × VarTy)}
    {cw : List String} {Ψ : Flow}
    (hbt : ∀ {env l x b bs t v}, BindingAt s env x l b → W.envs l = some bs → (x, t) ∈ bs →
      bindingValue s l x b = some v → ValueHasType W v t)
    (hgty : W.envs s.globalEnv = some (globals.map fun xv => (xv.1, xv.2.ty)))
    (hgsh : W.shared s.globalEnv = [])
    (hginit : ∀ x vt, globals.lookup x = some vt → ∃ b, BindingAt s s.globalEnv x s.globalEnv b ∧ b.value.isSome = true)
    (hg : GlobalOuter s)
    (he : s.env? n = some e) (heo : e.outer = some s.globalEnv) (het : e.thisBinding = some moduleThis)
    (heu : e.unmodelled = []) (hW : W.envs n = some (blockTy [] ds))
    (hsh : W.shared n = blockShared (moduleOuter cw) ds)
    (hnames : ∀ x, (e.vars.lookup x).isSome = (ds.lookup x).isSome)
    (hmut : ∀ x vt b, ds.lookup x = some vt → e.vars.lookup x = some b → vt.mutable = true → b.mutable = true)
    (hfresh : moduleCtx.fresh (ds.map (·.1)) = true) (hty : Ψ.types = []) (hbd : Ψ.bounds = []) :
    FlowOK W s n ((moduleOuter cw).extend ds) [] Ψ := by
  have hnd := fresh_nodup hfresh
  obtain ⟨g, hge, hgo⟩ := hg
  have htyOf : ∀ x, Ψ.typeOf ((moduleOuter cw).extend ds) x = (((moduleOuter cw).extend ds).lookup x).map (·.ty) := by
    intro x; simp [Flow.typeOf, hty]
  refine ⟨fun x vt hx => ?_, fun y l bs t hr hwl hm => ?_, fun x t hx => (by rw [hty] at hx; cases hx),
    fun i a hi => (by rw [hbd] at hi; cases hi), ?_⟩
  · rw [Ctx.extend_lookup] at hx
    cases hd : ds.lookup x with
    | some vt' =>
      rw [hd, Option.some_or] at hx
      cases hx
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (by rw [hnames, hd]; rfl : (e.vars.lookup x).isSome = true)
      have hbx : BindingAt s n x n b := ⟨.here he (by rw [hb]; rfl), e, he, hb⟩
      refine ⟨n, b, _, hbx, hW, blockTy_mem hd, hmut x vt b hd hb, fun v hv t ht => ?_, fun hst hsh' => ?_,
        fun hm hc => ?_⟩
      · rw [htyOf, Ctx.extend_lookup, hd] at ht
        simp only [Option.some_or, Option.map_some, Option.some.injEq] at ht
        subst ht
        exact hbt hbx hW (blockTy_mem hd) hv
      · rw [hsh, blockShared_iff hnd hd] at hsh'
        have hxd : x ∈ ds.map (·.1) := List.mem_map.mpr ⟨(x, vt), lookup_mem hd, rfl⟩
        unfold Ctx.stable at hst
        rw [Ctx.extend_lookup, hd, Option.some_or] at hst
        simp [Ctx.extend, hsh'.1, moduleOuter, hxd] at hst
        exact hst hsh'.2
      · rw [hsh]; exact (blockShared_iff hnd hd).mpr ⟨hm, hc⟩
    | none =>
      rw [hd, Option.none_or] at hx
      have hx' : globals.lookup x = some vt := hx
      have hxn : e.vars.lookup x = none := by
        cases h : e.vars.lookup x with
        | none => rfl
        | some _ => have := hnames x; rw [h, hd] at this; cases this
      obtain ⟨b, hb, _⟩ := hginit x vt hx'
      have hmemb : (x, vt.ty) ∈ globals.map fun xv => (xv.1, xv.2.ty) :=
        List.mem_map.mpr ⟨(x, vt), lookup_mem_beq hx', rfl⟩
      have hmut' := globals_immutable hx'
      have hbx : BindingAt s n x s.globalEnv b :=
        ⟨.outer he (by rw [hxn]; rfl) (by rw [heu]; rfl) heo hb.1, hb.2⟩
      refine ⟨s.globalEnv, b, _, hbx, hgty, by simpa using hmemb, fun h => (by rw [hmut'] at h; cases h),
        fun v hv t ht => ?_, fun _ => (by rw [hgsh]; simp), fun h => (by rw [hmut'] at h; cases h)⟩
      rw [htyOf, Ctx.extend_lookup, hd, Option.none_or] at ht
      simp only [moduleOuter, Ctx.lookup] at ht
      change (globals.lookup x).map (·.ty) = some t at ht
      rw [hx'] at ht
      cases ht
      simpa using hbt hbx hgty hmemb hv
  · cases hr with
    | here he' hy =>
      rw [he] at he'
      cases he'
      rw [Ctx.extend_lookup]
      have : (ds.lookup y).isSome = true := by rw [← hnames]; exact hy
      obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp this
      simp [hvt]
    | outer he' _ _ ho hr' =>
      rw [he] at he'
      cases he'
      rw [heo] at ho
      cases ho
      have hlg := Resolves.global_eq hge hgo hr'
      subst hlg
      rw [hgty] at hwl
      cases hwl
      obtain ⟨xv, hxv, hxe⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨rfl, _⟩ := hxe
      rw [Ctx.extend_lookup]
      cases ds.lookup xv.1 with
      | some _ => rfl
      | none =>
        show (globals.lookup xv.1).isSome = true
        exact List.lookup_isSome_iff.mpr ⟨xv, hxv, by simp⟩
  · exact ⟨.undefined, .here he het rfl, by simp [moduleOuter, moduleCtx, Ctx.extend, ValueHasType]⟩

/-! ## Linking a module -/

theorem lookup_importVars (ims : List (String × (EnvLoc × String))) (x : String) :
    (importVars ims).lookup x = (ims.lookup x).map fun _ => ⟨none, false⟩ := by
  induction ims with
  | nil => rfl
  | cons i ims ih =>
    obtain ⟨y, t⟩ := i
    by_cases h : x = y
    · subst h; simp [importVars, List.lookup_cons]
    · simp only [importVars, List.map_cons, List.lookup_cons, show (x == y) = false by simp [h]] at ih ⊢
      exact ih

/-- The store typing of a linked module's record, typed with its imports and declarations `ds`, and
of its function objects, typed with their declared types. -/
abbrev modTy (W : StoreTy) (s : State) (ds : List (String × VarTy)) (cw : List String) (body : List Stmt) :
    StoreTy :=
  (W.withEnv s.envs.size (blockTy [] ds) (blockShared (moduleOuter cw) ds)).withFns [] ds s.objs.size
    (functionDecls body)

section entry

variable {W : StoreTy} {s : State} {ims : List (String × (EnvLoc × String))} {ds : List (String × VarTy)}
  {cw : List String} {body : List Stmt}

/-- What a module's typing says about its record: its imports bind declarations of linked modules'
records, and its declarations are those of its scope. -/
structure ModuleScope (W : StoreTy) (s : State) (ims : List (String × (EnvLoc × String)))
    (ds : List (String × VarTy)) (cw : List String) (body : List Stmt) : Prop where
  fresh : moduleCtx.fresh (ds.map (·.1)) = true
  wf : ds.all (moduleCtx.wf ·.2.ty) = true
  imports : ∀ x t y, ims.lookup x = some (t, y) → ∃ vt, ds.lookup x = some vt ∧ vt.mutable = false ∧
    ∃ bs et, W.envs t = some bs ∧ (y, vt.ty.subst []) ∈ bs ∧ y ∉ W.shared t ∧ s.env? t = some et ∧
      et.outer = some s.globalEnv ∧ (et.vars.lookup y).isSome = true
  lex : ∀ x m, (x, m) ∈ lexicalNames body → ∃ vt, ds.lookup x = some vt ∧ vt.mutable = m
  decl : ∀ x vt, ds.lookup x = some vt →
    (ims.lookup x).isSome = true ∨ x ∈ (lexicalNames body).map (·.1) ∨ x ∈ (functionDecls body).map (·.1)
  fd : ∀ p ∈ functionDecls body, ∃ vt, ds.lookup p.1 = some vt ∧ HasFunction ((moduleOuter cw).extend ds) p.2 vt.ty
  nd : ((lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)).Nodup
  disjoint : ∀ x ∈ (lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1), ims.lookup x = none
  norm : ∀ p ∈ functionDecls body, Logic.IsNormalFunction p.2 ∧ p.2.inFragment = true
  cov : ∀ p ∈ functionDecls body, ∀ y ∈ p.2.summary.closure.innerAssigned, y ∈ cw

variable (h : ModuleScope W s ims ds cw body)
include h

theorem ModuleScope.importVars_none {x : String} (hx : x ∈ (lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)) :
    (importVars ims).lookup x = none := by
  rw [lookup_importVars, h.disjoint x hx]; rfl

/-- The record binds exactly the module's names: its import bindings, immutable, then its
declarations. -/
theorem ModuleScope.rec_lookup (base : Nat) (x : String) :
    ((scopeRec (importRec s.globalEnv ims) base body).vars.lookup x).isSome = (ds.lookup x).isSome ∧
    ∀ vt b, ds.lookup x = some vt → (scopeRec (importRec s.globalEnv ims) base body).vars.lookup x = some b →
      vt.mutable = true → b.mutable = true := by
  have hrv : (importRec s.globalEnv ims).vars = importVars ims := rfl
  cases hi : ims.lookup x with
  | some ty =>
    obtain ⟨t, y⟩ := ty
    obtain ⟨vt, hvt, hmut, _⟩ := h.imports x t y hi
    have hl : (scopeRec (importRec s.globalEnv ims) base body).vars.lookup x = some ⟨none, false⟩ := by
      simp [scopeRec, hrv, List.lookup_append, lookup_importVars, hi]
    refine ⟨by rw [hl, hvt]; rfl, fun vt' b hvt' hb hm => ?_⟩
    rw [hvt] at hvt'; cases hvt'; rw [hmut] at hm; cases hm
  | none =>
    have h0 : (importRec s.globalEnv ims).vars.lookup x = none := by rw [hrv, lookup_importVars, hi]; rfl
    by_cases hlx : x ∈ (lexicalNames body).map (·.1)
    · obtain ⟨⟨x', m⟩, hxm, rfl⟩ := List.mem_map.mp hlx
      obtain ⟨vt, hvt, hm⟩ := h.lex x' m hxm
      have hl := scopeRec_lexical (base := base) (r₀ := importRec s.globalEnv ims) h.nd h0 hxm
      refine ⟨by rw [hl, hvt]; rfl, fun vt' b hvt' hb hm' => ?_⟩
      rw [hvt] at hvt'; cases hvt'; rw [hl] at hb; cases hb; rw [← hm]; exact hm'
    · by_cases hfx : x ∈ (functionDecls body).map (·.1)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hfx
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
        obtain ⟨vt, hvt, _⟩ := h.fd _ hp
        have hl := scopeRec_fn (base := base) (r₀ := importRec s.globalEnv ims) h.nd i hi' h0
        refine ⟨by rw [hl, hvt]; rfl, fun vt' b _ hb _ => ?_⟩
        rw [hl] at hb; cases hb; rfl
      · have hl := scopeRec_none (base := base) (r₀ := importRec s.globalEnv ims) h0 hlx hfx
        refine ⟨?_, fun vt b _ hb _ => by rw [hl] at hb; cases hb⟩
        rw [hl]
        cases hd : ds.lookup x with
        | none => rfl
        | some vt =>
          rcases h.decl x vt hd with h' | h' | h'
          · rw [hi] at h'; cases h'
          · exact absurd h' hlx
          · exact absurd h' hfx

/-- Linking a module: the state InitializeEnvironment leaves, with the module's record and function
objects typed, is a typed step. -/
theorem module_entry (hs : StoreOK W s) (hl : LibraryOK W s) (hg : GlobalOuter s) :
    Step W s (modTy W s ds cw body) (scopeState s (importRec s.globalEnv ims) body) s.globalEnv {} [] := by
  let r₀ := importRec s.globalEnv ims
  let fds := functionDecls body
  have hndd := fresh_nodup h.fresh
  have hgrow : Grows (s.pushEnv (scopeRec r₀ s.objs.size body)) (scopeState s r₀ body) := scopeState_grows
  have hfree : ∀ l, s.objs.size ≤ l →
      (W.withEnv s.envs.size (blockTy [] ds) (blockShared (moduleOuter cw) ds)).objs l = none := by
    intro l hl'
    cases hw : W.objs l with
    | none => exact hw
    | some d =>
      obtain ⟨o, ho, _⟩ := hs.objs l d hw
      exact absurd (Logic.lt_of_obj? ho) (by lomega)
  have hext₁ := hs.withEnv_ext (blockTy [] ds) (blockShared (moduleOuter cw) ds)
  have hext₂ := withFns_ext (σ := []) (decls := ds) _ s.objs.size fds hfree
  have hext : W ≼ modTy W s ds cw body := hext₁.trans hext₂
  have hWenv := withFns_envs (σ := []) (decls := ds)
    (W.withEnv s.envs.size (blockTy [] ds) (blockShared (moduleOuter cw) ds)) s.objs.size fds
  have hn : (scopeState s r₀ body).env? s.envs.size = some (scopeRec r₀ s.objs.size body) := scopeState_env?_new
  have hold : ∀ l, l < s.envs.size → (scopeState s r₀ body).env? l = s.env? l := fun _ h' => scopeState_env?_old h'
  have hWn : (modTy W s ds cw body).envs s.envs.size = some (blockTy [] ds) := by
    rw [hWenv.1]; simp [StoreTy.withEnv]
  have hWsh : (modTy W s ds cw body).shared s.envs.size = blockShared (moduleOuter cw) ds := by
    rw [hWenv.2]; simp [StoreTy.withEnv]
  have hWold : ∀ l, l < s.envs.size → (modTy W s ds cw body).envs l = W.envs l ∧
      (modTy W s ds cw body).shared l = W.shared l := by
    intro l hl'
    rw [hWenv.1, hWenv.2]
    exact withEnv_old hl'
  -- the function objects and the record's bindings
  have hfnty : ∀ i (hi : i < fds.length) vt, ds.lookup fds[i].1 = some vt →
      ValueHasType (modTy W s ds cw body) (.object (s.objs.size + 2 * i)) (vt.ty.subst []) := by
    intro i hi vt hvt
    obtain ⟨vt', hvt', hf⟩ := h.fd _ (List.getElem_mem hi)
    rw [hvt] at hvt'
    cases hvt'
    obtain ⟨a, r, ps, rest, res, hF⟩ : ∃ a r ps rest res, vt.ty = .fn a r ps rest res := by
      generalize hT : vt.ty = T at hf
      generalize hgf : fds[i].2 = g at hf
      cases hf; exact ⟨_, _, _, _, _, rfl⟩
    refine ValueHasType.of_fn (withFns_objs_fn _ s.objs.size fds i hi) ?_
      ⟨_, _, _, _, _, by rw [hF, Ty.subst_fn]⟩
    simp only [ObjTy.view, declTy, hvt, Option.map_some, Option.getD_some]
    exact sub_refl _
  have hrb : ∀ x vt, ds.lookup x = some vt → ∃ b, (scopeRec r₀ s.objs.size body).vars.lookup x = some b ∧
      ∀ v, b.value = some v → ValueHasType (modTy W s ds cw body) v (vt.ty.subst []) := by
    intro x vt hvt
    have hrv : r₀.vars = importVars ims := rfl
    cases hi : ims.lookup x with
    | some ty =>
      exact ⟨⟨none, false⟩, by simp [scopeRec, r₀, importRec, List.lookup_append, lookup_importVars, hi],
        fun v hv => by cases hv⟩
    | none =>
      have h0 : r₀.vars.lookup x = none := by rw [hrv, lookup_importVars, hi]; rfl
      rcases h.decl x vt hvt with hx | hx | hx
      · rw [hi] at hx; cases hx
      · obtain ⟨⟨x', m⟩, hxm, rfl⟩ := List.mem_map.mp hx
        exact ⟨_, scopeRec_lexical h.nd h0 hxm, fun v hv => by cases hv⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
        exact ⟨_, scopeRec_fn h.nd i hi' h0, fun v hv => by cases hv; exact hfnty i hi' vt hvt⟩
  have henvs : ∀ l bs, (modTy W s ds cw body).envs l = some bs → (bs.map (·.1)).Nodup ∧
      ∃ e, (scopeState s r₀ body).env? l = some e ∧ ∀ x t, (x, t) ∈ bs → ∃ b, e.vars.lookup x = some b ∧
        ∀ v, b.value = some v → ValueHasType (modTy W s ds cw body) v t := by
    intro l bs hb
    rw [hWenv.1] at hb
    simp only [StoreTy.withEnv] at hb
    split at hb
    · rename_i hl'
      subst hl'
      cases hb
      refine ⟨by rw [blockTy_names]; exact hndd, _, hn, fun x t hm => ?_⟩
      obtain ⟨⟨x', vt⟩, hmem, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hrb x' vt (nodup_mem_lookup hndd hmem)
    · obtain ⟨hnd', e, he, hv⟩ := hs.envs l bs hb
      refine ⟨hnd', e, by rw [hold _ (Logic.lt_of_env? he)]; exact he, fun x t hm => ?_⟩
      obtain ⟨b, hb', hvb⟩ := hv x t hm
      exact ⟨b, hb', fun v h' => ValueHasType.mono hext _ (hvb v h')⟩
  obtain ⟨g, hge, hgo⟩ := hg
  have hglt : s.globalEnv < s.envs.size := Logic.lt_of_env? hge
  have hge' : (scopeState s r₀ body).env? (scopeState s r₀ body).globalEnv = some g := by
    rw [show (scopeState s r₀ body).globalEnv = s.globalEnv from rfl, hold _ hglt]; exact hge
  have himports : ImportsOK (modTy W s ds cw body) (scopeState s r₀ body) := by
    intro l bs hb
    by_cases hl' : l = s.envs.size
    · subst hl'
      rw [hWn] at hb
      cases hb
      refine ⟨_, hn, fun x t y hx => ?_⟩
      obtain ⟨vt, hvt, hmut, bs', et, hwt, hyt, hsh, het, heto, hy⟩ := h.imports x t y hx
      have htl := Logic.lt_of_env? het
      have hx₀ : ims.lookup x = some (t, y) := hx
      have hx' : (scopeRec r₀ s.objs.size body).vars.lookup x = some ⟨none, false⟩ := by
        simp [scopeRec, r₀, importRec, List.lookup_append, lookup_importVars, hx₀]
      have hwt' : (modTy W s ds cw body).envs t = some bs' := by rw [(hWold t htl).1]; exact hwt
      have hsh' : y ∉ (modTy W s ds cw body).shared t := by rw [(hWold t htl).2]; exact hsh
      have het' : (scopeState s r₀ body).env? t = some et := by rw [hold t htl]; exact het
      exact ⟨by rw [hx']; rfl, rfl, rfl, ⟨g, hge', hgo⟩, htl,
        ⟨vt.ty.subst [], bs', et, blockTy_mem hvt, hwt', hyt, hsh', het', heto, hy⟩⟩
    · cases hw0 : W.envs l with
      | none =>
        rw [hWenv.1] at hb
        simp only [StoreTy.withEnv, hl', ↓reduceIte] at hb
        rw [hw0] at hb; cases hb
      | some bs₀ =>
        have hbs := (hext.2 l bs₀ hw0).1
        rw [hb] at hbs
        cases hbs
        obtain ⟨e, he, hi⟩ := hs.imports l bs hw0
        exact ⟨e, by rw [hold _ (env?_lt he)]; exact he, fun x t y hx => (hi x t y hx).of_old hext hold rfl⟩
  have hgty : (modTy W s ds cw body).envs s.globalEnv = some (globals.map fun xv => (xv.1, xv.2.ty)) := by
    rw [(hWold _ hglt).1]; exact hl.globalTy
  have hgsh : (modTy W s ds cw body).shared s.globalEnv = [] := by
    rw [(hWold _ hglt).2]; exact hl.globalShared
  have hginit : ∀ x vt, globals.lookup x = some vt → ∃ b, BindingAt (scopeState s r₀ body) s.globalEnv x s.globalEnv b ∧
      b.value.isSome = true := by
    intro x vt hx
    obtain ⟨b, hb, hbv⟩ := hl.globalInit x vt hx
    exact ⟨b, hgrow.binding hb.pushEnv, hbv⟩
  have hflow : FlowOK (modTy W s ds cw body) (scopeState s r₀ body) s.envs.size ((moduleOuter cw).extend ds) []
      (entryFlow []) :=
    module_flow (binding_of henvs himports) hgty hgsh hginit ⟨g, hge', hgo⟩ hn rfl rfl rfl hWn hWsh
      (fun x => (h.rec_lookup s.objs.size x).1) (fun x vt b => (h.rec_lookup s.objs.size x).2 vt b) h.fresh rfl rfl
  have hΓ : ((moduleOuter cw).extend ds).WF := (moduleOuter_WF cw).extend h.wf (fresh_arguments h.fresh)
  have hwf₀ : Logic.EnvWF s s.envs.size r₀ := by
    refine ⟨fun o ho => by cases ho; exact hglt, fun xb hxb v hv => ?_, fun b hb => ?_⟩
    · simp only [r₀, importRec, importVars, List.mem_map] at hxb
      obtain ⟨_, _, rfl⟩ := hxb
      cases hv
    · simp only [r₀, importRec, Option.some.injEq] at hb
      subst hb
      exact ⟨fun v hv => by simp [moduleThis] at hv; subst hv; trivial, fun f hf => by simp [moduleThis] at hf, trivial⟩
  have hstore : StoreOK (modTy W s ds cw body) (scopeState s r₀ body) := by
    refine ⟨fun l d hd => ?_, henvs, scopeState_cells hs.cells hwf₀ hl.functionPrototype_lt hl.objectPrototype_lt,
      himports⟩
    rcases withFns_objs_cases _ s.objs.size fds l with h' | ⟨i, hi, rfl, h'⟩
    · rw [h'] at hd
      obtain ⟨o, ho, hok⟩ := hs.objs l d hd
      exact ⟨o, by rw [scopeState_obj?_old (Logic.lt_of_obj? ho)]; exact ho,
        ObjOK.withFns _ _ _ hfree (hgrow.objOK (hok.pushEnv hs))⟩
    · rw [h'] at hd
      cases hd
      obtain ⟨vt, hvt, hf⟩ := h.fd _ (List.getElem_mem hi)
      obtain ⟨⟨nm, ps, rp, b, hfn⟩, _⟩ := h.norm _ (List.getElem_mem hi)
      have ho := scopeState_obj?_new (s := s) (r₀ := r₀) (body := body) (2 * i)
      rw [(fnObjs_get _ _ _ _ _ i hi).1] at ho
      refine ⟨_, ho, ?_, ?_⟩
      · obtain ⟨a, r, ps', rest, res, hF⟩ : ∃ a r ps rest res, vt.ty = .fn a r ps rest res := by
          generalize hT : vt.ty = T at hf
          generalize hgf : fds[i].2 = g at hf
          cases hf; exact ⟨_, _, _, _, _, rfl⟩
        simp only [declTy, hvt, Option.map_some, Option.getD_some, hF, Ty.subst_fn]
        exact ⟨_, _, _, _, _, rfl⟩
      simp only [Logic.closureObj]
      have hdt : declTy ds fds[i].1 = vt.ty := by simp [declTy, hvt]
      refine ⟨fds[i].2, (moduleOuter cw).extend ds, vt.ty, [], rfl, by rw [hfn]; rfl, hf, hΓ, ?_,
        by rw [hdt], rfl, (fun _ h' => by cases h'), hflow, ?_⟩
      · have := List.all_eq_true.mp h.wf _ (lookup_mem hvt)
        simpa [Ctx.wf, Ctx.extend, moduleOuter] using this
      · intro y hy l bs t hr hw hm
        obtain ⟨vt', hvt'⟩ := Option.isSome_iff_exists.mp (hflow.scope y l bs t hr hw hm)
        have hmut : vt'.mutable = true := by
          generalize hT : vt.ty = T at hf
          generalize hgf : fds[i].2 = g at hf hy
          cases hf with
          | mk _ _ _ _ _ _ _ _ _ _ _ _ _ ha =>
            have := List.all_eq_true.mp ha y hy
            simpa [hvt'] using this
        obtain ⟨l', b', bs', hb', _, _, _, _, _, hsh⟩ := hflow.vars y vt' hvt'
        rw [Resolves.unique hr hb'.1]
        exact hsh hmut (h.cov _ (List.getElem_mem hi) y hy)
  refine ⟨hext, hstore, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [scopeState_objs_size]; omega, by simp [scopeState], fun l e he => ?_,
      fun l o ho => .inr (by rw [scopeState_obj?_old (Logic.lt_of_obj? ho)]; exact ho), fun l len w h' => ?_,
      rfl, rfl, fun l e e' h₁ h₂ => by rw [hold _ (Logic.lt_of_env? h₁), h₁] at h₂; cases h₂; rfl, rfl⟩
    · exact ⟨e, by rw [hold _ (Logic.lt_of_env? he)]; exact he, rfl, rfl, rfl, fun _ => rfl,
        fun _ b hb hi => ⟨b, hb, hi⟩⟩
    · cases hlo : s.obj? l with
      | none => rw [hlo] at h'; cases h'
      | some o =>
        rw [hlo] at h'
        exact ⟨len, w, by rw [scopeState_obj?_old (Logic.lt_of_obj? hlo), hlo]; exact h', Nat.le_refl _⟩
  · intro l bs x t e e' _ _ he he'
    rw [hold _ (Logic.lt_of_env? he), he] at he'
    cases he'
    exact .inl rfl
  · intro l d h₁ h₂
    rcases withFns_objs_cases _ s.objs.size fds l with h₃ | ⟨i, hi, rfl, h₄⟩
    · rw [h₃] at h₁; simp only [StoreTy.withEnv] at h₁; rw [h₁] at h₂; cases h₂
    · rw [h₄] at h₁
      cases h₁
      exact ⟨by omega, fun _ _ h' => by cases h'⟩
  · intro l bs h₁ h₂
    rw [hWenv.1] at h₁
    simp only [StoreTy.withEnv] at h₁
    split at h₁
    · rename_i hl'; rw [hl']; exact Nat.le_refl _
    · rw [h₁] at h₂; cases h₂
  · intro hfc l o c ho hk
    by_cases hl' : l < s.objs.size
    · rw [scopeState_obj?_old hl'] at ho
      exact hfc l o c ho hk
    · obtain ⟨j, rfl⟩ : ∃ j, l = s.objs.size + j := ⟨l - s.objs.size, by lomega⟩
      rw [scopeState_obj?_new] at ho
      obtain ⟨i, hi, hc⟩ := fnObjs_mem ho
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp only [Logic.closureObj, ObjKind.closure.injEq] at hk
        subst hk
        exact ⟨_, rfl, (h.norm _ (List.getElem_mem hi)).2⟩
      · simp [Logic.prototypeObj] at hk

end entry

/-! ## Linked modules -/

/-- The types of a module's import bindings, then its top-level declarations. -/
def moduleDecls (p : Program) (D : List (List (String × VarTy))) (i : Nat) : Option (List (String × VarTy)) := do
  let pm ← p.modules[i]?
  let decls ← D[i]?
  let imps ← pm.module.imports.mapM fun ie => (p.importTy D pm ie).map (ie.localName, ·)
  pure (imps ++ decls)

/-- The bindings a module's closures assign. -/
abbrev bodyCw (pm : ProgramModule) : List String := (Stmt.summaries pm.module.body).innerAssigned

/-- The module `i` of a program is linked to the record `menv`: after the global record, it binds the
module's imports and declarations, typed as declared, its function declarations initialized. -/
def Linked (p : Program) (D : List (List (String × VarTy))) (W : StoreTy) (s : State) (i : Nat)
    (menv : EnvLoc) : Prop :=
  ∃ pm ds e, p.modules[i]? = some pm ∧ moduleDecls p D i = some ds ∧ s.env? menv = some e ∧
    e.outer = some s.globalEnv ∧ e.thisBinding = some moduleThis ∧ e.unmodelled = [] ∧
    W.envs menv = some (blockTy [] ds) ∧ W.shared menv = blockShared (moduleOuter (bodyCw pm)) ds ∧
    (ds.map (·.1)).Nodup ∧ (∀ x, (e.vars.lookup x).isSome = (ds.lookup x).isSome) ∧
    (∀ x vt b, ds.lookup x = some vt → e.vars.lookup x = some b → vt.mutable = true → b.mutable = true) ∧
    InitIn s menv ((functionDecls pm.module.body).map (·.1))

theorem Linked.preserve {p : Program} {D : List (List (String × VarTy))} {W W' : StoreTy} {s s' : State}
    {i : Nat} {menv : EnvLoc} (h : Linked p D W s i menv) (hp : Preserves W s s') (hw : W ≼ W') :
    Linked p D W' s' i menv := by
  obtain ⟨pm, ds, e, hpm, hds, he, ho, ht, hu, hW, hsh, hnd, hn, hm, hi⟩ := h
  obtain ⟨e', he', ho', ht', hu', hv', _⟩ := hp.envs _ _ he
  obtain ⟨hW', hsh'⟩ := hw.2 _ _ hW
  refine ⟨pm, ds, e', hpm, hds, he', by rw [ho', ho, hp.globalEnv], by rw [ht', ht], by rw [hu', hu], hW',
    by rw [hsh', hsh], hnd, fun x => by rw [lookup_isSome_eq hv', hn], fun x vt b hvt hb hmut => ?_, hi.preserve hp⟩
  have := hv' x
  rw [hb] at this
  cases hb₀ : e.vars.lookup x with
  | none => rw [hb₀] at this; cases this
  | some b₀ =>
    rw [hb₀] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this]
    exact hm x vt b₀ hvt hb₀ hmut

theorem Linked.withModules {p : Program} {D : List (List (String × VarTy))} {W : StoreTy} {s : State}
    {i : Nat} {menv : EnvLoc} (ms : Array ModuleRecord) (h : Linked p D W s i menv) :
    Linked p D W { s with modules := ms } i menv := h

theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome = true) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
    obtain ⟨r, hr⟩ := mapM_isSome (l := l) (fun a' ha' => h a' (by simp [ha']))
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr]⟩

theorem mem_getElem_of_mem {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ i, ∃ hi : i < l.length, l[i] = a :=
  List.getElem_of_mem h

/-- The scope facts of a module of a typed program whose import targets are linked. -/
theorem HasModule.moduleScope {p : Program} {D : List (List (String × VarTy))} {i : Nat}
    {decls : List (String × VarTy)} {sig : List (String × Ty)} {pm : ProgramModule} {W : StoreTy} {s : State}
    {r : ModuleRecord} (h : HasModule p D i decls sig) (hpm : p.modules[i]? = some pm) (hD : D[i]? = some decls)
    (hr : r.source = pm.module ∧ r.loaded = pm.resolved)
    (htgt : ∀ ie ∈ pm.module.imports, ∀ n j k y, ie.importName = .name n → pm.resolved.lookup ie.moduleRequest = some j →
      p.resolveExport j n = some (.resolved (.binding k y)) →
      ∃ rk t, s.modules[k]? = some rk ∧ rk.environment = some t ∧ Linked p D W s k t) :
    ∃ imps ims, moduleDecls p D i = some (imps ++ decls) ∧
      pm.module.imports.mapM (importEntry p s.modules r) = some ims ∧
      ModuleScope W s ims (imps ++ decls) (bodyCw pm) pm.module.body := by
  have hfo := h.fragment hpm
  cases h with
  | mk hpm' hm hreq hci hce hcs himps hx hsusp hn hmu hfresh hdw hΓ hfun hbody hsig he hexn =>
  rename_i pm' m imps Γ Φend
  rw [hpm] at hpm'
  cases hpm'
  subst hm
  subst hΓ
  have hndd := fresh_nodup hfresh
  have hmd : moduleDecls p D i = some (imps ++ decls) := by simp [moduleDecls, hpm, hD, himps]
  obtain ⟨hlenI, hgetI⟩ := mapM_some himps
  -- an import's type and entry come from the same resolution
  have hres : ∀ idx (hidx : idx < pm.module.imports.length) (hi' : idx < imps.length),
      ∃ n j k y vt, pm.module.imports[idx].importName = .name n ∧
        pm.resolved.lookup pm.module.imports[idx].moduleRequest = some j ∧
        p.resolveExport j n = some (.resolved (.binding k y)) ∧ (D[k]?).bind (·.lookup y) = some vt ∧
        vt.mutable = false ∧ imps[idx] = (pm.module.imports[idx].localName, vt) := by
    intro idx hidx hi'
    have hty := hgetI idx hidx hi'
    generalize pm.module.imports[idx] = ie at hty ⊢
    obtain ⟨vt, hvt, hvi⟩ := Option.map_eq_some_iff.mp hty
    unfold Program.importTy at hvt
    split at hvt
    · cases hvt
    · rename_i n hn
      split at hvt
      · cases hvt
      · rename_i j hj
        split at hvt
        · rename_i k y hk
          split at hvt
          · rename_i vt' hvt'
            split at hvt
            · cases hvt
            · rename_i hmut
              cases hvt
              exact ⟨n, j, k, y, _, hn, hj, hk, hvt', by simpa using hmut, hvi.symm⟩
          · cases hvt
        · cases hvt
  have hent : ∀ ie ∈ pm.module.imports, (importEntry p s.modules r ie).isSome = true := by
    intro ie hie
    obtain ⟨idx, hidx, rfl⟩ := mem_getElem_of_mem hie
    obtain ⟨n, j, k, y, vt, hn, hj, hk, _, _, _⟩ := hres idx hidx (by rw [hlenI]; exact hidx)
    obtain ⟨rk, t, hrk, ht, _⟩ := htgt _ hie n j k y hn hj hk
    simp [importEntry, hn, hr.2, hj, hk, hrk, ht]
  obtain ⟨ims, hims⟩ := mapM_isSome hent
  obtain ⟨hlenE, hgetE⟩ := mapM_some hims
  refine ⟨imps, ims, hmd, hims, ?_⟩
  have hnames : ims.map (·.1) = imps.map (·.1) := by
    apply List.ext_getElem (by simp [hlenE, hlenI])
    intro idx h₁ h₂
    simp only [List.length_map] at h₁ h₂
    simp only [List.getElem_map]
    have hidx : idx < pm.module.imports.length := by rw [← hlenE]; exact h₁
    obtain ⟨n, j, k, y, vt, hn', hj, hk, _, _, himp⟩ := hres idx hidx h₂
    have he' := hgetE idx hidx h₁
    rw [himp]
    simp only [importEntry, hn', hr.2, hj, hk] at he'
    obtain ⟨t, _, ht⟩ := Option.map_eq_some_iff.mp he'
    rw [← ht]
  have hndi : (imps.map (·.1) ++ decls.map (·.1)).Nodup := by simpa using hndd
  have hdsl : ∀ x, x ∈ decls.map (·.1) → (imps ++ decls).lookup x = decls.lookup x := by
    intro x hx
    rw [List.lookup_append, lookup_none_of_not_mem_keys (fun hm => (List.nodup_append.mp hndi).2.2 x hm x hx rfl),
      Option.none_or]
  have hpairs := map_pair_eq _ _ decls _ hn hmu
  have hperm := scopeNames_perm hfo
  have hmem : ∀ x m', (x, m') ∈ scopeNames pm.module.body → ∃ vt, decls.lookup x = some vt ∧ vt.mutable = m' := by
    intro x m' h'
    rw [← hpairs] at h'
    obtain ⟨⟨y, vt⟩, hy, he'⟩ := List.mem_map.mp h'
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    exact ⟨vt, nodup_mem_lookup (List.nodup_append.mp hndi).2.1 hy, rfl⟩
  have hdn : (scopeNames pm.module.body).map (·.1) = decls.map (·.1) := by rw [← hpairs]; simp
  have hnd : ((lexicalNames pm.module.body).map (·.1) ++ (functionDecls pm.module.body).map (·.1)).Nodup := by
    have h2 := (hperm.map (·.1)).nodup_iff.mp (hdn ▸ (List.nodup_append.mp hndi).2.1)
    simpa [Function.comp_def] using h2
  have hdeclnames : ∀ x, x ∈ (lexicalNames pm.module.body).map (·.1) ++ (functionDecls pm.module.body).map (·.1) →
      x ∈ decls.map (·.1) := by
    intro x hx
    rw [← hdn]
    have : x ∈ (lexicalNames pm.module.body ++ (functionDecls pm.module.body).map fun p => (p.1, false)).map (·.1) := by
      simpa [Function.comp_def] using hx
    exact (hperm.map (·.1)).mem_iff.mpr this
  refine ⟨hfresh, hdw, fun x t y hx => ?_, fun x m' hxm => ?_, fun x vt hx => ?_, fun q hq => ?_, hnd,
    fun x hx => ?_, fun q hq => functionDecls_fragment hfo hq,
    fun q hq => covers_functionDecls (Γ := moduleOuter (bodyCw pm)) (fun _ h' => h') hq⟩
  · -- an import binding and its target
    obtain ⟨idx, hidx, hie⟩ := mem_getElem_of_mem (lookup_mem hx)
    have hidx' : idx < pm.module.imports.length := by rw [← hlenE]; exact hidx
    obtain ⟨n, j, k, y', vt, hn', hj, hk, hvt, hmut, himp⟩ := hres idx hidx' (by rw [hlenI, ← hlenE]; exact hidx)
    have he' := hgetE idx hidx' hidx
    rw [hie] at he'
    simp only [importEntry, hn', hr.2, hj, hk] at he'
    obtain ⟨t', hbind, hxt⟩ := Option.map_eq_some_iff.mp he'
    obtain ⟨rk, hrk, hrkt⟩ := Option.bind_eq_some_iff.mp hbind
    simp only [Prod.mk.injEq] at hxt
    obtain ⟨hxl, ht', hy'⟩ := hxt
    subst ht' hy'
    obtain ⟨rk', t'', hrk', hrkt'', hlk⟩ := htgt _ (List.getElem_mem hidx') n j k y' hn' hj hk
    rw [hrk] at hrk'
    cases hrk'
    have hrkt₀ : rk.environment = some t' := hrkt
    rw [hrkt₀] at hrkt''
    cases hrkt''
    obtain ⟨pmk, dsk, ek, hpmk, hdsk, hek, heko, _, _, hWk, hshk, hndk, hnk, _, _⟩ := hlk
    obtain ⟨declsk, hDk, hyk⟩ := Option.bind_eq_some_iff.mp hvt
    have hdskm : (y', vt) ∈ dsk := by
      simp only [moduleDecls, hpmk, hDk] at hdsk
      cases hm : List.mapM (fun ie => Option.map (fun x => (ie.localName, x)) (p.importTy D pmk ie)) pmk.module.imports with
      | none => simp [hm] at hdsk
      | some impsk =>
        have hdk' : impsk ++ declsk = dsk := by simpa [hm] using hdsk
        rw [← hdk']
        exact List.mem_append_right _ (lookup_mem hyk)
    have hyl := nodup_mem_lookup hndk hdskm
    refine ⟨vt, nodup_mem_lookup hndd (List.mem_append_left _ (by rw [← hxl, ← himp]; exact List.getElem_mem _)),
      hmut, blockTy [] dsk, ek, hWk, blockTy_mem hyl, fun hsh' => ?_, hek, heko, by rw [hnk, hyl]; rfl⟩
    rw [hshk, blockShared_iff hndk hyl] at hsh'
    rw [hmut] at hsh'
    exact Bool.false_ne_true hsh'.1
  · obtain ⟨vt, hvt, hm'⟩ := hmem x m' (hperm.mem_iff.mpr (List.mem_append_left _ hxm))
    exact ⟨vt, by rw [hdsl x (by rw [← hdn]; exact List.mem_map.mpr ⟨_, hperm.mem_iff.mpr (List.mem_append_left _ hxm), rfl⟩), hvt], hm'⟩
  · have hxm : x ∈ imps.map (·.1) ++ decls.map (·.1) := by
      simpa using (List.mem_map.mpr ⟨(x, vt), lookup_mem hx, rfl⟩ : x ∈ (imps ++ decls).map (·.1))
    rcases List.mem_append.mp hxm with hxi | hxd
    · left
      rw [← hnames] at hxi
      exact lookup_isSome_of_mem hxi
    · right
      rw [← hdn] at hxd
      have h' := (hperm.map (·.1)).mem_iff.mp hxd
      simp only [List.map_append, List.mem_append, List.map_map, Function.comp_def] at h'
      rcases h' with h' | h'
      · exact .inl h'
      · exact .inr h'
  · obtain ⟨vt, hvt, _⟩ := hmem q.1 false
      (hperm.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))
    have hds := hdsl q.1 (hdeclnames q.1 (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))
    exact ⟨vt, by rw [hds, hvt], hfun q.1 q.2 vt (functionDecls_mem hq)
      (show ((moduleOuter (bodyCw pm)).extend (imps ++ decls)).lookup q.1 = some vt by
        rw [Ctx.extend_lookup, hds, hvt]; rfl)⟩
  · apply lookup_none_of_not_mem_keys
    rw [hnames]
    intro hm
    exact (List.nodup_append.mp hndi).2.2 x hm x (hdeclnames x hx) rfl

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

end JS.Types
