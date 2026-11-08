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

/-! ## Instantiating a module's scope -/

/-- The bindings of a module's imports, uninitialized and immutable (CreateImportBinding). -/
def importVars (imports : List (String × (EnvLoc × String))) : List (String × Binding) :=
  imports.map fun i => (i.1, { value := none, mutable := false })

/-- The `this` binding of a module's record. -/
def moduleThis : ThisBinding := { value := some .undefined, functionObject := none, newTarget := .undefined }

/-- The record of a module with its import bindings (NewModuleEnvironment, CreateImportBinding). -/
def importRec (g : EnvLoc) (imports : List (String × (EnvLoc × String))) : EnvRec :=
  { outer := some g, thisBinding := some moduleThis, vars := importVars imports, indirect := imports }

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
    (hl : RealmOK W s) (hg : GlobalOuter s)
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
      obtain ⟨b, hb, _⟩ := hl.globalInit x vt hx'
      have hmemb : (x, vt.ty) ∈ globals.map fun xv => (xv.1, xv.2.ty) :=
        List.mem_map.mpr ⟨(x, vt), lookup_mem_beq hx', rfl⟩
      have hmut' := globals_immutable hx'
      have hbx : BindingAt s n x s.globalEnv b :=
        ⟨.outer he (by rw [hxn]; rfl) (by rw [heu]; rfl) heo hb.1, hb.2⟩
      refine ⟨s.globalEnv, b, _, hbx, hl.globalTy, by simpa using hmemb, fun h => (by rw [hmut'] at h; cases h),
        fun v hv t ht => ?_, fun _ => (by rw [hl.globalShared]; simp), fun h => (by rw [hmut'] at h; cases h)⟩
      rw [htyOf, Ctx.extend_lookup, hd, Option.none_or] at ht
      simp only [moduleOuter, Ctx.lookup] at ht
      change (globals.lookup x).map (·.ty) = some t at ht
      rw [hx'] at ht
      cases ht
      simpa using hbt hbx hl.globalTy hmemb hv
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
      rw [hl.globalTy] at hwl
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

end JS.Types
