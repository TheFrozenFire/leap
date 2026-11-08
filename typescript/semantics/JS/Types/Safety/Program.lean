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

end JS.Types
