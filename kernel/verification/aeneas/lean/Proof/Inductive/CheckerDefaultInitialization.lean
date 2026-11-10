import Proof.Inductive.CheckerInitialization
import Proof.Nbe.StoreReset
import Proof.Levels.Initialization
import Proof.Reader.DeclarationCapture
import Proof.Nbe.StoredSyntax
import Proof.Nbe.FrameStorageBE

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The default store has its structural storage invariant, only unused values and no evaluated locals. -/
private theorem store_default_initial_facts {store names environment} (W : World)
    (created : nbe.Store.Insts.CoreDefaultDefault.default = ok store) :
    StoreInv W ⟨names, store, environment⟩ ∧
      (∀ v value, (Rd.mk names store environment).slotVal v = some value → value = .Unused) ∧
      store.locals.val = [] ∧
      ∀ (e : nbe.EnvId) (node : nbe.EnvNode), store.envs.val[e.val]? = some node → node.frame = nbe.NONE := by
  have root := store_default_root (names := names) (environment := environment) created
  have emptyLevels := store_default_emptyLevels (names := names) (environment := environment) created
  have frameStorage := store_default_frameStorage (names := names) (environment := environment) created
  have extended := (defaultStore_spec store created names environment W).2.2.2.2.2
  unfold nbe.Store.Insts.CoreDefaultDefault.default at created
  simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,
    table.Table.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.new,
    nbe.EnvId.Insts.CoreDefaultDefault.default, nbe.V.Insts.CoreDefaultDefault.default,
    nbe.List.Insts.CoreDefaultDefault.default,
    Pair.Insts.CoreDefaultDefault.default, TupleVUT.Insts.CoreDefaultDefault.default,
    Tuple.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default,
    bind_ok, bind_tc_ok] at created
  obtain ⟨u, universes, created⟩ := bind_eq_ok created
  have wf := Levels.universes_default_wf (names := names) universes
  have spine := store_init_spineMetadata rfl created
  unfold nbe.Store.init at created
  simp only [nbe.Slot.new, bind_ok] at created
  obtain ⟨vals, valsCall, created⟩ := bind_eq_ok created
  obtain ⟨spines, spineCall, created⟩ := bind_eq_ok created
  obtain ⟨envs, envCall, created⟩ := bind_eq_ok created
  obtain ⟨empty, _, created⟩ := bind_eq_ok created
  obtain ⟨lists, listCall, created⟩ := bind_eq_ok created
  obtain ⟨empty', _, created⟩ := bind_eq_ok created
  obtain ⟨⟨_, ids⟩, _, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  have valsShape := vec_push valsCall
  have spineShape := vec_push spineCall
  have envShape := vec_push envCall
  have listShape := vec_push listCall
  refine ⟨⟨extended, ?_, ?_, root, emptyLevels, spine, wf, ?_, ?_, frameStorage⟩, ?_, rfl, ?_⟩
  · intro v n levels cls spine found
    by_cases zero : v.val = 0 <;> simp [Rd.slotVal, valsShape, zero] at found
  · simp [spineShape]
  · intro v term found
    by_cases zero : v.val = 0 <;> simp [Rd.slotVal, valsShape, zero] at found
  · constructor <;> simp [valsShape, spineShape, envShape, listShape, U32.max, U32.numBits]
  · intro v value found
    by_cases zero : v.val = 0 <;> simp [Rd.slotVal, valsShape, zero] at found
    exact found.symm
  · intro e node present
    by_cases zero : e.val = 0 <;> simp [envShape, zero] at present
    subst node
    rfl

/-- The default evaluator store has the structural storage invariant in every declaration world. -/
theorem store_default_invariant {store names environment} (W : World)
    (created : nbe.Store.Insts.CoreDefaultDefault.default = ok store) :
    StoreInv W ⟨names, store, environment⟩ :=
  (store_default_initial_facts W created).1

/-- Engine creation retains every store field except its scope table. -/
theorem engine_new_store_shape {terms nodes metadata environment store params unsafe_ partial_ engine}
    (created : nbe.Engine.new terms nodes metadata environment store params unsafe_ partial_ = ok engine) :
    ∃ scopes, engine.s = {store with scopes := scopes} := by
  unfold nbe.Engine.new at created
  repeat' (first | (cases Result.ok_injective created; exact ⟨_, rfl⟩) |
    obtain ⟨_, _, created⟩ := bind_eq_ok created)

/-- Checker creation retains every store field except the scope table and local-context identity. -/
theorem checker_new_store_shape {terms environment store params checker}
    (created : check.Checker.new terms environment store params = ok checker) :
    ∃ scopes context, checker.en.s = {store with scopes := scopes, context := context} := by
  unfold check.Checker.new at created
  obtain ⟨middle, context, created⟩ := bind_eq_ok created
  unfold nbe.Store.new_local_context at context
  obtain ⟨_, _, context⟩ := bind_eq_ok context
  cases Result.ok_injective context
  obtain ⟨engine, call, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  obtain ⟨scopes, shape⟩ := engine_new_store_shape call
  exact ⟨scopes, _, shape⟩

/-- Scope issuance and context selection preserve the evaluator's structural store invariant. -/
theorem store_invariant_scope_context {W names store environment scopes context}
    (invariant : StoreInv W ⟨names, store, environment⟩) :
    StoreInv W ⟨names, {store with scopes := scopes, context := context}, environment⟩ := by
  have growth : StoreExtends ⟨names, store, environment⟩
      ⟨names, {store with scopes := scopes, context := context}, environment⟩ :=
    ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun _ _ h => h, fun _ _ h => h, .refl _⟩
  exact ⟨invariant.extended, invariant.classes, invariant.emptySpine,
    invariant.rootEnv.mono growth, growth.lvls invariant.emptyLevels, invariant.spines,
    invariant.universes, invariant.strings,
    ⟨invariant.bounds.vals, invariant.bounds.envs, invariant.bounds.spines, invariant.bounds.lists⟩,
    invariant.frameStorage⟩

/-- Creating a checker from the default store establishes every structural store clause of the evaluator invariant. -/
theorem checker_new_default_storeInvariant {terms environment store params checker names} (W : World)
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : check.Checker.new terms environment store params = ok checker) :
    StoreInv W (Rd.ofEngine names checker.en) := by
  obtain ⟨scopes, context, shape⟩ := checker_new_store_shape created
  have environmentEq := (checker_new_shape created).2.1
  change StoreInv W ⟨names, checker.en.s, checker.en.env⟩
  rw [shape, environmentEq]
  exact store_invariant_scope_context (store_default_invariant W default)

/-- Engine creation changes the scope table but retains the local cache. -/
theorem engine_new_local_ids {terms nodes metadata environment store params unsafe_ partial_ engine}
    (created : nbe.Engine.new terms nodes metadata environment store params unsafe_ partial_ = ok engine) :
    engine.s.local_ids = store.local_ids := by
  obtain ⟨_, shape⟩ := engine_new_store_shape created
  rw [shape]

/-- Checker creation retains the local cache while issuing its new context. -/
theorem checker_new_local_ids {terms environment store params checker}
    (created : check.Checker.new terms environment store params = ok checker) :
    checker.en.s.local_ids = store.local_ids := by
  obtain ⟨_, _, shape⟩ := checker_new_store_shape created
  rw [shape]

/-- Default-store checker creation has a matching empty frame without a local-cache freshness premise. -/
theorem checker_new_default_frameMatches {terms environment store params checker W names parameters}
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : check.Checker.new terms environment store params = ok checker)
    (universes : List.Forall₂ (CNameReads environment) params.val parameters) :
    FrameMatches W names (checkerInitialFrame checker.en parameters) checker.en := by
  apply checker_new_frameMatches created universes
  intro index ty value
  rw [checker_new_local_ids created]
  exact (defaultStore_spec store default names environment W).1.localIds _


/-- Issuing the first engine scope installs exactly its own universe and flag key. -/
theorem engine_new_first_scope {terms nodes metadata environment store params unsafe_ partial_ engine}
    (empty : store.scopes.contents.entries = [])
    (created : nbe.Engine.new terms nodes metadata environment store params unsafe_ partial_ = ok engine) :
    ∀ ps u p scope, Kernel.Model.FiniteMap.lookup engine.s.scopes.contents (ps, u, p) = some scope →
      ps = params ∧ u = unsafe_ ∧ p = partial_ ∧ scope = engine.scope := by
  unfold nbe.Engine.new at created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨next, _, created⟩ := bind_eq_ok created
  obtain ⟨copied, cloned, created⟩ := bind_eq_ok created
  have same := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) cloned
  subst copied
  obtain ⟨⟨entry, back⟩, entered, created⟩ := bind_eq_ok created
  unfold std.collections.hash.map.HashMap.entry at entered
  simp only [empty, Kernel.Model.FiniteMap.search, bind_ok] at entered
  split at entered
  · cases Result.ok_injective entered
    obtain ⟨⟨scope, orBack⟩, inserted, created⟩ := bind_eq_ok created
    simp only [std.collections.hash.map.Entry.or_insert] at inserted
    cases Result.ok_injective inserted
    repeat' (first
      | dsimp! only at created
      | simp only [lift, bind_ok] at created
      | (guard_cursor_bind created; obtain ⟨_, _, created⟩ := bind_eq_ok created))
    cases Result.ok_injective created
    intro ps u p scope found
    by_cases equal : (ps, u, p) = (params, unsafe_, partial_)
    · cases equal
      rw [Kernel.Model.FiniteMap.lookup_put_same] at found
      exact ⟨rfl, rfl, rfl, (Option.some.inj found).symm⟩
    · rw [Kernel.Model.FiniteMap.lookup_put_other _ _ _ _ equal] at found
      simp only [Kernel.Model.FiniteMap.lookup, empty, List.find?_nil, Option.map_none] at found
      cases found
  · simp at entered

/-- A default-store checker issues a scope whose cache entry reads exactly its formal universe parameters. -/
theorem checker_new_default_scope_cache {terms environment store params checker parameters} {names : verified_arena.Arena env.NameKey} {W : World}
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : check.Checker.new terms environment store params = ok checker)
    (universes : List.Forall₂ (CNameReads environment) params.val parameters) :
    ∀ ps u p scope, Kernel.Model.FiniteMap.lookup checker.en.s.scopes.contents (ps, u, p) = some scope →
      List.Forall₂ (CNameReads environment) ps.val parameters ∧ scope = checker.en.scope := by
  have empty : store.scopes.contents.entries = [] := by
    have vacant := (defaultStore_spec store default names environment W).1.scopes
    cases entries : store.scopes.contents.entries with
    | nil => rfl
    | cons first tail =>
      have impossible := vacant first.1
      simp [Kernel.Model.FiniteMap.lookup, entries] at impossible
  unfold check.Checker.new at created
  obtain ⟨middle, context, created⟩ := bind_eq_ok created
  have unchanged : middle.scopes = store.scopes := by
    unfold nbe.Store.new_local_context at context
    obtain ⟨_, _, context⟩ := bind_eq_ok context
    cases Result.ok_injective context
    rfl
  obtain ⟨engine, call, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  intro ps u p scope found
  obtain ⟨same, _, _, equal⟩ := engine_new_first_scope (by simpa only [unchanged] using empty) call ps u p scope found
  subst ps
  exact ⟨universes, equal⟩


/-- Empty evaluator caches retain their evidence while a checker issues a certified scope and selects a local context. -/
private theorem cache_scope_context_of_empty {W G names store environment scopes context}
    (he : CachesEmpty ⟨names, store, environment⟩)
    (hs : SurvivorsOK W G.locals ⟨names, store, environment⟩)
    (scopeKeys : ∀ ps u p scope, Kernel.Model.FiniteMap.lookup scopes.contents (ps, u, p) = some scope →
      ∃ parameters, List.Forall₂ (fun parameter nm => ∃ leanName, NameReads names parameter leanName ∧
        nm = ConLeche.Name.ofLeanName leanName) ps.val parameters ∧ G.scopes scope.val = some parameters) :
    CacheOK W G ⟨names, {store with scopes := scopes, context := context}, environment⟩ where
  types v t ht := by rw [he.types v] at ht; cases ht
  infer k t stamp ht := absurd ht (he.infer k _)
  eval k v ht := absurd ht (he.eval k _)
  domains v slot hs' hd := absurd (he.memos v slot hs').1 hd
  whnf v slot r hs' hm := by simp [Memo, (he.memos v slot hs').2.1] at hm
  red v slot r hs' hm := by simp [Memo, (he.memos v slot hs').2.2] at hm
  equal i hi k hk := absurd hk (he.equal i hi k)
  checked k t hk := absurd hk (he.checked k _)
  props v b hp := by rw [he.props v] at hp; cases hp
  constTypes n l t ht := by rw [he.constTypes _] at ht; cases ht
  unfolded n l t ht := by rw [he.unfolded _] at ht; cases ht
  rules recursor rhs l t ht := by rw [he.rules _] at ht; cases ht
  native := hs.native
  signatures := hs.signatures
  consts k v hk := absurd hk (he.consts k _)
  literals e v hl := by rw [he.literals e] at hl; cases hl
  constInfer k t l c hk := absurd hk (he.constInfer k _)
  stringTypes e sc t hst := by rw [he.stringTypes _] at hst; cases hst
  levelEqs := fun key answer hk => absurd hk (he.levelEqs key answer)
  scopes := scopeKeys
  sorts l v hl := by rw [he.sorts l] at hl; cases hl
  natIds b v hb := by rw [he.natIds b] at hb; cases hb
  vars k v hk := absurd hk (he.vars k _)
  heads k v hk := absurd hk (he.heads k _)
  apps k v hk := absurd hk (he.apps k _)
  projApps f el v hp := by rw [he.projApps _] at hp; cases hp
  extended k e hk := absurd hk (he.extended k _)
  frameIds h f hk := absurd hk (he.frameIds h _)
  pruned e node hn hp := absurd (he.pruned e node hn) hp
  substIds n l s hsi := by rw [he.substIds _] at hsi; cases hsi
  substLevels s l r hl := by rw [he.substLevels _] at hl; cases hl
  substLists s l r hl := by rw [he.substLists _] at hl; cases hl
  imported l r hl := by rw [he.imported l] at hl; cases hl
  constLists e l hl := by rw [he.constLists e] at hl; cases hl
  listIds := he.listIds
  localIds c i ty value v hl := by rw [he.localIds _] at hl; cases hl

/-- A fresh checker ghost has its single issued checking scope, no evaluated locals, and only independent default-store handles. -/
def checkerInitialGhost (engine : nbe.Engine) (parameters : List ConLeche.Name) : Ghost where
  scopes := fun scope => if scope = engine.scope.val then some parameters else none
  locals := fun _ _ => none
  handles := ⟨fun _ => .independent, fun _ => .independent, fun _ => .independent⟩

/-- Empty default caches and the actual issued scope establish the new checker's cache invariant. -/
theorem checker_new_default_cache {terms environment store params checker names parameters} (W : World)
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : check.Checker.new terms environment store params = ok checker)
    (nameKeys : names = environment.name_keys)
    (universes : List.Forall₂ (CNameReads environment) params.val parameters) :
    CacheOK W (checkerInitialGhost checker.en parameters) (Rd.ofEngine names checker.en) := by
  obtain ⟨scopes, context, shape⟩ := checker_new_store_shape created
  have environmentEq := (checker_new_shape created).2.1
  obtain ⟨empty, native, signatures, _⟩ := defaultStore_spec store default names environment W
  have survivors : SurvivorsOK W (checkerInitialGhost checker.en parameters).locals ⟨names, store, environment⟩ := by
    constructor
    · intro nm found
      rw [native nm] at found
      cases found
    · intro nm signature index found
      rw [signatures nm] at found
      cases found
  change CacheOK W (checkerInitialGhost checker.en parameters) ⟨names, checker.en.s, checker.en.env⟩
  rw [shape, environmentEq]
  apply cache_scope_context_of_empty empty survivors
  intro ps u p scope found
  have actual : Kernel.Model.FiniteMap.lookup checker.en.s.scopes.contents (ps, u, p) = some scope := by
    simpa only [shape] using found
  obtain ⟨reading, equal⟩ := checker_new_default_scope_cache (W := W) (names := names) default created universes ps u p scope actual
  refine ⟨parameters, ?_, ?_⟩
  · exact reading.imp (fun _ _ read => by
      obtain ⟨leanName, raw, equal⟩ := read
      exact ⟨leanName, by simpa only [nameKeys] using raw, equal⟩)
  · simp only [checkerInitialGhost, equal, ↓reduceIte]

/-- A freshly created checker freezes no source nodes or source metadata. -/
theorem checker_new_empty_views {terms environment store params checker}
    (created : check.Checker.new terms environment store params = ok checker) :
    checker.en.nodes.val = [] ∧ checker.en.meta.val = [] := by
  unfold check.Checker.new at created
  obtain ⟨_, _, created⟩ := bind_eq_ok created
  obtain ⟨engine, call, created⟩ := bind_eq_ok created
  cases Result.ok_injective created
  obtain ⟨_, nodes, metadata, _⟩ := engine_new_shape call
  rw [nodes, metadata]
  exact ⟨rfl, rfl⟩

/-- A default-store engine has no framed environments, for arbitrary frozen source views and checking flags. Every selected-frame storage requirement therefore holds. -/
theorem engine_new_default_frameStorage {terms nodes metadata environment store params unsafe_ partial_ engine names} (W : World)
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : nbe.Engine.new terms nodes metadata environment store params unsafe_ partial_ = ok engine) :
    FrameStorage (Rd.ofEngine names engine) := by
  obtain ⟨_, _, _, frames⟩ := store_default_initial_facts (names := names) (environment := environment) W default
  obtain ⟨_, shape⟩ := engine_new_store_shape created
  intro e node present framed
  exact (framed (frames e node (by simpa only [shape] using present))).elim

/-- A default-store checker has no framed environments, so every mask-selected storage requirement holds. -/
theorem checker_new_default_frameStorage {terms environment store params checker names} (W : World)
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : check.Checker.new terms environment store params = ok checker) :
    FrameStorage (Rd.ofEngine names checker.en) := by
  obtain ⟨_, _, _, frames⟩ := store_default_initial_facts (names := names) (environment := environment) W default
  obtain ⟨_, _, shape⟩ := checker_new_store_shape created
  intro e node present framed
  exact (framed (frames e node (by simpa only [shape] using present))).elim

/-- A default-store checker starts in the full evaluator invariant once its declaration world and occupied source syntax are matched. Initialization issues its actual scope, starts empty local tables and keeps independent store handles. -/
theorem checker_new_default_inv {terms environment store params checker names parameters assignment} (W : World)
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : check.Checker.new terms environment store params = ok checker)
    (matching : StructuralWorldMatches W names checker.en)
    (stored : W.SyntaxStored)
    (wellformed : Terms.TermsWF terms environment assignment)
    (bound : (arenaData terms.scope.nodes).length ≤ U32.max)
    (universes : List.Forall₂ (CNameReads environment) params.val parameters) :
    Inv W (checkerInitialGhost checker.en parameters) (checkerInitialFrame checker.en parameters) names checker.en := by
  obtain ⟨scopes, context, shape⟩ := checker_new_store_shape created
  obtain ⟨termsEq, environmentEq, _⟩ := checker_new_shape created
  obtain ⟨nodesEmpty, metadataEmpty⟩ := checker_new_empty_views created
  have namesEq : names = environment.name_keys := matching.nameKeys.trans (congrArg env.Environment.name_keys environmentEq)
  have defaults := defaultStore_spec store default names environment W
  obtain ⟨_, valuesUnused, localsEmpty, _⟩ := store_default_initial_facts (names := names) (environment := environment) W default
  have unused : ∀ v value, (Rd.ofEngine names checker.en).slotVal v = some value → value = .Unused := by
    simpa only [Rd.slotVal, shape] using valuesUnused
  have noLocals : checker.en.s.locals.val = [] := by simpa only [shape] using localsEmpty
  have emptyScopes : store.scopes.contents.entries = [] := by
    cases entries : store.scopes.contents.entries with
    | nil => rfl
    | cons first tail =>
      have impossible := defaults.1.scopes first.1
      simp [Kernel.Model.FiniteMap.lookup, entries] at impossible
  have scopesBound : StoreScopeBoundsBT store := by
    intro entry present
    simp only [emptyScopes, List.not_mem_nil] at present
  have scopeBounds := checker_new_scope_bounds scopesBound created
  have originHandles : HandlesOK W (checkerInitialGhost checker.en parameters).handles (Rd.ofEngine names checker.en) := by
    obtain ⟨slots, envs, spines, root, empty, heads, unused, substitutions⟩ := defaults.2.2.2.2.1
    change HandlesOK W ⟨fun _ => .independent, fun _ => .independent, fun _ => .independent⟩
      ⟨names, checker.en.s, checker.en.env⟩
    rw [shape, environmentEq]
    exact ⟨slots, envs, spines, root, empty, heads, unused, substitutions⟩
  refine ⟨checker_new_default_frameMatches default created universes, rfl, ?_, matching,
    checker_new_default_storeInvariant W default created,
    checker_new_default_cache W default created namesEq universes,
    originHandles, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simp [checkerInitialGhost, checkerInitialFrame], scopeBounds⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i ty value present
      cases present
    · intro v value present usable
      have same := unused v value present
      subst value
      trivial
    · intro v lid spine present usable
      cases unused v _ present
  · constructor
    · intro i info present
      simp only [noLocals, List.getElem?_nil] at present
      cases present
    · intro key value present
      exact (defaults.1.eval key value (by simpa only [shape] using present)).elim
  · refine ⟨assignment, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [termsEq, environmentEq] using wellformed
    · rw [nodesEmpty]
      exact List.nil_prefix
    · rw [metadataEmpty]
      exact List.nil_prefix
    · intro handle node present
      rw [stored, ← matching.storage] at present
      exact present
    · simpa only [termsEq] using bound
  · constructor
    · intro v value present
      have same := unused v value present
      subst value
      trivial
    · intro i info present
      simp only [noLocals, List.getElem?_nil] at present
      cases present
    · intro i ty value present
      cases present
  · have clearable := defaults.1.clearable
    change StoreClearable checker.en.s
    rw [shape]
    exact ⟨clearable.infer, clearable.eval, clearable.equal, clearable.checked, clearable.consts,
      clearable.constInfer, clearable.vars, clearable.heads, clearable.apps, clearable.extended, clearable.frameIds⟩
  · change MemoPrefixes W ⟨names, checker.en.s, checker.en.env⟩
    rw [shape, environmentEq]
    constructor
    · intro v t hit
      rw [defaults.1.types v] at hit
      cases hit
    · intro key t scope hit
      exact (defaults.1.infer key (t, scope) hit).elim
    · intro v slot present set
      exact (set (defaults.1.memos v slot present).1).elim
    · intro v slot r present hit
      simp [Memo, (defaults.1.memos v slot present).2.1] at hit
    · intro v slot r present hit _
      simp [Memo, (defaults.1.memos v slot present).2.2] at hit
    · intro key t hit
      exact (defaults.1.checked key t hit).elim
  · intro c i declaration absent
    cases absent

/-- Source and phase certificates for default-store checker creation. The phase world matches the engine produced by the actual creation call. -/
def DefaultCheckerReady (names : verified_arena.Arena env.NameKey)
    (terms : term.Terms) (environment : env.Environment) (store : nbe.Store)
    (params : alloc.vec.Vec U32) : Prop :=
  nbe.Store.Insts.CoreDefaultDefault.default = ok store ∧
  ∃ (world : World) (parameters : List ConLeche.Name) (assignment : U32 → Option ConLeche.Expr),
    world.SyntaxStored ∧ Terms.TermsWF terms environment assignment ∧
    (arenaData terms.scope.nodes).length ≤ U32.max ∧
    List.Forall₂ (CNameReads environment) params.val parameters ∧
    ∀ checker, check.Checker.new terms environment store params = ok checker →
      StructuralWorldMatches world names checker.en

/-- Default-store source and phase readiness discharge the checker's initialization interface with the full evaluator invariant. -/
theorem checker_default_initialization (names : verified_arena.Arena env.NameKey) :
    Needs.CheckerInitialization (DefaultCheckerReady names)
      (fun engine => ∃ world ghost frame, Inv world ghost frame names engine) := by
  intro terms environment store params checker ready created
  obtain ⟨default, world, parameters, assignment, stored, wellformed, bound, universes, matching⟩ := ready
  exact ⟨world, checkerInitialGhost checker.en parameters, checkerInitialFrame checker.en parameters,
    checker_new_default_inv world default created (matching checker created) stored wellformed bound universes⟩

end Kernel.Proof.Inductive
