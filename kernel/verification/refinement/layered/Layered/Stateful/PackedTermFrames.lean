import Layered.Stateful.PackedPhys
import Layered.Stateful.CallFrames
import Layered.Check.ModuleTermReads
import Layered.Check.EnvInsert
import Layered.Terms.Hints
import Layered.Session.Declare

/-! Term growth and node construction preserve the common storage facts and the packed frame. -/

set_option autoImplicit false

open Classical KernelModel
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms
open Layered.Terms Layered.Check Layered.Session Layered.Sim
open Leap.Refinement.Models (vec_push_val vec_index_val slice_index_val usize_wrapping_succ_val)

namespace Layered.Stateful

/-- Extending the terms with their backing kept transports the common read facts. -/
theorem RepStoreCore.of_terms_growth {s : parse.Input} {t : term.Terms}
    {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (terms : TermsPhysOK t) (names : TermNamesIn t s.env.names)
    (termPrefix : TermsPrefix s.t t) (backing : TermsBackingKept s.t t)
    (levelMap : t.u.map.base.flat = s.t.u.map.base.flat) :
    RepStoreCore { s with t } rows := by
  have kept : EnvBackingKept s.env s.env := by simp [EnvBackingKept]
  exact {
    envRows := core.envRows
    keys := core.keys
    terms := terms
    termNames := names
    envNames := core.envNames
    envHandles := envHandlesIn_mono_terms core.terms.store.terms.store terms.store.terms.store
      core.terms.levels.mem terms.levels.mem core.envHandles termPrefix
    quotValid := core.quotValid
    unleased := Unleased.of_backing core.unleased kept backing
    compactNone := core.compactNone
    depsTail := core.depsTail
    hintBasesUnpacked := backing.hintBasesUnpacked core.hintBasesUnpacked
    declMap := core.declMap
    nameMap := core.nameMap
    nameIntern := core.nameIntern
    levelMap := fun map flat => core.levelMap map (levelMap.symm.trans flat)
  }

private theorem arenaCell_of_extension_read {T : Type} [ArenaRecord T]
    {a b : verified_arena.Arena T} (wf : ArenaWF a) (extend : ArenaExtends a b)
    {i : Nat} {x : T} (inBase : i < arenaLen a) (read : arenaCell b i = some x) :
    arenaCell a i = some x := by
  obtain ⟨y, original⟩ := wf.cells i inBase
  rw [extend i y original] at read
  cases Option.some.inj read
  exact original

/-- Extending the arenas and retaining the flat declaration base preserves the base image witness. -/
theorem extendingBase_of_arena_growth {s s' : parse.Input} {img : alloc.sync.Arc flat.Image}
    (ht : TermStoreWF s.t.scope) (ht' : TermStoreWF s'.t.scope)
    (nodes : TermArenasExtend s.t.scope s'.t.scope)
    (levels : ArenaExtends s.t.u.levels s'.t.u.levels)
    (displays : ArenaExtends s.env.names s'.env.names)
    (keys : ArenaExtends s.env.name_keys s'.env.name_keys)
    (levelsLe : arenaLen s.t.u.levels ≤ arenaLen s'.t.u.levels)
    (namesLe : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (decls : s'.env.decls.flat = s.env.decls.flat)
    (old : ExtendingBaseOK s img) : ExtendingBaseOK s' img := by
  obtain ⟨old⟩ := old
  refine ⟨{
    all := old.all
    baseFmt := old.baseFmt
    baseDir := old.baseDir
    baseV := old.baseV
    loaded := old.loaded
    decoded := old.decoded
    derived := old.derived
    tables := old.tables
    packedLe := old.packedLe.trans (arenaLen_le_of_extends ht.packed ht'.packed nodes.packed)
    extraLe := old.extraLe.trans (arenaLen_le_of_extends ht.extra ht'.extra nodes.extra)
    levelArgsLe := old.levelArgsLe.trans (arenaLen_le_of_extends ht.level_args ht'.level_args nodes.level_args)
    wideMasksLe := old.wideMasksLe.trans (arenaLen_le_of_extends ht.wide_masks ht'.wide_masks nodes.wide_masks)
    natsLe := old.natsLe.trans (arenaLen_le_of_extends ht.nats ht'.nats nodes.nats)
    strsLe := old.strsLe.trans (arenaLen_le_of_extends ht.strs ht'.strs nodes.strs)
    levelsLe := old.levelsLe.trans levelsLe
    namesLe := old.namesLe.trans namesLe
    prefixKeys := ?_
    prefixDisplay := ?_
    prefixLevels := ?_
    prefixNodes := ?_
    prefixPacked := ?_
    prefixExtra := ?_
    prefixLevelArgs := ?_
    prefixWideMasks := ?_
    prefixNats := ?_
    prefixStrs := ?_
    declsFlat := by rw [decls]; exact old.declsFlat }⟩
  · intro i inImage
    obtain ⟨key, read, equal⟩ := Option.bind_eq_some_iff.mp (old.prefixKeys i inImage)
    rw [keys i key read]
    exact equal
  · intro i inImage
    obtain ⟨display, read, equal⟩ := Option.bind_eq_some_iff.mp (old.prefixDisplay i inImage)
    rw [displays i display read]
    exact equal
  · intro i inImage
    obtain ⟨level, read, equal⟩ := Option.map_eq_some_iff.mp (old.prefixLevels i inImage)
    rw [levels i level read]
    exact congrArg some equal
  · intro i inImage
    obtain ⟨node, read, equal⟩ := Option.bind_eq_some_iff.mp (old.prefixNodes i inImage)
    rw [nodes.cells i node read]
    exact equal
  · intro i bound p raw read bits
    exact old.prefixPacked i bound p raw
      (arenaCell_of_extension_read ht.packed nodes.packed (bound.trans_le old.packedLe) read) bits
  · intro i bound p read
    exact old.prefixExtra i bound p
      (arenaCell_of_extension_read ht.extra nodes.extra (bound.trans_le old.extraLe) read)
  · intro i bound p read
    exact old.prefixLevelArgs i bound p
      (arenaCell_of_extension_read ht.level_args nodes.level_args (bound.trans_le old.levelArgsLe) read)
  · intro i bound p read
    exact old.prefixWideMasks i bound p
      (arenaCell_of_extension_read ht.wide_masks nodes.wide_masks (bound.trans_le old.wideMasksLe) read)
  · intro i bound p read
    exact old.prefixNats i bound p
      (arenaCell_of_extension_read ht.nats nodes.nats (bound.trans_le old.natsLe) read)
  · intro i bound p read
    exact old.prefixStrs i bound p
      (arenaCell_of_extension_read ht.strs nodes.strs (bound.trans_le old.strsLe) read)

/-- Updating the declaration table preserves the terms and name storage and keeps the declaration base. -/
theorem RepStoreCore.of_decl_update {inp inp' : parse.Input}
    {rows : U32 → Option env.Decl} {d : env.Decl} (phys : RepStoreCore inp rows)
    (envRows : EnvRows inp'.env (Function.update rows d.name (some d)))
    (terms : inp'.t = inp.t) (names : inp'.env.names = inp.env.names)
    (nameMap : inp'.env.name_map = inp.env.name_map) (nameKeys : inp'.env.name_keys = inp.env.name_keys)
    (intern : inp'.env.name_intern = inp.env.name_intern) (declFlat : inp'.env.decls.flat = inp.env.decls.flat)
    (compact : inp'.env.compact_name_intern = inp.env.compact_name_intern)
    (deps : inp'.dependencies = inp.dependencies) (unleased : Unleased inp')
    (hd : DeclHandlesIn inp.t d) (hn : DeclNamesIn (arenaLen inp.env.names) d)
    (quotValid : ∀ q, d.kind = .Quot q → (quotKindOfStr? q).isSome) :
    ArenasExtend inp inp' ∧ RepStoreCore inp' (Function.update rows d.name (some d)) ∧
      BlockPackedFrame inp inp' := by
  have grow : ArenasExtend inp inp' := by
    refine ⟨terms.symm ▸ Check.TermsPrefix.refl inp.t, ⟨by rw [names], by rw [nameKeys]⟩, ?_⟩
    rw [terms, names, nameKeys]
    exact (ArenasExtend.refl inp).2.2
  have packed : BlockPackedFrame inp inp' := by
    have same := BlockPackedFrame.refl inp
    refine ⟨terms.symm ▸ same.terms, terms.symm ▸ same.termBases, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨by rw [names], by rw [nameKeys], by rw [nameMap], by rw [intern], declFlat⟩
    · rw [terms]; exact id
    · unfold DisplaysUtf8
      rw [names]
      exact id
    · rw [terms, names]; exact id
    · rw [terms]; exact id
    · intro img
      exact extendingBase_of_arena_growth phys.terms.store.terms.store (terms.symm ▸ phys.terms.store.terms.store)
        grow.2.2.1 grow.2.2.2.1 grow.2.2.2.2.1 grow.2.2.2.2.2
        (by rw [terms]) (by rw [names]) declFlat
  refine ⟨grow, {
    envRows := envRows
    keys := Layered.Session.NameKeysOK.congr_names phys.keys names nameMap nameKeys intern
    terms := terms.symm ▸ phys.terms
    termNames := by rw [terms, names]; exact phys.termNames
    envNames := ?_
    envHandles := ?_
    quotValid := ?_
    unleased := unleased
    compactNone := compact.symm ▸ phys.compactNone
    depsTail := deps.symm ▸ phys.depsTail
    hintBasesUnpacked := terms.symm ▸ phys.hintBasesUnpacked
    declMap := fun map flat => phys.declMap map (declFlat.symm.trans flat)
    nameMap := by rw [nameMap]; exact phys.nameMap
    nameIntern := by rw [intern]; exact phys.nameIntern
    levelMap := by rw [terms]; exact phys.levelMap
    }, packed⟩
  · rw [names]
    intro n raw hit
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact hn
    · rw [Function.update_of_ne atNew] at hit
      exact phys.envNames n raw hit
  · rw [terms]
    intro n raw hit
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact hd
    · rw [Function.update_of_ne atNew] at hit
      exact phys.envHandles n raw hit
  · intro n raw str hit kind
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact quotValid str kind
    · rw [Function.update_of_ne atNew] at hit
      exact phys.quotValid n raw str hit kind

/-- A scope-only term extension preserves the storage representation and the base image. -/
theorem BlockPackedFrame.of_scope_growth {s : parse.Input} {sc : scope_backend.Storage}
    {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (terms : TermsPhysOK { s.t with scope := sc })
    (termPrefix : TermsPrefix s.t { s.t with scope := sc })
    (backing : TermsBackingKept s.t { s.t with scope := sc })
    (bases : ScopePageBasesKept s.t.scope sc)
    (utf8 : StrsUtf8 s.t → StrsUtf8 { s.t with scope := sc })
    (chains : Layered.Check.HintChainsOK s.t.scope → Layered.Check.HintChainsOK sc) :
    BlockPackedFrame s { s with t := { s.t with scope := sc } } := by
  let t := { s.t with scope := sc }
  have grow : ArenasExtend s { s with t } := arenasExtend_terms_of_prefix core.terms terms termPrefix
  have bound := arenaLen_le_of_extends core.terms.store.terms.store.packed terms.store.terms.store.packed
    grow.2.2.1.packed
  refine ⟨backing, ⟨congrArg (·.flat) bases.packed, congrArg (·.flat) bases.extra,
    congrArg (·.flat) bases.levelArgs, congrArg (·.flat) bases.wideMasks, congrArg (·.flat) bases.nats,
    congrArg (·.flat) bases.strs, congrArg (·.flat) bases.freeBounds, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, utf8, id, ?_, chains,
    fun img => extendingBase_of_arena_growth core.terms.store.terms.store terms.store.terms.store
      grow.2.2.1 (ArenaExtends.refl _) (ArenaExtends.refl _) (ArenaExtends.refl _) le_rfl le_rfl rfl⟩
  intro valid hi hit
  rw [bases.packedHints] at hit
  obtain ⟨nodesIn, namesIn, sections⟩ := valid hi hit
  exact ⟨nodesIn.trans bound, namesIn, sections⟩

private theorem recordFree_hints {s s' : scope_backend.Storage} {index free : U32}
    (call : s.record_free_bound index free = .ok s') : s'.hints = s.hints := by
  unfold scope_backend.Storage.record_free_bound at call
  unwind call
  all_goals first
    | (cases Result.ok_injective call; rfl)
    | (unfold scope_backend.Storage.record_free_bound_grow at call
       unwind call
       all_goals (cases Result.ok_injective call; rfl))

set_option maxHeartbeats 4000000 in
theorem binaryInline_hints {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {r : Option (Option U32) × scope_backend.Storage}
    (call : s.push_binary_inline kind binder a b = .ok r) : r.2.hints = s.hints := by
  unfold scope_backend.Storage.push_binary_inline at call
  wind_using call [recordFree_hints]
  all_goals (cases Result.ok_injective call; first | rfl | assumption)

set_option maxHeartbeats 5000000 in
private theorem tryPushInline_hints {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option (Option U32) × scope_backend.Storage}
    (call : s.try_push_inline node leaf = .ok r) : r.2.hints = s.hints := by
  unfold scope_backend.Storage.try_push_inline at call
  wind_using call [recordFree_hints, binaryInline_hints]
  all_goals (subst_pairs; cases Result.ok_injective call; first | rfl | assumption)

set_option maxHeartbeats 5000000 in
private theorem packPush_hints {s : scope_backend.Storage} {node : expr_ast.Node}
    {mt : scope_backend.Meta} {r : Option U32 × scope_backend.Storage}
    (call : s.pack_and_push node mt = .ok r) : r.2.hints = s.hints := by
  unfold scope_backend.Storage.pack_and_push at call
  wind_using call [recordFree_hints]
  all_goals (subst_pairs; cases Result.ok_injective call; first | rfl | assumption)

private theorem freeVariable_hints {s : scope_backend.Storage} {var : U32}
    {r : Option U32 × scope_backend.Storage}
    (call : s.free_variable var = .ok r) : r.2.hints = s.hints := by
  unfold scope_backend.Storage.free_variable at call
  wind_using call [recordFree_hints]
  all_goals (subst_pairs; cases Result.ok_injective call; first | rfl | assumption)

theorem pushSlow_fresh_hints {s st : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {id : U32} (wf : TermStoreWF s)
    (call : s.push_node_slow node poly = .ok (some id, st)) :
    id.val = termLen s ∧ st.hints = s.hints := by
  unfold scope_backend.Storage.push_node_slow at call
  obtain ⟨metadata, _, call⟩ := bind_eq_ok call
  cases metadata with
  | none => cases Result.ok_injective call
  | some => exact ⟨(pack_and_push_spec wf call).2.2.2.2.1, packPush_hints call⟩

private theorem newHint {st output : scope_backend.Storage} {hash : U64} {key id : U32}
    (call : (do
      let tag ← lift (UScalar.cast .U32 hash)
      let hints ← st.hints.insert tag id
      .ok (some id, { st with hints := hints })) = Result.ok (some key, output)) :
    key = id ∧ ∃ tag, st.hints.insert tag key = .ok output.hints := by
  simp only [lift, bind_ok] at call
  obtain ⟨hints, written, call⟩ := bind_eq_ok call
  obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  cases Option.some.inj same
  exact ⟨rfl, _, written⟩

theorem storage_node_hint_update {s s' : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32} (wf : TermStoreWF s)
    (call : s.node node poly true = .ok (some key, s')) :
    s'.hints = s.hints ∨ (key.val = termLen s ∧ ∃ tag, s.hints.insert tag key = .ok s'.hints) := by
  unfold scope_backend.Storage.node at call
  split at call
  · exact .inl (freeVariable_hints call)
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨valid, _, call⟩ := bind_eq_ok call
    by_cases okChildren : valid = true
    · simp only [okChildren, ↓reduceIte] at call
      obtain ⟨hash, _, call⟩ := bind_eq_ok call
      obtain ⟨found, foundAt, call⟩ := bind_eq_ok call
      cases found with
      | inr pair =>
        obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
        obtain ⟨hit, _, foundAt⟩ := bind_eq_ok foundAt
        cases hit with
        | none => cases Result.ok_injective foundAt
        | some =>
          cases Sum.inr.inj (Result.ok_injective foundAt)
          cases Result.ok_injective call
          exact .inl rfl
      | inl _ =>
        obtain ⟨⟨inlineResult, inline⟩, inlineAt, call⟩ := bind_eq_ok call
        obtain ⟨selected, selectedAt, call⟩ := bind_eq_ok call
        cases inlineResult with
        | none =>
          cases (try_push_inline_spec wf inlineAt : inline = s)
          obtain ⟨⟨slowResult, slow⟩, slowAt, selectedAt⟩ := bind_eq_ok selectedAt
          cases slowResult with
          | none =>
            cases Result.ok_injective selectedAt
            cases Result.ok_injective call
          | some id =>
            cases Result.ok_injective selectedAt
            obtain ⟨position, start⟩ := pushSlow_fresh_hints wf slowAt
            obtain ⟨rfl, tag, written⟩ := newHint call
            exact .inr ⟨position, tag, by rwa [start] at written⟩
        | some inlineKey =>
          cases inlineKey with
          | none =>
            cases Result.ok_injective selectedAt
            cases Result.ok_injective call
          | some id =>
            cases Result.ok_injective selectedAt
            obtain ⟨rfl, tag, written⟩ := newHint call
            have position := (try_push_inline_spec wf inlineAt).2.2.2.2.1
            have start := tryPushInline_hints inlineAt
            exact .inr ⟨position, tag, by rwa [start] at written⟩
    · simp only [Bool.eq_false_iff.mpr okChildren, Bool.false_eq_true, ↓reduceIte] at call
      cases Result.ok_injective call


private abbrev HintTable := verified_interner.Interner U32 U32

private noncomputable def hintBaseGet (m : storage.Map U32 U32) (key : U32) : Result (Option U32) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m key

private theorem hintGet_tail (m : HintTable) (key : U32) :
    Layered.Check.hintGet m key = match fmLook m.tail.contents key with
      | none => hintBaseGet m.base key
      | some found => .ok (some found) := by
  unfold Layered.Check.hintGet verified_interner.Interner.get
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32, bind_ok]
  simp only [fmLook, id_eq, lift, bind_ok, alloc.sync.Arc.deref, hintBaseGet]
  cases (m.tail.contents.entries.find? (fun p => decide (p.1 = key))) <;> rfl

private theorem hintPutGet {before after : HintTable} {key value : U32}
    (call : verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord before key value = .ok after)
    (q : U32) :
    Layered.Check.hintGet after q = if q = key then .ok (some value) else Layered.Check.hintGet before q := by
  have tailCase (after : HintTable) (baseEq : after.base = before.base)
      (contents : after.tail.contents = before.tail.contents.put key value) :
      Layered.Check.hintGet after q = if q = key then .ok (some value) else Layered.Check.hintGet before q := by
    rw [hintGet_tail after, hintGet_tail before, baseEq, contents, fmLook_put]
    by_cases same : q = key
    · simp [same]
    · simp [same, Function.update_of_ne]
  unfold verified_interner.Interner.insert at call
  split at call
  · obtain ⟨⟨old, tail⟩, put, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact tailCase _ rfl (hashmap_insert _ _ _ lawfulEq_u32 put)
  · obtain ⟨empty, measured, call⟩ := bind_eq_ok call
    split at call
    · rename_i isEmpty
      split at call
      · obtain ⟨⟨old, tail⟩, put, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact tailCase _ rfl (hashmap_insert _ _ _ lawfulEq_u32 put)
      · obtain ⟨⟨base, back⟩, opened, call⟩ := bind_eq_ok call
        obtain ⟨rfl, related⟩ := Layered.Stateful.arc_exclusive_mut_eq opened
        obtain ⟨newBase, put, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        have noTail : before.tail.contents.entries = [] := by
          apply List.isEmpty_iff.mp
          exact (Result.ok_injective measured).trans isEmpty
        rw [hintGet_tail, hintGet_tail before]
        simp only [fmLook, noTail, List.find?_nil, Option.map_none, related]
        simpa only [hintBaseGet, id_eq] using
          (map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
            (f := id) (fun _ => rfl) lawfulEq_u32 put q)
    · obtain ⟨⟨old, tail⟩, put, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact tailCase _ rfl (hashmap_insert _ _ _ lawfulEq_u32 put)

theorem hintInsertLookup {before after : scope_backend.TermHints} {tag key : U32}
    (call : before.insert tag key = .ok after) :
    ∃ oldHead,
      Layered.Check.hintGet before.heads tag = .ok oldHead ∧
      (∀ q, Layered.Check.hintGet after.heads q =
        if q = tag then .ok (some key) else Layered.Check.hintGet before.heads q) ∧
      (∀ q, Layered.Check.hintGet after.previous q =
        if q = key ∧ oldHead.isSome then .ok oldHead else Layered.Check.hintGet before.previous q) ∧
      after.packed = before.packed ∧
      after.heads.leases = before.heads.leases ∧ after.previous.leases = before.previous.leases := by
  have leases {before after : HintTable} {k v : U32}
      (call : verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord before k v = .ok after) :
      after.leases = before.leases := by
    unfold verified_interner.Interner.insert at call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rfl
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · split at call
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          rfl
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          rfl
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        rfl
  unfold scope_backend.TermHints.insert at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨head, read, call⟩ := bind_eq_ok call
  cases head with
  | none =>
    obtain ⟨heads, put, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨none, read, hintPutGet put, fun _ => by simp, rfl, leases put, rfl⟩
  | some old =>
    obtain ⟨previous, putPrev, call⟩ := bind_eq_ok call
    obtain ⟨heads, putHeads, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine ⟨some old, read, hintPutGet putHeads, ?_, rfl, leases putHeads, leases putPrev⟩
    intro q
    simpa only [Option.isSome_some, and_true] using hintPutGet putPrev q


theorem hintChains_after_insert {before after : scope_backend.Storage} {tag key : U32}
    {oldHead : Option U32} (prior : Layered.Check.HintChainsOK before)
    (fresh : termLen before = key.val) (inserted : key.val < termLen after)
    (grow : termLen before ≤ termLen after)
    (headAt : Layered.Check.hintGet before.hints.heads tag = .ok oldHead)
    (heads : ∀ q, Layered.Check.hintGet after.hints.heads q =
      if q = tag then .ok (some key) else Layered.Check.hintGet before.hints.heads q)
    (previous : ∀ q, Layered.Check.hintGet after.hints.previous q =
      if q = key ∧ oldHead.isSome then .ok oldHead else Layered.Check.hintGet before.hints.previous q)
    (listed : ∀ v, verified_interner.Interner.entries U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord after.hints.heads = Result.ok v →
      (v.val.map (·.1)).Nodup ∧ ∀ e ∈ v.val, Layered.Check.hintGet after.hints.heads e.1 = Result.ok (some e.2)) :
    Layered.Check.HintChainsOK after := by
  have headCases : ∀ q n, Layered.Check.hintGet after.hints.heads q = .ok (some n) →
      (q = tag ∧ n = key) ∨ (q ≠ tag ∧ Layered.Check.hintGet before.hints.heads q = .ok (some n)) := by
    intro q n read
    rw [heads] at read
    by_cases same : q = tag
    · simp only [same, ↓reduceIte] at read
      exact .inl ⟨same, (Option.some.inj (Result.ok_injective read)).symm⟩
    · exact .inr ⟨same, by simpa only [same, ↓reduceIte] using read⟩
  have previousCases : ∀ q n, Layered.Check.hintGet after.hints.previous q = .ok (some n) →
      (q = key ∧ oldHead = some n) ∨ Layered.Check.hintGet before.hints.previous q = .ok (some n) := by
    intro q n read
    rw [previous] at read
    split at read
    · rename_i wrote
      exact .inl ⟨wrote.1, Result.ok_injective read⟩
    · exact .inr read
  have oldHeadSmall {n : U32} (found : oldHead = some n) : n.val < key.val := by
    rw [← fresh]
    exact prior.headsIn tag n (headAt.trans (congrArg Result.ok found))
  have oldPreviousSmall {q n : U32} (found : Layered.Check.hintGet before.hints.previous q = .ok (some n)) :
      n.val < key.val :=
    (prior.prevDown q n found).trans (fresh ▸ prior.prevKeysIn q n found)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, listed⟩
  · intro q n read
    rcases headCases q n read with ⟨_, rfl⟩ | ⟨_, old⟩
    · exact inserted
    · exact (prior.headsIn q n old).trans_le grow
  · intro q n read
    rcases previousCases q n read with ⟨rfl, written⟩ | old
    · exact oldHeadSmall written
    · exact prior.prevDown q n old
  · intro q n read
    rcases previousCases q n read with ⟨rfl, _⟩ | old
    · exact inserted
    · exact (prior.prevKeysIn q n old).trans_le grow
  · intro q q' n read read'
    rcases previousCases q n read with ⟨rfl, wrote⟩ | old <;>
      rcases previousCases q' n read' with ⟨rfl, wrote'⟩ | old'
    · rfl
    · exact (prior.headNotPrev tag n q' (headAt.trans (congrArg Result.ok wrote)) old').elim
    · exact (prior.headNotPrev tag n q (headAt.trans (congrArg Result.ok wrote')) old).elim
    · exact prior.prevInj q q' n old old'
  · intro q h n newHead newPrev
    rcases headCases q h newHead with ⟨rfl, rfl⟩ | ⟨other, oldHeadAt⟩ <;>
      rcases previousCases n h newPrev with ⟨rfl, wrote⟩ | oldPrev
    · exact (Nat.lt_irrefl _ (oldHeadSmall wrote))
    · exact (Nat.lt_irrefl _ (oldPreviousSmall oldPrev))
    · exact other (prior.headsInj q tag h oldHeadAt (headAt.trans (congrArg Result.ok wrote)))
    · exact prior.headNotPrev q h n oldHeadAt oldPrev
  · intro q q' n read read'
    rcases headCases q n read with ⟨rfl, rfl⟩ | ⟨_, old⟩ <;>
      rcases headCases q' n read' with ⟨rfl, same⟩ | ⟨_, old'⟩
    · rfl
    · have bound := prior.headsIn q' _ old'
      omega
    · subst n
      exact (Nat.lt_irrefl _ (fresh ▸ prior.headsIn q key old)).elim
    · exact prior.headsInj q q' n old old'


private theorem hintInterner_flat {before after : HintTable} {k v : U32}
    (call : verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord before k v = .ok after) :
    after.base.flat = before.base.flat := by
  unfold verified_interner.Interner.insert at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        rfl
      · obtain ⟨⟨base, back⟩, opened, call⟩ := bind_eq_ok call
        obtain ⟨rfl, related⟩ := Layered.Stateful.arc_exclusive_mut_eq opened
        obtain ⟨_, put, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        simp only [related]
        exact map_insert_flat put
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rfl

theorem hintInsert_flats {before after : scope_backend.TermHints} {tag key : U32}
    (call : before.insert tag key = .ok after) :
    after.heads.base.flat = before.heads.base.flat ∧ after.previous.base.flat = before.previous.base.flat := by
  unfold scope_backend.TermHints.insert at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨head, _, call⟩ := bind_eq_ok call
  cases head with
  | none =>
    obtain ⟨_, inserted, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨hintInterner_flat inserted, rfl⟩
  | some old =>
    obtain ⟨_, insertedPrev, call⟩ := bind_eq_ok call
    obtain ⟨_, insertedHead, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨hintInterner_flat insertedHead, hintInterner_flat insertedPrev⟩

theorem storage_node_hint_chains {s sc : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32}
    (wf : TermStoreWF s) (prior : Layered.Check.HintChainsOK s)
    (headsFlat : s.hints.heads.base.flat = none) (prevFlat : s.hints.previous.base.flat = none)
    (call : s.node node poly true = .ok (some key, sc)) :
    Layered.Check.HintChainsOK sc ∧ sc.hints.heads.base.flat = none ∧ sc.hints.previous.base.flat = none := by
  have nodeSpec := storage_node_spec wf call
  have wf' := nodeSpec.1
  have grow := arenaLen_le_of_extends wf.packed wf'.packed nodeSpec.2.1.packed
  rcases storage_node_hint_update wf call with same | ⟨fresh, tag, inserted⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, same.symm ▸ headsFlat, same.symm ▸ prevFlat⟩
    · intro k n read
      exact Nat.lt_of_lt_of_le (prior.headsIn k n (by rwa [same] at read)) grow
    · simpa only [same] using prior.prevDown
    · intro n p read
      exact Nat.lt_of_lt_of_le (prior.prevKeysIn n p (by rwa [same] at read)) grow
    · simpa only [same] using prior.prevInj
    · simpa only [same] using prior.headNotPrev
    · simpa only [same] using prior.headsInj
    · simpa only [same] using prior.headsListed
  · obtain ⟨head, atHead, heads, prev, _⟩ := hintInsertLookup inserted
    obtain ⟨headsBase, prevBase⟩ := hintInsert_flats inserted
    have headsNone := headsBase.trans headsFlat
    have prevNone := prevBase.trans prevFlat
    obtain ⟨stored, atKey, _⟩ := nodeSpec.2.2.1
    have bound := termCell_some_lt wf'.packed atKey
    exact ⟨hintChains_after_insert prior fresh.symm bound grow atHead heads prev
      (fun _ listed => Layered.Terms.interner_entries_spec headsNone listed), headsNone, prevNone⟩

private theorem terms_node_storage_call {t t' : term.Terms} {node : expr_ast.Node} {out : U32}
    (call : term.Terms.node t node = .ok (out, t')) :
    ∃ leaf, t.scope.node node leaf true = .ok (some out, t'.scope) := by
  unfold term.Terms.node at call
  obtain ⟨⟨candidate, scope⟩, construct, call⟩ := bind_eq_ok call
  obtain ⟨index, expect, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  cases candidate with
  | none => simp [core.option.Option.expect] at expect
  | some value =>
    simp only [core.option.Option.expect] at expect
    cases Result.ok_injective expect
    unfold scope_backend.Storage.construct at construct
    obtain ⟨_, _, construct⟩ := bind_eq_ok construct
    obtain ⟨_, _, construct⟩ := bind_eq_ok construct
    split at construct
    · obtain ⟨leaf, _, actual⟩ := bind_eq_ok construct
      exact ⟨leaf, actual⟩
    · cases Result.ok_injective construct

theorem terms_node_store_core {s : parse.Input} {t' : term.Terms} {node : expr_ast.Node} {out : U32}
    {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (names : NodeNamesIn (arenaLen s.env.names) node)
    (call : term.Terms.node s.t node = .ok (out, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } ∧ out.val < termLen t'.scope := by
  obtain ⟨terms, termNames, termPrefix, resultBound⟩ := terms_node_phys_frame core.terms core.termNames names call
  obtain ⟨sameU, backing⟩ := terms_node_backing call
  have post := core.of_terms_growth terms termNames termPrefix backing (by rw [sameU])
  have grow := arenasExtend_terms_of_prefix core.terms terms termPrefix
  have scope : t' = { s.t with scope := t'.scope } := terms_node_scope call
  have bases := terms_node_page_bases call
  obtain ⟨leaf, made⟩ := terms_node_storage_call call
  have wf := core.terms.store.terms.store
  have utf8 : StrsUtf8 s.t → StrsUtf8 { s.t with scope := t'.scope } := by
    intro prior
    exact Layered.Check.ModuleCodec.storage_node_strs_utf8 wf prior made
  have chains (prior : Layered.Check.HintChainsOK s.t.scope) : Layered.Check.HintChainsOK t'.scope :=
    (storage_node_hint_chains wf prior core.hintBasesUnpacked.1 core.hintBasesUnpacked.2 made).1
  refine ⟨grow, post, ?_, resultBound⟩
  have keep : BlockPackedFrame s { s with t := { s.t with scope := t'.scope } } :=
    BlockPackedFrame.of_scope_growth core (scope ▸ terms) (scope ▸ termPrefix) (scope ▸ backing) bases utf8 chains
  change BlockPackedFrame s { s with t := { s.t with scope := t'.scope } } at keep
  rw [← scope] at keep
  exact keep

/-- Building a constant uses the packed frame of the underlying node write. -/
theorem terms_constant_store_core {s : parse.Input} {t' : term.Terms} {n out : U32}
    {us : Slice U32} {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (bound : n.val < arenaLen s.env.names) (call : term.Terms.constant s.t n us = .ok (out, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } ∧ out.val < termLen t'.scope := by
  unfold term.Terms.constant at call
  obtain ⟨levels, _, call⟩ := bind_eq_ok call
  exact terms_node_store_core core (show NodeNamesIn _ (.Const n levels) from bound) call

private theorem terms_apps_loop_store_core {rows : U32 → Option env.Decl} :
    ∀ (iter : core.slice.iter.Iter U32) (s : parse.Input) (f : U32) (out : U32 × term.Terms),
      term.Terms.apps_loop iter s.t f = .ok out →
      RepStoreCore s rows → f.val < termLen s.t.scope →
      let next := { s with t := out.2 }
      ArenasExtend s next ∧ RepStoreCore next rows ∧ BlockPackedFrame s next ∧
        out.1.val < termLen next.t.scope := by
  have work : ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (f : U32) (out : U32 × term.Terms),
      term.Terms.apps_loop iter t f = .ok out →
      ∀ s : parse.Input, s.t = t → RepStoreCore s rows → f.val < termLen s.t.scope →
      let next := { s with t := out.2 }
      ArenasExtend s next ∧ RepStoreCore next rows ∧ BlockPackedFrame s next ∧
        out.1.val < termLen next.t.scope := by
    partial_induct term.Terms.apps_loop
    intro loop ih iter t f out call s eq core bound
    obtain ⟨⟨arg, tail⟩, _, call⟩ := bind_eq_ok call
    cases arg with
    | none =>
      cases Result.ok_injective call
      cases eq
      exact ⟨ArenasExtend.refl _, core, BlockPackedFrame.refl _, bound⟩
    | some a =>
      obtain ⟨⟨f', t'⟩, build, call⟩ := bind_eq_ok call
      unfold term.Terms.app at build
      have node : term.Terms.node s.t (.App f a) = .ok (f', t') := eq.symm ▸ build
      obtain ⟨step, mid, stepFrame, fIn⟩ :=
        terms_node_store_core core (show NodeNamesIn _ (.App f a) from trivial) node
      obtain ⟨rest, post, restFrame, valueBound⟩ := ih _ _ _ _ call { s with t := t' } rfl mid fIn
      exact ⟨step.trans rest, post, stepFrame.trans restFrame, valueBound⟩
  exact fun iter s f out call core bound => work iter s.t f out call s rfl core bound

/-- Building an application spine composes the packed frame of each node write. -/
theorem terms_apps_store_core {s : parse.Input} {t' : term.Terms} {f out : U32}
    {args : Slice U32} {rows : U32 → Option env.Decl} (core : RepStoreCore s rows)
    (bound : f.val < termLen s.t.scope) (call : term.Terms.apps s.t f args = .ok (out, t')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rows ∧
      BlockPackedFrame s { s with t := t' } ∧ out.val < termLen t'.scope := by
  unfold term.Terms.apps at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  exact terms_apps_loop_store_core iter s f (out, t') call core bound

end Layered.Stateful
