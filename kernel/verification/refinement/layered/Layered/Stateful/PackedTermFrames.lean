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

private theorem formatStrDisplay_utf8 {ev : env.Environment} {pre : U32}
    {part : alloc.sync.Arc Str} {out : alloc.sync.Arc Str} {buf buf' : String}
    (utf : (strToUTF8? part).isSome)
    (call : env.format_str_display ev.names pre part buf = .ok (out, buf')) :
    (strToUTF8? out).isSome := by
  unfold env.format_str_display at call
  simp only [lift, bind_ok, alloc.sync.Arc.deref, alloc.sync.Arc.clone,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at call
  split at call
  · peel call as ⟨escaped, escapedCall⟩
    split at call
    · iterate 4 obtain ⟨_, -, call⟩ := bind_eq_ok call
      peel call as ⟨display, converted⟩
      cases Result.ok_injective call
      exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩
    · cases Result.ok_injective call
      exact utf
  · iterate 5 obtain ⟨_, -, call⟩ := bind_eq_ok call
    split at call
    · iterate 3 obtain ⟨_, -, call⟩ := bind_eq_ok call
      peel call as ⟨display, converted⟩
      cases Result.ok_injective call
      exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩
    · peel call as ⟨suffix, suffixCall⟩
      peel call as ⟨display, converted⟩
      cases Result.ok_injective call
      exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩

private theorem formatNumDisplay_utf8 {ev : env.Environment} {pre : U32}
    {part : num_bigint.biguint.BigUint} {out : alloc.sync.Arc Str} {buf buf' : String}
    (call : env.format_num_display ev.names pre part buf = .ok (out, buf')) :
    (strToUTF8? out).isSome := by
  unfold env.format_num_display at call
  simp only [lift, bind_ok, alloc.sync.Arc.deref,
    alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at call
  peel call as ⟨scratch, scratchCall⟩
  split at call
  · iterate 5 obtain ⟨_, -, call⟩ := bind_eq_ok call
    peel call as ⟨display, converted⟩
    cases Result.ok_injective call
    exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩
  · iterate 2 obtain ⟨_, -, call⟩ := bind_eq_ok call
    peel call as ⟨display, converted⟩
    cases Result.ok_injective call
    exact Option.isSome_iff_exists.mpr ⟨_, strToUTF8_of_bytes (bv_strOfString converted)⟩

/-- Consistent structural/display name tables contain only UTF-8 display cells. -/
theorem displaysUtf8_of_keys {ev : env.Environment} (keys : NameKeysOK ev) :
    DisplaysUtf8 ev := by
  intro i display cell
  by_cases root : i = 0
  · subst i
    rw [keys.tables.2.2.2.2.1] at cell
    cases Option.some.inj cell
    exact Option.isSome_iff_exists.mpr ⟨"", strToUTF8_of_bytes (by rw [bv, toStr_ascii (lit_fits _ (by decide)) (by simp), sbv_empty]; rfl)⟩
  · have inside := keys.tables.1.some_lt cell
    obtain ⟨key, atKey⟩ := keys.tables.2.1.cells i (keys.tables.2.2.1 ▸ inside)
    obtain ⟨expect, built, eq⟩ := keys.tables.2.2.2.2.2.2.2.2 i key (Nat.pos_of_ne_zero root) atKey
    rw [cell] at eq
    cases Option.some.inj eq
    cases key with
    | Root => cases Result.ok_injective built
    | Str pre part =>
      obtain ⟨⟨text, _⟩, formatted, rest⟩ := bind_eq_ok built
      cases Option.some.inj (Result.ok_injective rest)
      exact formatStrDisplay_utf8 (Option.isSome_iff_exists.mpr (keys.utf8 _ _ _ atKey)) formatted
    | Num pre part =>
      obtain ⟨⟨text, _⟩, formatted, rest⟩ := bind_eq_ok built
      cases Option.some.inj (Result.ok_injective rest)
      exact formatNumDisplay_utf8 formatted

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
  obtain ⟨_, made⟩ := terms_node_storage_call call
  have wf := core.terms.store.terms.store
  have utf8 : StrsUtf8 s.t → StrsUtf8 { s.t with scope := t'.scope } := by
    intro prior
    exact Layered.Check.ModuleCodec.storage_node_strs_utf8 wf prior made
  have hints := terms.store.hints
  have chains : Layered.Check.HintChainsOK t'.scope :=
    ⟨hints.headsIn, hints.prevDown, hints.prevKeysIn, hints.prevInj, hints.headNotPrev,
      hints.headsInj, hints.headsListed⟩
  refine ⟨grow, post, ?_, resultBound⟩
  have keep : BlockPackedFrame s { s with t := { s.t with scope := t'.scope } } :=
    BlockPackedFrame.of_scope_growth core (scope ▸ terms) (scope ▸ termPrefix) (scope ▸ backing) bases utf8 (fun _ => chains)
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
