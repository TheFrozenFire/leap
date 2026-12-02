import Layered.Check.ParseSoundness
import Layered.Check.InductiveEndToEnd
import Layered.Check.QuotientDeclareSound
import Layered.Check.InternName
import Layered.Check.ValidateAll
import Layered.Check.EnvOKSteps
import Layered.Check.Scoping
import Layered.Terms.Abstract
import LeapRefinement.Models.Host

/-!
# End-to-End M1 Entry-Point Soundness (`parse::Input` & `declaration::Input`)

This module closes the outer Rust entry-point boundary of the M1 kernel API
(`parse.Input.new`, `parse.Input.str_name`, `parse.Input.num_name`, `parse.Input.level`,
`parse.Input.node`, `declaration.Input.declare`, and `parse.Input.flush`), proving all framing
and batch-execution lemmas directly from `Kernel.Funs` using only explicit per-call contracts
(`poolRunAndWaitLaw`, `catchWorkerLaw`, the `Arc.get_mut` contract `hArcGetMut` already used by
`Leap.Refinement.Terms.arena_freeze_spec`, and the `Result.map_err` settle-batch contract
`hMapErrOk`) — never touching `EndStatement/Statement.lean` and never relying on
`finishBatchLaws` or `submitBatchLaws`.

## Organization

1. **§1 `parse.Input.new`:**
   - `input_new_entry_sound`: establishes initial drained state (`jobs = []`, `pending = []`,
     `pending_batch = none`, `stores = []`, `transaction_failed = false`, `views.current = none`),
     `StoreOK`, `LevelArenaWF`, `InstOK`, `NameTablesOK`, `EnvOK` over empty rows,
     `∀ W', StoreInv W' Ghost.init inp.checks inp.env`, `WorldAgreesC` on `initLogicalWorld`,
     and `ForallEnv (StepOK Entry.SetSupported) .refl`.
2. **§2 Term / Level / Name Builders (`str_name`, `num_name`, `level`, `node`):**
   - `input_str_name_sound`, `input_num_name_sound`: framing (`inp' = { inp with env := inp'.env }`,
     `DeclsKept`, `NamesGrow`, `NamesKeep`, `NewCells`), `NameTablesOK`, `EnvOK`, `StoreInv`, and
     `WorldAgreesC` preservation.
   - `input_level_sound`, `input_node_sound`: framing (`inp' = { inp with t := inp'.t }`),
     `StoreOK`, `LevelArenaWF`, `InstOK`, `ArenaExtends`, cell/denotation postconditions,
     `EnvOK` preservation (`EnvOK.grow`), and `WorldAgreesC` preservation.
   - `worldAgreesC_of_builder_step`: automatic `WorldAgreesC` + `DeclStreamStep` preservation
     across pure arena / name-table builder steps (via `cTermNames_back`).
3. **§3 Declaration Submission (`finish_package`, `declare_inner`, `declaration.Input.declare`):**
   - `finish_package_ok`: exact framing + fresh `StoreInv` via `store_default_inv`.
   - `declare_ok_dispatch`: Rust-faithful case split of `declaration.Input.declare inp d = Result.ok (.Ok (), inp')`
     (with `inp.views.current = none`) into identical redeclaration no-op, `.Axiom`/`.Definition`/`.Theorem`/`.Opaque`
     via `parse.Input.install`, `.Quotient` (`quotient.declare` + `finish_package`), `.Inductive`
     (`inductive.add_typed` + `finish_package`), and `.MutualDefinitions`.
   - `quotient_declare_entry_sound` & `inductive_declare_entry_sound`:
     direct entry-point compositions with `quotient_declare_sound` + `finish_package_ok` and
     `inductive_add_typed_metalean_sound` + `finish_package_ok`.
4. **§4 Arena Freeze/Fork/Rewind, Snapshot Framing, and `submit_jobs` / `submit` / `flush`:**
   - `storage_base_append_ok`, `arena_freeze_ok`, `arena_fork_leased_ok`, `arena_retire_ok`,
     `arena_truncate_private_at_base`, `arena_drain_from_private_at_base`,
     `terms_freeze_ok`, `terms_fork_leased_ok`, `terms_rewind_private_at_base`,
     `snapshot_for_checking_framing`, `retire_snapshot_framing`.
   - `dispatch_loop_workers_ok`, `submit_jobs_ok`, `finish_batch_metalean_sound`, `submit_ok`,
     and `flush_ok`: direct from `Kernel.Funs` using explicit per-call contracts
     (`poolRunAndWaitLaw`, `catchWorkerLaw`, `hArcGetMut`, `hMapErrOk`),
     `finish_ok`/`finish_none_ok`, `finish_workers_all_jobs_checked`, and `check_one_metalean_sound`
     with Rust-faithful `decls`/`name_map`/`checking_cache`/`arenaCell` framing (resolving `O1`)
     and cross-generation `store'.generation` preservation (composing `U1` + `R1` + `R2`).
5. **§5 End-to-End M1 Entry-Point Stream Soundness & Consistency:**
   - `M1InputCoupled`, `M1EntryStep`, constructive step builders (`m1EntryStep_level`,
     `m1EntryStep_node`, `m1EntryStep_declare_identical`), `M1EntryTrace`,
     `m1_entry_stream_sound`, `m1_entry_stream_classical_model_exists`, and
     `m1_entry_stream_consistent`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-! ### 1. `parse.Input.new` Entry-Point Soundness -/

private theorem usize_sub_eq_ok {x y z : Usize} (h : x - y = Result.ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have hs := UScalar.sub_equiv x y
  rw [h] at hs
  simp only [Result.match.ok] at hs
  exact ⟨hs.1, by omega⟩

private theorem levelArenaWF_of_cells_eq {a a' : verified_arena.Arena level_ast.Univ}
    (hlw : LevelArenaWF a) (hwf' : InMemoryArenaWF a')
    (hcells : ∀ k, arenaCell a' k = arenaCell a k) :
    LevelArenaWF a' :=
  { mem := hwf'
    earlier := fun i u hi => by
      rw [hcells] at hi
      exact hlw.earlier i u hi
    zeroAt0 := by rw [hcells]; exact hlw.zeroAt0 }

private theorem arenasOK_of_cells_eq
    {L L' : verified_arena.Arena level_ast.Univ}
    {nodes nodes' : verified_arena.Arena expr_ast.Node}
    {metas metas' : verified_arena.Arena scope_backend.Meta}
    (h : ArenasOK L nodes metas)
    (hwl' : InMemoryArenaWF L') (hwn' : InMemoryArenaWF nodes') (hwm' : InMemoryArenaWF metas')
    (hll' : arenaLen L' = arenaLen L) (hln' : arenaLen nodes' = arenaLen nodes)
    (hlm' : arenaLen metas' = arenaLen metas)
    (hcl' : ∀ k, arenaCell L' k = arenaCell L k)
    (hcn' : ∀ k, arenaCell nodes' k = arenaCell nodes k)
    (hcm' : ∀ k, arenaCell metas' k = arenaCell metas k) :
    ArenasOK L' nodes' metas' := by
  have hfnN : arenaCell nodes' = arenaCell nodes := funext hcn'
  have hfnL : arenaCell L' = arenaCell L := funext hcl'
  refine
    { levelsWF := hwl'
      nodesWF := hwn'
      metasWF := hwm'
      len := by rw [hlm', hln']; exact h.len
      decodes := fun e he => by rw [hfnN]; exact h.decodes e (hln' ▸ he)
      exact := fun e m raw hm hr => by
        rw [hcm'] at hm; rw [hfnN] at hr; exact h.exact e m raw hm hr
      poly := fun e m raw hm hr hp => by
        rw [hcm'] at hm; rw [hfnN] at hr; rw [hfnL]; exact h.poly e m raw hm hr hp
      levelsIn := fun e nd hn => by
        rw [hcn'] at hn; rw [hll']; exact h.levelsIn e nd hn }

private theorem arena_default_wf_local {α : Type} {a : verified_arena.Arena α}
    (h : verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a) :
    InMemoryArenaWF a ∧ arenaLen a = 0 ∧ (∀ k, arenaCell a k = none) := by
  unfold verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  cases Result.ok_injective h
  unfold storage.Base.new at hb
  cases Result.ok_injective hb
  have hwf : InMemoryArenaWF
      { base := { flat := none, values := alloc.vec.Vec.new α, len := 0#usize },
        tail := alloc.vec.Vec.new α, «private» := false, leases := 0#usize } :=
    ⟨rfl, rfl, by simp [arenaLen, alloc.vec.Vec.new]⟩
  refine ⟨hwf, rfl, fun k => ?_⟩
  rw [arenaCell_eq_append hwf]
  simp [alloc.vec.Vec.new]

private theorem cache_default_empty {c : verified_cache.Cache}
    (h : verified_cache.Cache.Insts.CoreDefaultDefault.default = Result.ok c) :
    c.data.contents.entries = [] := by
  unfold verified_cache.Cache.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  rfl

private theorem cache_release_empty {c c' : verified_cache.Cache}
    (h : verified_cache.Cache.release c = Result.ok c') :
    c'.data.contents.entries = [] := by
  unfold verified_cache.Cache.release at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hm, hcl, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold std.collections.hash.map.HashMap.clear at hcl
    cases Result.ok_injective hcl
    rfl
  · obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl

private theorem cache_has_of_empty {c : verified_cache.Cache} (he : c.data.contents.entries = [])
    {a b d r : U32} (hc : CacheHas c a b d r) : False := by
  obtain ⟨k, _, hl⟩ := hc
  simp [KernelModel.FiniteMap.lookup, he] at hl

private theorem terms_new_invariants {t : term.Terms}
    (ht : term.Terms.new = Result.ok t) :
    StoreOK t.u.levels t.scope ∧ LevelArenaWF t.u.levels ∧ InstOK t ∧
    (∀ k m, arenaCell t.scope.«meta» k = some m → m.free.val = 0) ∧
    (∀ k, arenaCell t.scope.nodes k = none) ∧
    (∀ k, arenaCell t.u.levels k = inputNewSrcLevels k) := by
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
  obtain ⟨st, hst, ht⟩ := bind_eq_ok ht
  obtain ⟨u, hu, ht⟩ := bind_eq_ok ht
  obtain ⟨hm, hhm, ht⟩ := bind_eq_ok ht
  obtain ⟨vp0, hvp0, ht⟩ := bind_eq_ok ht
  cases Result.ok_injective ht
  have hvp0E : vp0.val = [] := by
    unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hvp0
    cases Result.ok_injective hvp0
    rfl
  have hlw : LevelArenaWF u.levels := universes_default_wf hu
  have huCells : ∀ k, arenaCell u.levels k = inputNewSrcLevels k := by
    intro k
    cases k with
    | zero => exact hlw.zeroAt0
    | succ k' =>
      simp only [inputNewSrcLevels]
      unfold term.Universes.Insts.CoreDefaultDefault.default at hu
      obtain ⟨al, hal, hu⟩ := bind_eq_ok hu
      obtain ⟨im, _, hu⟩ := bind_eq_ok hu
      obtain ⟨⟨_, u1⟩, hlv, hu⟩ := bind_eq_ok hu
      cases Result.ok_injective hu
      obtain ⟨hwf0, hlen0, hnone0⟩ := arena_default_wf_local hal
      unfold term.Universes.level at hlv
      obtain ⟨⟨i0, al1, im1⟩, hlv1, hlv⟩ := bind_eq_ok hlv
      obtain ⟨i1, hi1, hlv⟩ := bind_eq_ok hlv
      cases (Prod.mk.inj (Result.ok_injective hlv)).2
      cases hi0 : i0 with
      | none =>
        rw [hi0] at hi1
        simp [core.option.Option.expect, ofOption] at hi1
      | some idx0 =>
        rw [hi0] at hlv1
        unfold verified_level_store.intern at hlv1
        obtain ⟨len0, hlenVal, hlv1⟩ := bind_eq_ok hlv1
        have hlen0Val : len0.val = 0 := (arena_len_spec hlenVal).trans hlen0
        obtain ⟨bfits, _, hlv1⟩ := bind_eq_ok hlv1
        split at hlv1
        · obtain ⟨o, _, hlv1⟩ := bind_eq_ok hlv1
          obtain ⟨s, hs, hlv1⟩ := bind_eq_ok hlv1
          have hsInl : s = Sum.inl () := by
            cases o with
            | none => exact (Result.ok_injective hs).symm
            | some idx =>
              simp only [lift, bind_ok] at hs
              obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
              have ho1None : o1 = none := by
                have htg := arena_try_get ho1 hwf0
                rw [hnone0] at htg; exact htg
              rw [ho1None] at hs
              obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs1
              exact (Result.ok_injective hs).symm
          simp only [hsInl] at hlv1
          split at hlv1
          · cases (Prod.mk.inj (Result.ok_injective hlv1)).1
          · simp only [lift, bind_ok] at hlv1
            split at hlv1
            · cases (Prod.mk.inj (Result.ok_injective hlv1)).1
            · obtain ⟨al2, hal2, hlv1⟩ := bind_eq_ok hlv1
              obtain ⟨_, _, hlv1⟩ := bind_eq_ok hlv1
              have hinj := Result.ok_injective hlv1
              simp only [Prod.mk.injEq] at hinj
              obtain ⟨_, rfl, _⟩ := hinj
              have hbd : arenaLen al + 1 ≤ Usize.max + 1 := by rw [hlen0]; omega
              obtain ⟨_, _, _, _, hpushGt⟩ := arena_push_spec hwf0 hbd hal2
              rw [hpushGt (k' + 1) (by omega)]
              exact hnone0 (k' + 1)
        · cases (Prod.mk.inj (Result.ok_injective hlv1)).1
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hst
  obtain ⟨an, han, hst⟩ := bind_eq_ok hst
  obtain ⟨am, ham, hst⟩ := bind_eq_ok hst
  obtain ⟨th, _, hst⟩ := bind_eq_ok hst
  obtain ⟨cfn, hcfn, hst⟩ := bind_eq_ok hst
  cases Result.ok_injective hst
  obtain ⟨hwn, hln, hnn⟩ := arena_default_wf_local han
  obtain ⟨hwm, hlm, hnm⟩ := arena_default_wf_local ham
  have hfnE := cache_default_empty hcfn
  have hhmE : hm.contents.entries = [] := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  let sc0 : scope_backend.Storage :=
    { nodes := an, «meta» := am, hints := th, free_names := cfn,
      subst_cache := cfn, abstract_cache := cfn, block_cache := cfn,
      values := alloc.vec.Vec.new U32, base_len := 0#usize }
  have hTSOK : TermStoreOK u.levels sc0 :=
    { levelsWF := hlw.mem
      nodesWF := hwn
      metasWF := hwm
      len := by simp [sc0, hln, hlm]
      decodes := fun e he => by simp [sc0, hln] at he
      exact := fun e m _ hm _ => by simp [sc0, hnm] at hm
      poly := fun e m _ hm _ _ => by simp [sc0, hnm] at hm
      levelsIn := fun i nd hi => by simp [sc0, hnn] at hi }
  have hSOK : StoreOK u.levels sc0 :=
    { terms := hTSOK
      freeNames := ⟨fun _ _ hc => (cache_has_of_empty hfnE hc).elim,
                    fun e _ hc => by simp [sc0, hnn] at hc⟩
      abstracts := fun _ _ _ _ hc => (cache_has_of_empty hfnE hc).elim
      substs := fun _ _ _ _ hc => (cache_has_of_empty hfnE hc).elim
      blocks := fun _ _ _ hc => (cache_has_of_empty hfnE hc).elim
      values := fun _ hmem => by cases hmem }
  let t0 : term.Terms :=
    { scope := sc0, u := u, instantiated := hm,
      instance_params := vp0, instance_levels := vp0 }
  have hInst : InstOK t0 := by
    refine ⟨[], by simp [t0, hvp0E], fun e r hl => ?_⟩
    simp [t0, KernelModel.FiniteMap.lookup, hhmE] at hl
  exact ⟨hSOK, hlw, hInst, fun k m hm => by simp [hnm] at hm, hnn, huCells⟩

private theorem storage_map_default_empty {K V : Type}
    {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) :
    m.flat = none ∧ m.«local».contents.entries = [] ∧ m.undo = none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  exact ⟨rfl, rfl, rfl⟩

private theorem env_new_invariants {e : env.Environment} {t : term.Terms}
    (he : env.Environment.new = Result.ok e) :
    EnvOK t e synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK e := by
  unfold env.Environment.new at he
  obtain ⟨e0, he0, he⟩ := bind_eq_ok he
  obtain ⟨a0, ha0, he⟩ := bind_eq_ok he
  obtain ⟨a1, ha1, he⟩ := bind_eq_ok he
  obtain ⟨a2, ha2, he⟩ := bind_eq_ok he
  obtain ⟨mInt, hmInt, he⟩ := bind_eq_ok he
  obtain ⟨⟨m1, back⟩, hnm, he⟩ := bind_eq_ok he
  obtain ⟨m2, hm2, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  have ha0Eq : a0 = toStr "" := by
    unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at ha0
    cases Result.ok_injective ha0
    rfl
  subst ha0Eq
  unfold env.Environment.name_map_mut at hnm
  obtain ⟨⟨lab, lab1⟩, _, hnm⟩ := bind_eq_ok hnm
  obtain ⟨⟨m1', mkBack⟩, hmk, hnm⟩ := bind_eq_ok hnm
  unfold alloc.sync.Arc.make_mut at hmk
  have hmkEq := Result.ok_injective hmk
  simp only [Prod.mk.injEq] at hmkEq
  obtain ⟨rfl, rfl⟩ := hmkEq
  have hnmEq := Result.ok_injective hnm
  simp only [Prod.mk.injEq] at hnmEq
  obtain ⟨rfl, rfl⟩ := hnmEq
  unfold env.Environment.Insts.CoreDefaultDefault.default at he0
  obtain ⟨ad, had, he0⟩ := bind_eq_ok he0
  obtain ⟨an, han, he0⟩ := bind_eq_ok he0
  obtain ⟨anm, hanm, he0⟩ := bind_eq_ok he0
  obtain ⟨ank, hank, he0⟩ := bind_eq_ok he0
  obtain ⟨ani, hani, he0⟩ := bind_eq_ok he0
  obtain ⟨occ, hocc, he0⟩ := bind_eq_ok he0
  obtain ⟨ml, _, he0⟩ := bind_eq_ok he0
  have he0Eq := Result.ok_injective he0
  unfold core.option.Option.Insts.CoreDefaultDefault.default at hocc
  cases Result.ok_injective hocc
  unfold alloc.sync.Arc.default at had hanm
  dsimp only [storage.Map.Insts.CoreDefaultDefault] at had hanm
  obtain ⟨hdF, hdE, _⟩ := storage_map_default_empty had
  obtain ⟨hnmF, hnmE, _⟩ := storage_map_default_empty hanm
  obtain ⟨hniF, hniE, _⟩ := storage_map_default_empty hani
  rw [← he0Eq] at ha1 ha2 hmInt hm2
  obtain ⟨hwn0, hln0, _⟩ := arena_default_wf_local han
  obtain ⟨hwk0, hlk0, hnoneK0⟩ := arena_default_wf_local hank
  obtain ⟨hwn1, _, hln1, hpushN0, _⟩ := arena_push_spec hwn0 (by rw [hln0]; omega) ha1
  obtain ⟨hwk1, _, hlk1, hpushK0, hpushKGt⟩ := arena_push_spec hwk0 (by rw [hlk0]; omega) ha2
  rw [hln0] at hpushN0 hln1
  rw [hlk0] at hpushK0 hpushKGt hlk1
  let eFinal : env.Environment := { e0 with
    names := a1, name_keys := a2, name_intern := mInt, name_map := m2,
    checking_cache := none, names_ledger := { e0.names_ledger with label := lab }, last_label := lab1 }
  have heFinalDecls : eFinal.decls = ad := by dsimp [eFinal]; rw [← he0Eq]
  have hTableEmpty : EnvRows eFinal (fun _ => none) :=
    { map := fun n => by
        unfold Leap.EndStatement.lookupDeclInMap
        rw [heFinalDecls]
        unfold storage.Map.get
        simp only [hdF]
        unfold std.collections.hash.map.HashMap.get
        rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩]
        simp [hdE]
      names := fun _ _ h => by cases h
      dense := fun _ _ hcc => by cases hcc
      metaAbsent := fun _ _ hcc => by cases hcc
      metaClass := fun _ _ hcc => by cases hcc
      metaNonrec := fun _ _ hcc => by cases hcc
      metaPresent := fun _ _ hcc => by cases hcc }
  have hNameGet : ∀ q n, nameGet eFinal q = Result.ok (some n) → q = toStr "" ∧ n = 0#u32 := by
    intro q n hq
    unfold nameGet at hq
    dsimp only [eFinal] at hq
    rw [show alloc.sync.Arc.deref m2 = m2 from rfl,
      map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr
        (B := core.borrow.BorrowArc Str) (f := fun x => x) (fun _ => rfl) lawfulEq_str hm2 q] at hq
    by_cases hqq : q = toStr ""
    · subst hqq
      simp only [ite_true] at hq
      exact ⟨rfl, (Option.some.inj (Result.ok_injective hq)).symm⟩
    · simp only [hqq, ite_false] at hq
      exfalso
      unfold storage.Map.get at hq
      simp only [hnmF] at hq
      unfold std.collections.hash.map.HashMap.get at hq
      rw [KernelModel.search_spec _ _ (fun x : alloc.sync.Arc Str => x)
        ⟨fun _ => rfl, fun a b => by rw [lawfulEq_str a b]; congr 2⟩] at hq
      simp [hnmE] at hq
  have hInternGet : ∀ k n, internGet eFinal k = Result.ok (some n) ↔ k = env.NameKey.Root ∧ n = 0#u32 := by
    intro k n
    unfold internGet
    dsimp only [eFinal]
    rw [map_get_insert _ _ _ _ _ _ env.NameKey.Insts.CoreCloneClone lawfulEq_nameKey
      (B := core.borrow.Borrow.Blanket env.NameKey) (f := id) (fun _ => rfl) lawfulEq_nameKey hmInt k]
    constructor
    · intro hk
      by_cases hkr : k = env.NameKey.Root
      · subst hkr
        simp at hk
        exact ⟨rfl, hk.symm⟩
      · simp [hkr] at hk
        exfalso
        unfold storage.Map.get at hk
        simp only [hniF] at hk
        unfold std.collections.hash.map.HashMap.get at hk
        rw [KernelModel.search_spec _ _ id
          ⟨fun _ => rfl, fun a b => by rw [lawfulEq_nameKey a b]; congr 2⟩] at hk
        simp [hniE] at hk
    · rintro ⟨rfl, rfl⟩
      simp
  change EnvOK t eFinal synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK eFinal
  refine ⟨?_, ?_⟩
  · refine
      { table := hTableEmpty
        tyClosed := fun _ _ h => by cases h
        valueClosed := fun _ _ _ _ h => by cases h
        rhsClosed := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
        resLevel := fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h
        ctorFields := fun _ _ _ _ _ h => by cases h
        reservedSafe := fun _ _ _ h => by cases h
        reservedNamed := fun text n _ hr => by
          rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at hr
          obtain ⟨o, ho, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr
          obtain ⟨rfl, rfl⟩ := hNameGet text n ho
          exact hpushN0
        rowsNamed := fun _ _ h => by cases h
        namesWF := hwn1
        quotKind := fun _ _ _ h => by cases h }
  · refine ⟨hwn1, hwk1, by rw [hln1, hlk1], hpushK0, hpushN0, ?_, ?_, ?_, ?_⟩
    · intro q n hq
      obtain ⟨rfl, rfl⟩ := hNameGet q n hq
      exact hpushN0
    · intro k n hk
      obtain ⟨rfl, rfl⟩ := (hInternGet k n).mp hk
      exact hpushK0
    · intro i k hk
      cases i with
      | zero =>
        rw [hpushK0] at hk
        cases Option.some.inj hk
        exact ⟨0#u32, rfl, (hInternGet .Root 0#u32).mpr ⟨rfl, rfl⟩⟩
      | succ i' =>
        rw [hpushKGt (i' + 1) (by omega), hnoneK0 (i' + 1)] at hk
        cases hk
    · intro i k hpos hk
      cases i with
      | zero => omega
      | succ i' =>
        rw [hpushKGt (i' + 1) (by omega), hnoneK0 (i' + 1)] at hk
        cases hk

/-- **§1 Headline Theorem (`parse.Input.new` Entry-Point Soundness):**
`parse.Input.new threads = Result.ok inp` produces a drained `parse.Input` with full physical
invariants (`StoreOK`, `LevelArenaWF`, `InstOK`, `EnvOK`, `NameTablesOK`, `StoreInv`) and
couples directly to `initLogicalWorld` with `WorldAgreesC` and `ForallEnv (StepOK Entry.SetSupported)`. -/
theorem input_new_entry_sound
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} {kn : nbe.Known} {K : U32 → Prop}
    (hnew : parse.Input.new threads = Result.ok inp)
    (hkn : nbe.Known.new inp.env inp.context = Result.ok kn) :
    inp.jobs.val = [] ∧
    inp.pending.val = [] ∧
    inp.pending_batch = none ∧
    inp.stores.val = [] ∧
    inp.transaction_failed = false ∧
    inp.transaction = none ∧
    inp.views.current = none ∧
    StoreOK inp.t.u.levels inp.t.scope ∧
    LevelArenaWF inp.t.u.levels ∧
    InstOK inp.t ∧
    (∀ k m, arenaCell inp.t.scope.«meta» k = some m → m.free.val = 0) ∧
    EnvOK inp.t inp.env synthetic.Context.LIVE (fun _ => none) ∧
    NameTablesOK inp.env ∧
    (∀ W', StoreInv W' Ghost.init inp.checks inp.env) ∧
    WorldAgreesC (staticWorld inp.t inp.env inp.context kn) emptyGen K
      (initLogicalWorld inputNewSrcLevels) ∧
    (initLogicalWorld inputNewSrcLevels).nodes = arenaCell inp.t.scope.nodes ∧
    (initLogicalWorld inputNewSrcLevels).srcLevels = arenaCell inp.t.u.levels ∧
    Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported)
      (Env.Prefix.refl : (initLogicalWorld inputNewSrcLevels).E.as ⟶
        (initLogicalWorld inputNewSrcLevels).E.as) := by
  have hWA := input_new_worldAgreesC (K := K) hnew hkn
  unfold parse.Input.new at hnew
  obtain ⟨t, ht, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im1, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨dg, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨s, hs, hnew⟩ := bind_eq_ok hnew
  obtain ⟨c, _, hnew⟩ := bind_eq_ok hnew
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hnew
  obtain ⟨hm, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨hm1, _, hnew⟩ := bind_eq_ok hnew
  obtain ⟨mv, hmv, hnew⟩ := bind_eq_ok hnew
  obtain ⟨f, _, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  have hmvCur : mv.current = none := by
    unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨o, ho, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
    cases Result.ok_injective hmv
    unfold core.option.Option.Insts.CoreDefaultDefault.default at ho
    exact (Result.ok_injective ho).symm
  obtain ⟨hok, hlw, hinst, hmeta0, hnd0, hlv0⟩ := terms_new_invariants ht
  obtain ⟨hE, hnt⟩ := env_new_invariants (t := t) he
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hmvCur, hok, hlw, hinst, hmeta0, hE, hnt,
    fun W' => (store_default_inv hs).1, hWA, ?_, ?_, .refl⟩
  · funext k; exact (hnd0 k).symm
  · funext k; exact (hlv0 k).symm

/-! ### 2. Term / Level / Name Builder Entry Points (`str_name`, `num_name`, `level`, `node`) -/

private theorem storeInv_of_same_rows {W : World} {G : Ghost} {s : nbe.Store}
    {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t ev' ctx rows) :
    StoreInv W G s ev' := by
  refine h.transport h.clearable (fun _ _ h0 => h0) rfl rfl (fun _ _ h0 => h0)
    h.cache.scopes h.scopesValid h.scopesBound h.lastScopeValid (hheadsEnv := fun hh => ?_)
  intro k v n ls hpack hhas
  obtain ⟨c, hslot, hcls, hcont⟩ := hh k v n ls hpack hhas
  refine ⟨c, hslot, ?_, ?_⟩
  · intro vw hvw
    have hcl0 := hcls { vw with env := ev } rfl
    have hcl1 := view_class_rows_env hE.table (vw := { vw with env := ev }) rfl hcl0
    obtain ⟨c', hc'⟩ := view_class_total hE' hvw n
    have hc'Eq := view_class_rows_env hE'.table hvw hc'
    rw [← hcl1] at hc'Eq
    rwa [hc'Eq] at hc'
  · obtain ⟨b, hb⟩ := contains_decl_total hE'.table n
    have h1 := (contains_decl_rows hE.table hcont).mp rfl
    have h2 := (contains_decl_rows hE'.table hb).mpr h1
    rwa [h2] at hb

/-- `parse.Input.str_name` frames all non-environment fields, keeps `DeclsKept`, preserves
`NameTablesOK`, `EnvOK`, `StoreInv`, and extends `env.names`. -/
theorem input_str_name_sound {inp inp' : parse.Input} {pre n : U32} {part : Str}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    inp' = { inp with env := inp'.env } ∧
    DeclsKept inp.env inp'.env ∧
    NamesGrow inp.env inp'.env ∧
    NamesKeep inp.env inp'.env ∧
    NewCells inp.env inp'.env ∧
    ArenaExtends inp.env.names inp'.env.names ∧
    NameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env ctx rows ∧
    (∀ W G, StoreInv W G inp.checks inp.env → StoreInv W G inp'.checks inp'.env) := by
  unfold parse.Input.str_name at h
  obtain ⟨⟨n', ev'⟩, hs, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  obtain ⟨hnt', _, _, _⟩ := str_name_tables hnt hs
  obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns hs
  have hE' := hE.intern hk hg hkeep hc
  exact ⟨rfl, hk, hg, hkeep, hc, (hkeep hE.namesWF).2, hnt', hE',
    fun _ _ hst => storeInv_of_same_rows hst hE hE'⟩

/-- `parse.Input.num_name` frames all non-environment fields, keeps `DeclsKept`, preserves
`NameTablesOK`, `EnvOK`, `StoreInv`, and extends `env.names`. -/
theorem input_num_name_sound {inp inp' : parse.Input} {pre n : U32}
    {part : num_bigint.biguint.BigUint} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.num_name inp pre part = Result.ok (n, inp')) :
    inp' = { inp with env := inp'.env } ∧
    DeclsKept inp.env inp'.env ∧
    NamesGrow inp.env inp'.env ∧
    NamesKeep inp.env inp'.env ∧
    NewCells inp.env inp'.env ∧
    ArenaExtends inp.env.names inp'.env.names ∧
    NameTablesOK inp'.env ∧
    EnvOK inp'.t inp'.env ctx rows ∧
    (∀ W G, StoreInv W G inp.checks inp.env → StoreInv W G inp'.checks inp'.env) := by
  unfold parse.Input.num_name env.Environment.num_name at h
  obtain ⟨⟨n', ev'⟩, hs, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  obtain ⟨hnt', _, _, _⟩ := intern_name_tables hnt hs
  have hk := intern_name_kept hs
  have hg := intern_name_grow hs
  have hkeep := intern_name_keep hs
  have hc := intern_name_cells hs
  have hE' := hE.intern hk hg hkeep hc
  exact ⟨rfl, hk, hg, hkeep, hc, (hkeep hE.namesWF).2, hnt', hE',
    fun _ _ hst => storeInv_of_same_rows hst hE hE'⟩

/-- `parse.Input.level` frames all non-term fields, preserves `StoreOK`, `LevelArenaWF`,
`InstOK`, `EnvOK`, extends `t.u.levels`, and installs `lv` at `idx`. -/
theorem input_level_sound {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env ctx rows)
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t = { inp.t with u := inp'.t.u } ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
    arenaCell inp'.t.u.levels idx.val = some lv ∧
    EnvOK inp'.t inp'.env ctx rows := by
  have hStep : term.Terms.level inp.t lv = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
    unfold parse.Input.level at h
    cases lv with
    | Zero =>
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
    | Param nm =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
    | Succ _ | Max _ _ | IMax _ _ =>
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
  obtain ⟨hl, hinp'⟩ := hStep
  obtain ⟨ht', hok', hlw', hinst', hxL, hcell⟩ := terms_level_ok hok hlw hinst hl
  have hsc : inp'.t.scope = inp.t.scope := by rw [ht']
  refine ⟨hinp', ht', hok', hlw', hinst', hxL, hcell, ?_⟩
  rw [hinp']
  exact hE.grow (by rw [hsc]; exact ArenaExtends.refl _) hlw.mem hlw'.mem hxL

/-- `parse.Input.node` frames all non-term fields, preserves `StoreOK`, `LevelArenaWF`,
`InstOK`, `EnvOK`, extends `t.scope.nodes` and `t.scope.meta`, and denotes `raw` at `idx`. -/
theorem input_node_sound {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    {raw : RawTerm} {rows : U32 → Option env.Decl} {ctx : synthetic.Context}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env ctx rows)
    (hraw : RawOfNode (arenaCell inp.t.scope.nodes) nd raw)
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t = { inp.t with scope := inp'.t.scope } ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧
    LevelArenaWF inp'.t.u.levels ∧
    InstOK inp'.t ∧
    ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧
    ArenaExtends inp.t.scope.«meta» inp'.t.scope.«meta» ∧
    RawTermDenotes (arenaCell inp'.t.scope.nodes) idx raw ∧
    EnvOK inp'.t inp'.env ctx rows := by
  have hStep : term.Terms.node inp.t nd = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
    unfold parse.Input.node at h
    cases nd with
    | Const _ _ | Proj _ _ _ =>
      simp only [bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
    | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Nat _ | Str _ =>
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      obtain ⟨⟨i', t'⟩, ht', hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      exact ⟨ht', rfl⟩
  obtain ⟨hn, hinp'⟩ := hStep
  obtain ⟨hok', hxN, huEq, hden⟩ := terms_node_store_ok hok hraw hn
  obtain ⟨_, _, _, _, hxM, _⟩ := terms_node_spec hok.terms.wf hn
  have hsc : inp'.t = { inp.t with scope := inp'.t.scope } := terms_node_scope hn
  have hinst' : InstOK inp'.t := by
    obtain ⟨vals, hv, hc⟩ := hinst
    refine ⟨vals, ?_, ?_⟩
    · rw [hsc]; exact hv
    · rw [hsc]; exact hc.mono hxN (ArenaExtends.refl _)
  refine ⟨hinp', hsc, hok', by rw [huEq]; exact hlw, hinst', hxN, hxM, hden, ?_⟩
  rw [hinp']
  exact hE.grow hxN hlw.mem (by rw [huEq]; exact hlw.mem) (by rw [huEq]; exact ArenaExtends.refl _)

private theorem staticWorld_decl_of_envOK_local {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) {n : U32} {d : DeclInfo}
    (hd : (staticWorld t ev ctx kn).decl n = some d) :
    ∃ dRaw, rows n = some dRaw ∧ d = declInfo dRaw := by
  classical
  simp only [staticWorld] at hd
  split at hd
  · rename_i hex
    cases Option.some.inj hd
    obtain ⟨r, hr, hok⟩ := bind_eq_ok hex.choose_spec
    cases r with
    | Err e =>
      obtain ⟨e1, _, hok2⟩ := bind_eq_ok hok
      cases Result.ok_injective hok2
    | Ok dRaw =>
      have hdEq : dRaw = hex.choose := core.result.Result.Ok.inj (Result.ok_injective hok)
      rw [hdEq] at hr
      exact ⟨hex.choose, (env_get_rows hE.table n hex.choose).mp hr, rfl⟩
  · cases hd

private theorem cRowEdge_back_of_envOK {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE₀ : EnvOK t₀ ev₀ ctx rows)
    (hDeclEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).decl n = (staticWorld t₀ ev₀ ctx kn).decl n)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    {n m : U32} (he : CRowEdge (staticWorld t₁ ev₁ ctx kn) n m) :
    CRowEdge (staticWorld t₀ ev₀ ctx kn) n m := by
  have hxNode : ∀ e nd, (staticWorld t₀ ev₀ ctx kn).node e = some nd →
      (staticWorld t₁ ev₁ ctx kn).node e = some nd := fun e nd h => hxN e.val nd h
  have hRowOf : ∀ k d, (staticWorld t₀ ev₀ ctx kn).decl k = some d →
      ∃ dRaw, rows k = some dRaw ∧ d = declInfo dRaw := fun k d hd =>
    staticWorld_decl_of_envOK_local hE₀ hd
  cases he with
  | ty hd htm =>
    have hd₀ := (hDeclEq n).symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf n _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.tyClosed n dRaw hr
    exact .ty hd₀ (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | defVal hd hs hk htm =>
    have hd₀ := (hDeclEq n).symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf n _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.valueClosed n dRaw _ _ hr hk
    exact .defVal hd₀ hs hk (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | recRuleCtor hd hk hmem =>
    exact .recRuleCtor ((hDeclEq n).symm.trans hd) hk hmem
  | recRuleRhs hd hk hmem htm =>
    have hd₀ := (hDeclEq n).symm.trans hd
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf n _ hd₀
    obtain ⟨raw, hraw, _⟩ := hE₀.rhsClosed n dRaw _ _ _ _ _ _ _ _ hr hk hmem
    exact .recRuleRhs hd₀ hk hmem (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | ctorInduct hd hk => exact .ctorInduct ((hDeclEq n).symm.trans hd) hk
  | recInduct hd hk => exact .recInduct ((hDeclEq n).symm.trans hd) hk
  | indCtor hd hk hmem => exact .indCtor ((hDeclEq n).symm.trans hd) hk hmem
  | indAll hd hk hmem => exact .indAll ((hDeclEq n).symm.trans hd) hk hmem

private theorem cFootprint_back_of_envOK {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {g : GenContextC} {K : U32 → Prop}
    (hE₀ : EnvOK t₀ ev₀ ctx rows)
    (hDeclEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).decl n = (staticWorld t₀ ev₀ ctx kn).decl n)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    {n : U32} (hfp : CFootprint (staticWorld t₁ ev₁ ctx kn) g K n) :
    CFootprint (staticWorld t₀ ev₀ ctx kn) g K n := by
  induction hfp with
  | ofKey hk => exact .ofKey hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ hedge ih => exact .step ih (cRowEdge_back_of_envOK hE₀ hDeclEq hxN hedge)

/-- Preserves `WorldAgreesC` and yields a reflexive `DeclStreamStep` across any pure
arena / name-table builder step (`str_name`, `num_name`, `level`, `node`) that leaves `decls`
and `authorized` unchanged and preserves `Known`. -/
private theorem nativeResult_congr {W₀ W₁ : World}
    (hDeclEq : ∀ k, W₁.decl k = W₀.decl k) (hKnEq : W₁.known = W₀.known)
    {op : nbe.NatOp} {x y : Nat} {r : CVal} (h : NativeResult W₁ op x y r) :
    NativeResult W₀ op x y r := by
  have hCls : ∀ k, W₁.cls k = W₀.cls k := fun k => by unfold World.cls; rw [hDeclEq k]
  cases op <;> simp only [NativeResult, World.ReservedSafe, World.Named, World.ClassFits,
    hDeclEq, hKnEq, hCls] at h ⊢ <;> exact h

theorem worldAgreesC_of_builder_step {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {g₀ : GenContextC} {K₀ : U32 → Prop} {L₀ : LogicalWorld}
    (hE₀ : EnvOK t₀ ev₀ ctx rows)
    (hL₀ : WorldAgreesC (staticWorld t₀ ev₀ ctx kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = arenaCell t₀.scope.nodes)
    (hL₀src : L₀.srcLevels = arenaCell t₀.u.levels)
    (hDeclEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).decl n = (staticWorld t₀ ev₀ ctx kn).decl n)
    (hAuthEq : ∀ n, (staticWorld t₁ ev₁ ctx kn).authorized n = (staticWorld t₀ ev₀ ctx kn).authorized n)
    (hNatOpEq : ∀ n op, (staticWorld t₁ ev₁ ctx kn).decl n ≠ none →
      (staticWorld t₁ ev₁ ctx kn).natOp n = some op → (staticWorld t₀ ev₀ ctx kn).natOp n = some op)
    (hxN : ArenaExtends t₀.scope.nodes t₁.scope.nodes)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hkm₁ : GenKnownMatch (staticWorld t₁ ev₁ ctx kn) g₀) :
    let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
      (arenaCell t₁.scope.nodes) (arenaCell t₁.u.levels) L₀.ps L₀.hnodup L₀.unsafe_ L₀.partial_
    WorldAgreesC (staticWorld t₁ ev₁ ctx kn) g₀ K₀ L₁ ∧
    ∃ st : DeclStreamStep ⟨staticWorld t₀ ev₀ ctx kn, g₀, K₀, L₀⟩
        ⟨staticWorld t₁ ev₁ ctx kn, g₀, K₀, L₁⟩,
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre := by
  let W₀ := staticWorld t₀ ev₀ ctx kn
  let W₁ := staticWorld t₁ ev₁ ctx kn
  let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
    (arenaCell t₁.scope.nodes) (arenaCell t₁.u.levels) L₀.ps L₀.hnodup L₀.unsafe_ L₀.partial_
  have hNodeEq : ∀ e nd, L₀.nodes e = some nd → L₁.nodes e = some nd := by
    intro e nd hnd; rw [hL₀nd] at hnd; exact hxN e nd hnd
  have hSrcEq : ∀ l v, L₀.srcLevels l = some v → L₁.srcLevels l = some v := by
    intro l v hlv; rw [hL₀src] at hlv; exact hxL l v hlv
  have hRoleRefl : ∀ {ζ : Sigs} (rc : RoleCoord (ζ := ζ)), rc.map Sigs.Prefix.refl = rc := by
    intro ζ rc; cases rc <;> rfl
  have hTeleMapRefl : ∀ {ζ : Sigs} {ℓ m n : Nat} (Δ : Metalean.Ctx ζ ℓ m n),
      Tele.map (fun _ e => Expr.map Sigs.Prefix.refl e) Δ = Δ := by
    intro ζ ℓ m n Δ
    induction Δ with
    | nil => rfl
    | snoc Δ' A ih =>
      change (Tele.map (fun _ e => Expr.map Sigs.Prefix.refl e) Δ').snoc (Expr.map Sigs.Prefix.refl A) = _
      have hA : Expr.map Sigs.Prefix.refl A = A := (Expr.functor ℓ _).map_id_apply ζ A
      rw [ih, hA]
  have hDecorRefl : ∀ {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (Sig.inductive ι)}
      (d : IndBlockDecor E η), d.map Env.Prefix.refl = d := by
    intro ζ E ι η d
    cases d with
    | mk perm sf op =>
      dsimp only [IndBlockDecor.map]
      congr 1
      funext s c
      exact hTeleMapRefl _
  have hBExtRefl : BindingTableExtends L₀.B L₁.B Env.Prefix.refl :=
    { pre_sigs := rfl
      resolve_mono := fun _ _ h => h
      coord_mono := fun _ rc h => by
        change L₁.B.coord _ = some (rc.map Sigs.Prefix.refl)
        rw [hRoleRefl]; exact h
      support_mono := fun _ _ h => h
      indDecor_mono := fun _ d h => by rw [hDecorRefl]; exact h }
  have hL₁ : WorldAgreesC W₁ g₀ K₀ L₁ :=
    { declSound := fun n d occ hd hres =>
        rowReadsAsC_lift_step (L₀ := L₀) (L₁ := L₁) Env.Prefix.refl hBExtRefl hNodeEq hSrcEq
          (fun _ dec₁ h => ⟨dec₁, h, (hDecorRefl dec₁).symm⟩)
          (hL₀.declSound n d occ (by rw [← hDeclEq n]; exact hd) hres)
      resolveSafe := fun n occ hres => by
        obtain ⟨d, hd, hs⟩ := hL₀.resolveSafe n occ hres
        exact ⟨d, by rw [hDeclEq n]; exact hd, hs⟩
      resolvesSafeFoot := fun n d hfp hd hs =>
        hL₀.resolvesSafeFoot n d (cFootprint_back_of_envOK hE₀ hDeclEq hxN hfp)
          (by rw [← hDeclEq n]; exact hd) hs
      spellingsAgree := fun sp hsp => by
        have hs0 := hL₀.spellingsAgree sp hsp
        cases hgr : g₀.resolve sp with
        | none => simpa [hgr] using hs0
        | some n =>
          simp only [hgr] at hs0 ⊢
          dsimp only [W₁]
          rw [hDeclEq n]
          exact hs0
      knownMatch := hkm₁
      nodesAgree := fun _ _ h => h
      nodesAgreeInv := fun _ _ h => h
      ctorCoordKind := fun n d occ {_} η sSort c hd hres hco =>
        hL₀.ctorCoordKind n d occ η sSort c (by rw [← hDeclEq n]; exact hd) hres hco
      srcLevelsAgree := fun _ _ h => h
      levelsAgree := fun l u hl => by
        classical
        simp only [W₁, staticWorld] at hl
        split at hl
        · rename_i hex; cases Option.some.inj hl
          exact rawUnivEval_of_lvlEval (fun _ => rfl) hex.choose_spec
        · cases hl
      reservedBuiltins :=
        ⟨fun n d hgr hd hs => hL₀.reservedBuiltins.1 n d hgr (by rw [← hDeclEq n]; exact hd) hs,
         fun n d hgr hd hs => hL₀.reservedBuiltins.2.1 n d hgr (by rw [← hDeclEq n]; exact hd) hs,
         fun n d hgr hd hs => hL₀.reservedBuiltins.2.2.1 n d hgr (by rw [← hDeclEq n]; exact hd) hs,
         fun n d hgr hd hs => hL₀.reservedBuiltins.2.2.2.1 n d hgr (by rw [← hDeclEq n]; exact hd) hs,
         hL₀.reservedBuiltins.2.2.2.2⟩
      nativeSound := fun cname op x y r occ rc hcls hnop hauth hnr hres hco => by
        have hcls0 : W₀.ClassIs cname .Definition := by
          unfold World.ClassIs World.cls at hcls ⊢; rw [← hDeclEq cname]; exact hcls
        have hdeclNe : W₁.decl cname ≠ none := by
          intro hnone
          unfold World.ClassIs World.cls at hcls
          rw [hnone] at hcls
          simp [classOf] at hcls
        have hnop0 : W₀.natOp cname = some op := hNatOpEq cname op hdeclNe hnop
        have hauth0 : W₀.authorized cname := by rw [← hAuthEq cname]; exact hauth
        have hnr0 : NativeResult W₀ op x y r := nativeResult_congr hDeclEq rfl hnr
        exact hL₀.nativeSound cname op x y r occ rc hcls0 hnop0 hauth0 hnr0 hres hco
      propProjMotiveOK := hL₀.propProjMotiveOK }
  exact ⟨hL₁, ⟨.refl, rfl, fun _ => hL₁⟩, .refl⟩

/-! ### 3. Declaration Submission (`finish_package`, `declare_inner`, `declaration.Input.declare`) -/

/-- `parse.Input.finish_package` on `.Ok ()` frames every state field except `count` and `checks`,
and resets `checks` to a fresh `nbe.Store.default` satisfying `StoreInv` for every world `W'`. -/
theorem finish_package_ok {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish_package inp r = Result.ok (.Ok (), inp')) :
    r = .Ok () ∧
    inp'.t = inp.t ∧
    inp'.env = inp.env ∧
    inp'.jobs = inp.jobs ∧
    inp'.pending = inp.pending ∧
    inp'.pending_batch = inp.pending_batch ∧
    inp'.stores = inp.stores ∧
    inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    (∀ W', StoreInv W' Ghost.init inp'.checks inp'.env) := by
  unfold parse.Input.finish_package at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  | Ok u =>
    cases u
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, rfl⟩ := hinj
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun W' => (store_default_inv hs).1⟩

private theorem declare_closure1_loop_inl_err (v : alloc.vec.Vec U32) (inp : parse.Input) :
    ∀ (i : Usize) (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
        v inp i = Result.ok (Sum.inl r) →
      ∃ e, r = .Err e := by
  partial_induct
    declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
  intro loop ih i r h
  beta_reduce at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨r0, _, h⟩ := bind_eq_ok h
    cases r0 with
    | Ok u =>
      cases u
      obtain ⟨i4, _, h⟩ := bind_eq_ok h
      exact ih i4 r h
    | Err e =>
      have hinj := Result.ok_injective h
      cases Sum.inl.inj hinj
      exact ⟨e, rfl⟩
  · cases Result.ok_injective h

/-- Exact Rust-faithful case analysis of `declaration.Input.declare` (with `inp.views.current = none`,
as holds throughout M1 without `begin_module`). Every successful `declare` guarantees
`transaction_failed = false`, routes through `declare_inner`, and lands in one of the exact
Rust declaration arms. -/
theorem declare_ok_dispatch {inp inp' : parse.Input} {d : declaration.Declaration}
    (hNoMod' : ∀ inp1, declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp') ∧
    ((declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true) ∧ inp' = inp) ∨
     (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false) ∧
      match d with
      | .Axiom sig uns =>
        ∃ decl, declaration.Signature.into_decl sig inp .Axiom uns false = Result.ok (.Ok decl) ∧
          parse.Input.install inp decl none false false = Result.ok (.Ok (), inp')
      | .Definition sig val hints safety =>
        declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
        ∃ decl,
          declaration.Signature.into_decl sig inp (.Definition val hints)
            (match safety with | .Unsafe => true | _ => false)
            (match safety with | .Partial => true | _ => false) = Result.ok (.Ok decl) ∧
          parse.Input.install inp decl (some val) false false = Result.ok (.Ok (), inp')
      | .Theorem sig val =>
        declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
        ∃ decl,
          declaration.Signature.into_decl sig inp .Opaque false false = Result.ok (.Ok decl) ∧
          parse.Input.install inp decl (some val) true true = Result.ok (.Ok (), inp')
      | .Opaque sig val uns =>
        declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
        ∃ decl,
          declaration.Signature.into_decl sig inp .Opaque uns false = Result.ok (.Ok decl) ∧
          parse.Input.install inp decl (some val) false false = Result.ok (.Ok (), inp')
      | .Inductive block =>
        ∃ inp1, inductive.add_typed inp block = Result.ok (.Ok (), inp1) ∧
          parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp')
      | .Quotient sig kind =>
        ∃ kindStr s decl inp1,
          declaration.QuotientKind.as_str kind = Result.ok kindStr ∧
          core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str kindStr = Result.ok s ∧
          declaration.Signature.into_decl sig inp (.Quot s) false false = Result.ok (.Ok decl) ∧
          quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1) ∧
          parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp')
      | .MutualDefinitions defs safety =>
        declaration.Input.mutual_definition_block inp defs safety = Result.ok (.Ok (), inp'))) := by
  have hOuter : inp.transaction_failed = false ∧
      declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp') := by
    unfold declaration.Input.declare at h
    obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
    unfold parse.transaction.Input.transaction_ready at hrdy
    split at hrdy
    · obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
      cases Result.ok_injective hrdy
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      cases hinj.1
    · rename_i htf
      have htfFalse : inp.transaction_failed = false := by
        cases h0 : inp.transaction_failed with
        | false => rfl
        | true => exact (htf h0).elim
      cases Result.ok_injective hrdy
      obtain ⟨⟨names, types⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨it, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨b, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨res, c⟩, hand, h⟩ := bind_eq_ok h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      cases hres : res with
      | Err e =>
        unfold core.result.Result.is_ok at hb1
        rw [hres] at hb1
        cases Result.ok_injective hb1
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        unfold parse.transaction.Input.transaction_result at h
        obtain ⟨be, hbe, h⟩ := bind_eq_ok h
        unfold core.result.Result.is_err at hbe
        rw [hres] at hbe
        cases Result.ok_injective hbe
        simp only [↓reduceIte] at h
        have hinj := Result.ok_injective h
        simp only [Prod.mk.injEq] at hinj
        rw [hres] at hinj
        cases hinj.1
      | Ok u =>
        cases u
        unfold core.result.Result.is_ok at hb1
        rw [hres] at hb1
        cases Result.ok_injective hb1
        simp only [↓reduceIte] at h
        rcases c with ⟨cb, cnames, cself1, cd⟩
        have hdi : declaration.Input.declare_inner inp d = Result.ok (.Ok (), cself1) := by
          unfold core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 at hand
          cases hr1c : r1 with
          | Err e =>
            simp only [hr1c, bind_ok] at hand
            simp at hand
            have h1 : core.result.Result.Err e = res := congrArg Prod.fst hand
            rw [← h1] at hres
            cases hres
          | Ok u1 =>
            cases u1
            simp only [hr1c] at hand
            obtain ⟨⟨r2, b2, back⟩, hcall, hand⟩ := bind_eq_ok hand
            obtain ⟨⟨r1', c1⟩, hco, hcall⟩ := bind_eq_ok hcall
            rcases c1 with ⟨_, _, i1, _⟩
            have hinjC := Result.ok_injective hcall
            simp only [Prod.mk.injEq] at hinjC
            obtain ⟨rfl, rfl, rfl⟩ := hinjC
            simp at hand
            have hEqR : r1' = res ∧ i1 = cself1 :=
              ⟨congrArg Prod.fst hand, congrArg (fun x => x.2.2.2.1) hand⟩
            unfold declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hco
            cases b with
            | false =>
              simp only [Bool.false_eq_true, not_false_eq_true, decide_true] at hco
              obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
              have hinj := Prod.mk.inj (Result.ok_injective hco)
              have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
              rw [hinj.1, hi2Eq] at hdi3
              rw [hEqR.1, hres, hEqR.2] at hdi3
              exact hdi3
            | true =>
              simp only [not_true_eq_false, decide_false] at hco
              obtain ⟨sloop, hsloop, hco⟩ := bind_eq_ok hco
              cases sloop with
              | inl rl =>
                obtain ⟨e, rfl⟩ := declare_closure1_loop_inl_err names inp 0#usize rl hsloop
                have hinj := Prod.mk.inj (Result.ok_injective hco)
                rw [← hEqR.1, ← hinj.1] at hres
                cases hres
              | inr _ =>
                obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
                have hinj := Prod.mk.inj (Result.ok_injective hco)
                have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
                rw [hinj.1, hi2Eq] at hdi3
                rw [hEqR.1, hres, hEqR.2] at hdi3
                exact hdi3
        have hNoMod1 : cself1.views.current = none := (hNoMod' cself1 hdi).1
        have hSelfEq : cself1 = inp' := by
          split at h
          · obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
            unfold parse.views.Input.in_module at hb2
            rw [hNoMod1] at hb2
            simp only [core.option.Option.is_some] at hb2
            have hb2False : b2 = false := (Result.ok_injective hb2).symm
            subst hb2False
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            unfold parse.transaction.Input.transaction_result at h
            obtain ⟨be, hbe, h⟩ := bind_eq_ok h
            unfold core.result.Result.is_err at hbe
            rw [hres] at hbe
            cases Result.ok_injective hbe
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            exact (Prod.mk.inj (Result.ok_injective h)).2
          · unfold parse.transaction.Input.transaction_result at h
            obtain ⟨be, hbe, h⟩ := bind_eq_ok h
            unfold core.result.Result.is_err at hbe
            rw [hres] at hbe
            cases Result.ok_injective hbe
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            exact (Prod.mk.inj (Result.ok_injective h)).2
        subst hSelfEq
        exact ⟨htfFalse, hdi⟩
  obtain ⟨htfFalse, hdi⟩ := hOuter
  have htfOut : inp'.transaction_failed = false := (hNoMod' inp' hdi).2.trans htfFalse
  refine ⟨htfFalse, htfOut, hdi, ?_⟩
  unfold declaration.Input.declare_inner at hdi
  obtain ⟨rid, hrid, hdi⟩ := bind_eq_ok hdi
  cases rid with
  | Err e =>
    have hinj := Result.ok_injective hdi
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  | Ok same =>
    cases same with
    | true =>
      simp only [↓reduceIte] at hdi
      have hinj := Result.ok_injective hdi
      simp only [Prod.mk.injEq] at hinj
      exact Or.inl ⟨hrid, hinj.2.symm⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdi
      right
      refine ⟨hrid, ?_⟩
      cases d with
      | Axiom sig uns =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok decl => exact ⟨decl, hr1, hdi⟩
      | Definition sig val hints safety =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          cases safety <;>
          · simp only [bind_ok] at hdi
            obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
            cases r2 with
            | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
            | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Theorem sig val =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
          cases r2 with
          | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
          | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Opaque sig val uns =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
          cases r2 with
          | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
          | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Inductive block =>
        obtain ⟨⟨res1, inp1⟩, hadd, hfp⟩ := bind_eq_ok hdi
        obtain ⟨rfl, _⟩ := finish_package_ok hfp
        exact ⟨inp1, hadd, hfp⟩
      | Quotient sig kind =>
        obtain ⟨kindStr, hks, hdi⟩ := bind_eq_ok hdi
        obtain ⟨s, hs, hdi⟩ := bind_eq_ok hdi
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok decl =>
          obtain ⟨⟨res1, inp1⟩, hqd, hfp⟩ := bind_eq_ok hdi
          obtain ⟨rfl, _⟩ := finish_package_ok hfp
          exact ⟨kindStr, s, decl, inp1, hks, hs, hr1, hqd, hfp⟩
      | MutualDefinitions defs safety => exact hdi

/-- **Entry-Point Quotient Declaration Soundness:** composes `declare_ok_dispatch` (`.Quotient`
non-redeclaration branch) + `quotient_declare_sound` + `finish_package_ok`, exporting full
physical invariants (`EnvOK`, `StoreOK`, `LevelArenaWF`, `InstOK`, `∀ W', StoreInv W' Ghost.init
inp'.checks inp'.env`) together with `quotient_declare_sound`'s verified quotient specification
(directly composable with `quot_decl_step_type_sound` / `quot_decl_step_member_sound`). -/
theorem quotient_declare_entry_sound {inp inp' : parse.Input}
    {sig : declaration.Signature} {kind : declaration.QuotientKind}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows)
    (hNoMod' : ∀ inp1, declaration.Input.declare_inner inp (.Quotient sig kind) = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed)
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Quotient sig kind) = Result.ok (.Ok false))
    (hStrOk : ∀ (kindStr : Str) (s : String), declaration.QuotientKind.as_str kind = Result.ok kindStr →
      core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str kindStr = Result.ok s →
      ∃ x, StdModel.strOfString s = Result.ok x)
    (hDeclKind : ∀ (s : String) (decl : env.Decl),
      declaration.Signature.into_decl sig inp (.Quot s) false false = Result.ok (.Ok decl) →
      decl.kind = .Quot s)
    (h : declaration.Input.declare inp (.Quotient sig kind) = Result.ok (.Ok (), inp')) :
    ∃ (kindStr : Str) (s : String) (decl : env.Decl) (inp1 : parse.Input)
      (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      declaration.QuotientKind.as_str kind = Result.ok kindStr ∧
      declaration.Signature.into_decl sig inp (.Quot s) false false = Result.ok (.Ok decl) ∧
      quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp') ∧
      env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
      env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3) ∧
      ((kindStr = toStr "type" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot")) ∨
       (kindStr = toStr "ctor" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.mk")) ∨
       (kindStr = toStr "lift" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.lift")) ∨
       (kindStr = toStr "ind" ∧ arenaCell inp.env.names decl.name.val = some (toStr "Quot.ind"))) ∧
      decl.params.val.length = (if kindStr = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = decl.params.val[0]?.map level_ast.Univ.Param ∧
      (kindStr = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = decl.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (arenaCell inp.t.scope.nodes) decl.ty (quotSigRaw kindStr quot mk eq u v) ∧
      (kindStr ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kindStr = toStr "lift" ∨ kindStr = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (arenaCell inp.t.scope.nodes) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      decl.unsafe_ = false ∧ decl.«partial» = false ∧
      rows decl.name = none ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) ∧
      inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧
      DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
      EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
      ck6.en.env = e3 ∧ ck6.en.context = synthetic.Context.LIVE ∧
      StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
      NodeOverlayOK ck6.en ∧ MetaOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
      ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes ∧ ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
      inp'.t = inp1.t ∧ inp'.env = inp1.env ∧
      (∀ W', StoreInv W' Ghost.init inp'.checks inp'.env) ∧
      (∀ (W : World) (G : Ghost),
        StoreInv W G inp.checks e3 → PinD2StringFallback W → WorldMatches W ck6.en →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows decl.name (some decl)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∃ τ u', ∃ Δ0 : Ctx, (∀ i, Δ0.locals i = none) ∧ Δ0.depth = 0 ∧ Δ0.params = decl.params.val ∧
          Δ0.unsafe_ = false ∧ Δ0.partial_ = false ∧
          Derives W Δ0 (.infer .full CEnv.empty decl.ty τ) ∧ Derives W Δ0 (.whnf τ (.sort u'))) := by
  obtain ⟨_, _, _, hCases⟩ := declare_ok_dispatch hNoMod' h
  rcases hCases with ⟨hid, _⟩ | ⟨_, kindStr, s, decl, inp1, hks, hs, hsig, hqd, hfp⟩
  · rw [hFresh] at hid; cases Result.ok_injective hid
  · obtain ⟨_, htEq, hevEq, _, _, _, _, _, _, _, hstOut⟩ := finish_package_ok hfp
    have hdk := hDeclKind s decl hsig
    obtain ⟨quot, mk, eq, u, v, eA, eB, e3, ck6,
      hQ, hMk, hEq, hName, hPLen, hU, hV, hTy, hDq, hDm, hEqInd,
      huns, hpart, hE1, hnone, hN3, hNM3, hDK3, hNG3, hNK3, hE3, hKn3, hCkEnv, hCkCtx,
      hCkSt, hCkLv, hCkNo, hCkMe, hCkLoc, hExN, hExL, hPost⟩ :=
      quotient_declare_sound hok hlw hinst hE hdk (hStrOk kindStr s hks hs) hqd
    refine ⟨kindStr, s, decl, inp1, quot, mk, eq, u, v, eA, eB, e3, ck6,
      hks, hsig, hqd, hfp, hQ, hMk, hEq, hName, hPLen, hU, hV, hTy, hDq, hDm, hEqInd,
      huns, hpart, hnone, ?_, ?_, ?_, hDK3, hNG3, hNK3, hE3, hKn3, hCkEnv, hCkCtx,
      hCkSt, hCkLv, hCkNo, hCkMe, hCkLoc, hExN, hExL, htEq, hevEq, hstOut, ?_⟩
    · rw [hevEq]; exact hE1
    · rw [hevEq]; exact hN3
    · rw [hevEq]; exact hNM3
    · intro W G hstW hpinW hwmW
      rw [htEq, hevEq]
      exact hPost W G hstW hpinW hwmW

/-- **Entry-Point Non-Nested Inductive Declaration Soundness:** composes `declare_ok_dispatch`
(`.Inductive` non-redeclaration branch) with `finish_package_ok`, forwarding directly to
`inductive.add_typed` (whose full physical + Metalean soundness is proved by
`inductive_add_typed_metalean_sound`) and resetting `inp'.checks` with fresh `StoreInv`. -/
theorem inductive_declare_entry_sound {inp inp' : parse.Input}
    {block : declaration.InductiveBlock}
    (hNoMod' : ∀ inp1, declaration.Input.declare_inner inp (.Inductive block) = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed)
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Inductive block) = Result.ok (.Ok false))
    (h : declaration.Input.declare inp (.Inductive block) = Result.ok (.Ok (), inp')) :
    ∃ inp1 : parse.Input,
      inductive.add_typed inp block = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp') ∧
      inp'.t = inp1.t ∧
      inp'.env = inp1.env ∧
      inp'.jobs = inp1.jobs ∧
      inp'.pending = inp1.pending ∧
      inp'.pending_batch = inp1.pending_batch ∧
      inp'.stores = inp1.stores ∧
      inp'.views = inp1.views ∧
      inp'.transaction = inp1.transaction ∧
      inp'.transaction_failed = false ∧
      (∀ W', StoreInv W' Ghost.init inp'.checks inp'.env) := by
  obtain ⟨_, htfOut, _, hCases⟩ := declare_ok_dispatch hNoMod' h
  rcases hCases with ⟨hid, _⟩ | ⟨_, inp1, hadd, hfp⟩
  · rw [hFresh] at hid; cases Result.ok_injective hid
  · obtain ⟨_, htEq, hevEq, hjb, hpd, hpb, hst, hvw, htr, _, hstOut⟩ := finish_package_ok hfp
    exact ⟨inp1, hadd, hfp, htEq, hevEq, hjb, hpd, hpb, hst, hvw, htr, htfOut, hstOut⟩

/-! ### 4. Arena Freeze / Fork / Rewind, Snapshot Framing, and `submit_jobs` / `submit` / `flush` -/

/-- `storage.Base.append` preserves `flat = none`, `len = values.length`, appends `tail` to
`values`, and clears `tail` to `[]` (delegates directly to `Leap.Refinement.Terms.storage_base_append_spec`). -/
theorem storage_base_append_ok {α : Type} {b b' : storage.Base α} {tail tail' : alloc.vec.Vec α}
    (hF : b.flat = none) (hL : b.len.val = b.values.val.length)
    (h : storage.Base.append b tail = Result.ok (b', tail')) :
    b'.flat = none ∧ b'.len.val = b'.values.val.length ∧
    b'.values.val = b.values.val ++ tail.val ∧ tail'.val = [] := by
  obtain ⟨hF', hLen', hVal', hTail'⟩ := storage_base_append_spec hF hL h
  exact ⟨hF', by rw [hLen', hVal', hL, List.length_append], hVal', hTail'⟩

/-- `verified_arena.Arena.freeze` preserves `InMemoryArenaWF`, `arenaLen`, and every `arenaCell`,
and leaves `tail.val = []` (delegates directly to `Leap.Refinement.Terms.arena_freeze_spec` under
the standard `Arc.get_mut` contract). -/
theorem arena_freeze_ok {α : Type} {a a' : verified_arena.Arena α}
    (hwf : InMemoryArenaWF a)
    (hArcGetMut : ∀ (x : storage.Base α) (o : Option (storage.Base α)) (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (h : verified_arena.Arena.freeze a = Result.ok (true, a')) :
    InMemoryArenaWF a' ∧ arenaLen a' = arenaLen a ∧
    (∀ k, arenaCell a' k = arenaCell a k) ∧ a'.tail.val = [] := by
  obtain ⟨hwf', hlen', htail', hcell'⟩ := arena_freeze_spec hwf hArcGetMut h
  exact ⟨hwf', hlen', hcell', htail' rfl⟩

/-- `verified_arena.Arena.fork_leased` preserves `InMemoryArenaWF`, `arenaLen`, and every
`arenaCell` identically on BOTH the forked child and the updated parent, with `child.private = true`,
`child.tail.val = []`, and `child.base = a.base`. -/
theorem arena_fork_leased_ok {α : Type} {a child parent' : verified_arena.Arena α}
    {lease : verified_arena.ArenaLease}
    (hwf : InMemoryArenaWF a)
    (h : verified_arena.Arena.fork_leased a = Result.ok ((child, lease), parent')) :
    InMemoryArenaWF child ∧ InMemoryArenaWF parent' ∧
    arenaLen child = arenaLen a ∧ arenaLen parent' = arenaLen a ∧
    (∀ k, arenaCell child k = arenaCell a k) ∧
    (∀ k, arenaCell parent' k = arenaCell a k) ∧
    child.private = true ∧ child.tail.val = [] ∧ child.base = a.base ∧
    parent'.base = a.base ∧ parent'.tail = a.tail := by
  unfold verified_arena.Arena.fork_leased at h
  obtain ⟨bEmp, hbEmp, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.is_empty at hbEmp
  cases Result.ok_injective hbEmp
  obtain ⟨uM1, hM1, h⟩ := bind_eq_ok h
  cases uM1
  have hTailNil : a.tail.val = [] :=
    List.eq_nil_of_length_eq_zero (by simpa using massert_ok hM1)
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨le', _, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  have hlenC : arenaLen { base := a.base, tail := alloc.vec.Vec.new α, «private» := true, leases := 0#usize } = arenaLen a := by
    simp [arenaLen, hTailNil, alloc.vec.Vec.new]
  have hwfC : InMemoryArenaWF { base := a.base, tail := alloc.vec.Vec.new α, «private» := true, leases := 0#usize } :=
    ⟨hwf.unpacked, hwf.baseLen, by rw [hlenC]; exact hwf.bounded⟩
  have hwfP : InMemoryArenaWF { a with leases := le' } :=
    ⟨hwf.unpacked, hwf.baseLen, hwf.bounded⟩
  refine ⟨hwfC, hwfP, hlenC, rfl, ?_, fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro k
    rw [arenaCell_eq_append hwfC, arenaCell_eq_append hwf]
    simp [hTailNil, alloc.vec.Vec.new]

/-- `verified_arena.Arena.retire` preserves `base`, `tail`, `InMemoryArenaWF`, `arenaLen`, and
every `arenaCell`. -/
theorem arena_retire_ok {α : Type} {a a' : verified_arena.Arena α}
    {lease : verified_arena.ArenaLease}
    (h : verified_arena.Arena.retire a lease = Result.ok a') :
    a'.base = a.base ∧ a'.tail = a.tail ∧
    arenaLen a' = arenaLen a ∧ (∀ k, arenaCell a' k = arenaCell a k) := by
  unfold verified_arena.Arena.retire at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- Truncating a private arena (`a.private = true`) back to `n = base.len` resets `tail` to `[]`
while keeping `base` and `private = true` unchanged. -/
theorem arena_truncate_private_at_base {α : Type} {a a' : verified_arena.Arena α} {n : Usize}
    (hpriv : a.private = true) (hn : n.val = (alloc.sync.Arc.deref a.base).len.val)
    (h : verified_arena.Arena.truncate a n = Result.ok (true, a')) :
    a'.base = a.base ∧ a'.tail.val = [] ∧ a'.private = true := by
  unfold verified_arena.Arena.truncate at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold storage.Base.impl.len at hi
  cases Result.ok_injective hi
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    unfold storage.Base.impl.len at hi1
    cases Result.ok_injective hi1
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2Zero : i2.val = 0 := by
      have hsub := (usize_sub_eq_ok hi2).2
      simp only [alloc.sync.Arc.deref] at hn
      omega
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, rfl⟩ := hinj
    unfold alloc.vec.Vec.truncate at hv
    cases Result.ok_injective hv
    refine ⟨rfl, ?_, hpriv⟩
    simp only [alloc.vec.Vec.from_val, hi2Zero, List.take_zero]
  · rename_i hlt
    simp only [alloc.sync.Arc.deref] at hn
    exact (hlt (by simp only [GE.ge, UScalar.le_equiv]; omega)).elim

/-- Draining a private arena (`a.private = true`) from `n = base.len` resets `tail` to `[]`
while keeping `base` and `private = true` unchanged. -/
theorem arena_drain_from_private_at_base {α : Type} {a a' : verified_arena.Arena α} {n : Usize}
    {rem : alloc.vec.Vec α}
    (hpriv : a.private = true) (hn : n.val = (alloc.sync.Arc.deref a.base).len.val)
    (h : verified_arena.Arena.drain_from a n = Result.ok (some rem, a')) :
    a'.base = a.base ∧ a'.tail.val = [] ∧ a'.private = true := by
  unfold verified_arena.Arena.drain_from at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  unfold storage.Base.impl.len at hi
  cases Result.ok_injective hi
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    unfold storage.Base.impl.len at hi1
    cases Result.ok_injective hi1
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2Zero : i2.val = 0 := by
      have hsub := (usize_sub_eq_ok hi2).2
      simp only [alloc.sync.Arc.deref] at hn
      omega
    obtain ⟨⟨v, v1⟩, hsp, h⟩ := bind_eq_ok h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, rfl⟩ := hinj
    unfold alloc.vec.Vec.split_off at hsp
    split at hsp
    · have hinj2 := Result.ok_injective hsp
      simp only [Prod.mk.injEq] at hinj2
      obtain ⟨_, rfl⟩ := hinj2
      refine ⟨rfl, ?_, hpriv⟩
      simp only [alloc.vec.Vec.from_val, hi2Zero, List.take_zero]
    · simp at hsp
  · rename_i hlt
    simp only [alloc.sync.Arc.deref] at hn
    exact (hlt (by simp only [GE.ge, UScalar.le_equiv]; omega)).elim

private theorem cache_fork_lookup {c c' : verified_cache.Cache}
    (h : verified_cache.Cache.fork c = Result.ok c') :
    ∀ k, c'.data.contents.lookup k = c.data.contents.lookup k := by
  unfold verified_cache.Cache.fork at h
  obtain ⟨hm, hcl, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨m', hm', _, hlu⟩ := hashMap_clone_spec
    core.clone.CloneU128 core.clone.CloneU32
    rustc_hash.FxBuildHasher.Insts.CoreCloneClone
    core.clone.CloneGlobal
    (fun _ => rfl) (fun _ => rfl) c.data
  rw [hcl] at hm'
  cases Result.ok_injective hm'
  exact hlu

private theorem cache_has_congr_lookup {c c' : verified_cache.Cache}
    (hlu : ∀ k, c'.data.contents.lookup k = c.data.contents.lookup k)
    {a b d r : U32} : CacheHas c' a b d r ↔ CacheHas c a b d r := by
  constructor
  · rintro ⟨k, hk, hl⟩; exact ⟨k, hk, by rw [← hlu k]; exact hl⟩
  · rintro ⟨k, hk, hl⟩; exact ⟨k, hk, by rw [hlu k]; exact hl⟩

/-- `term.Terms.freeze` preserves `StoreOK`, `LevelArenaWF`, `InstOK`, every node/meta/level cell,
and leaves `nodes`/`meta`/`levels` with empty `tail`. -/
theorem terms_freeze_ok {t t' : term.Terms}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (h : term.Terms.freeze t = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    (∀ k, arenaCell t'.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell t'.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell t'.u.levels k = arenaCell t.u.levels k) ∧
    arenaLen t'.scope.nodes = arenaLen t.scope.nodes ∧
    arenaLen t'.u.levels = arenaLen t.u.levels ∧
    t'.scope.nodes.tail.val = [] ∧ t'.scope.«meta».tail.val = [] ∧ t'.u.levels.tail.val = [] := by
  unfold term.Terms.freeze at h
  obtain ⟨⟨b, s⟩, hsf, h⟩ := bind_eq_ok h
  obtain ⟨uMb, hmb, h⟩ := bind_eq_ok h
  cases uMb
  have hbTrue : b = true := massert_ok hmb
  rw [hbTrue] at hsf
  obtain ⟨u, huf, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.freeze at hsf
  obtain ⟨⟨bn, an⟩, han, hsf⟩ := bind_eq_ok hsf
  cases bn with
  | false => cases (Prod.mk.inj (Result.ok_injective hsf)).1
  | true =>
    obtain ⟨⟨bm, am⟩, ham, hsf⟩ := bind_eq_ok hsf
    cases bm with
    | false => cases (Prod.mk.inj (Result.ok_injective hsf)).1
    | true =>
      obtain ⟨⟨bh, ih⟩, _, hsf⟩ := bind_eq_ok hsf
      cases bh with
      | false => cases (Prod.mk.inj (Result.ok_injective hsf)).1
      | true =>
        obtain ⟨⟨bp, ip⟩, _, hsf⟩ := bind_eq_ok hsf
        have hinjS := Result.ok_injective hsf
        simp only [Prod.mk.injEq] at hinjS
        obtain ⟨rfl, rfl⟩ := hinjS
        unfold term.Universes.freeze at huf
        obtain ⟨⟨bl, al⟩, hal, huf⟩ := bind_eq_ok huf
        obtain ⟨uMbl, hmbl, huf⟩ := bind_eq_ok huf
        cases uMbl
        have hblTrue : bl = true := massert_ok hmbl
        rw [hblTrue] at hal
        obtain ⟨⟨bm2, im2⟩, _, huf⟩ := bind_eq_ok huf
        obtain ⟨_, _, huf⟩ := bind_eq_ok huf
        cases Result.ok_injective huf
        obtain ⟨hwn', hln', hcn', htn'⟩ := arena_freeze_ok hok.terms.nodesWF hArcGetMut han
        obtain ⟨hwm', hlm', hcm', htm'⟩ := arena_freeze_ok hok.terms.metasWF hArcGetMut ham
        obtain ⟨hwl', hll', hcl', htl'⟩ := arena_freeze_ok hlw.mem hArcGetMut hal
        have hxN : ArenaExtends t.scope.nodes an := fun k v hv => by rw [hcn']; exact hv
        have hxL : ArenaExtends t.u.levels al := fun k v hv => by rw [hcl']; exact hv
        have hlw' : LevelArenaWF al := levelArenaWF_of_cells_eq hlw hwl' hcl'
        have hok' : StoreOK al { t.scope with nodes := an, «meta» := am, hints := { t.scope.hints with heads := ih, previous := ip } } :=
          { terms := arenasOK_of_cells_eq hok.terms hwl' hwn' hwm' hll' hln' hlm' hcl' hcn' hcm'
            freeNames :=
              ⟨fun v idx hc => by rw [hcn']; exact hok.freeNames.sound v idx hc,
               fun e v hc => by rw [hcn'] at hc; exact hok.freeNames.complete e v hc⟩
            abstracts := fun e tg d r hc => by
              obtain ⟨v, raw, ht0, he0, hr0⟩ := hok.abstracts e tg d r hc
              exact ⟨v, raw, by rw [hcn']; exact ht0, he0.mono hxN, hr0.mono hxN⟩
            substs := hok.substs.mono hxN rfl
            blocks := hok.blocks.mono hxN rfl rfl
            values := fun h hmem => let ⟨r, hr⟩ := hok.values h hmem; ⟨r, hr.mono hxN⟩ }
        have hinst' : InstOK { t with scope := { t.scope with nodes := an, «meta» := am, hints := { t.scope.hints with heads := ih, previous := ip } }, u := { levels := al, map := im2 } } := by
          obtain ⟨vals, hv, hc⟩ := hinst
          exact ⟨vals, hv.imp (fun _ _ h => h.mono hxL), hc.mono hxN hxL⟩
        exact ⟨hok', hlw', hinst', hcn', hcm', hcl', hln', hll', htn', htm', htl'⟩

/-- `term.Terms.fork_leased` produces a private worker `Terms` with identical `nodes`/`meta`/`levels`
arenas, empty `tail`s, `StoreOK`, `LevelArenaWF`, and `InstOK`, while leaving the parent's
`StoreOK`, `LevelArenaWF`, `InstOK`, and every cell unchanged. -/
theorem terms_fork_leased_ok {t child parent' : term.Terms} {lease : term.TermsLease}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : term.Terms.fork_leased t = Result.ok ((child, lease), parent')) :
    StoreOK child.u.levels child.scope ∧ LevelArenaWF child.u.levels ∧ InstOK child ∧
    StoreOK parent'.u.levels parent'.scope ∧ LevelArenaWF parent'.u.levels ∧ InstOK parent' ∧
    (∀ k, arenaCell child.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell child.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell child.u.levels k = arenaCell t.u.levels k) ∧
    (∀ k, arenaCell parent'.scope.nodes k = arenaCell t.scope.nodes k) ∧
    (∀ k, arenaCell parent'.scope.«meta» k = arenaCell t.scope.«meta» k) ∧
    (∀ k, arenaCell parent'.u.levels k = arenaCell t.u.levels k) ∧
    child.scope.nodes.private = true ∧ child.scope.«meta».private = true ∧ child.u.levels.private = true ∧
    child.scope.nodes.tail.val = [] ∧ child.scope.«meta».tail.val = [] ∧ child.u.levels.tail.val = [] ∧
    arenaLen child.scope.nodes = arenaLen t.scope.nodes ∧
    arenaLen child.u.levels = arenaLen t.u.levels := by
  unfold term.Terms.fork_leased at h
  obtain ⟨⟨⟨sc, sl⟩, s'⟩, hsf, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨uc, ⟨ll, ml⟩⟩, u'⟩, huf, h⟩ := bind_eq_ok h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  unfold scope_backend.Storage.fork_leased at hsf
  obtain ⟨⟨⟨nc, _⟩, np⟩, hnf, hsf⟩ := bind_eq_ok hsf
  obtain ⟨⟨⟨mc, _⟩, mp⟩, hmf, hsf⟩ := bind_eq_ok hsf
  obtain ⟨⟨⟨hc, _⟩, hp⟩, _, hsf⟩ := bind_eq_ok hsf
  obtain ⟨fnC, hfnC, hsf⟩ := bind_eq_ok hsf
  obtain ⟨c1, hc1, hsf⟩ := bind_eq_ok hsf
  obtain ⟨blen, _, hsf⟩ := bind_eq_ok hsf
  have hinjS := Result.ok_injective hsf
  simp only [Prod.mk.injEq] at hinjS
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinjS
  unfold term.Universes.fork_leased at huf
  obtain ⟨⟨⟨lc, _⟩, lp⟩, hlf, huf⟩ := bind_eq_ok huf
  obtain ⟨⟨⟨mlc, _⟩, mlp⟩, _, huf⟩ := bind_eq_ok huf
  have hinjU := Result.ok_injective huf
  simp only [Prod.mk.injEq] at hinjU
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinjU
  obtain ⟨hwnc, hwnp, hlnc, hlnp, hcnc, hcnp, hpnc, htnc, _, _, _⟩ := arena_fork_leased_ok hok.terms.nodesWF hnf
  obtain ⟨hwmc, hwmp, hlmc, hlmp, hcmc, hcmp, hpmc, htmc, _, _, _⟩ := arena_fork_leased_ok hok.terms.metasWF hmf
  obtain ⟨hwlc, hwlp, hllc, hllp, hclc, hclp, hplc, htlc, _, _, _⟩ := arena_fork_leased_ok hlw.mem hlf
  have hfnLu := cache_fork_lookup hfnC
  have hc1E := cache_default_empty hc1
  have hhmE : hm.contents.entries = [] := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    rfl
  have hxNp : ArenaExtends t.scope.nodes np := fun k v hv => by rw [hcnp]; exact hv
  have hxLp : ArenaExtends t.u.levels lp := fun k v hv => by rw [hclp]; exact hv
  have hlwC : LevelArenaWF lc := levelArenaWF_of_cells_eq hlw hwlc hclc
  have hlwP : LevelArenaWF lp := levelArenaWF_of_cells_eq hlw hwlp hclp
  let scC : scope_backend.Storage :=
    { nodes := nc, «meta» := mc, hints := hc, free_names := fnC,
      subst_cache := c1, abstract_cache := c1, block_cache := c1,
      values := alloc.vec.Vec.new U32, base_len := blen }
  have hokC : StoreOK lc scC :=
    { terms := arenasOK_of_cells_eq hok.terms hwlc hwnc hwmc hllc hlnc hlmc hclc hcnc hcmc
      freeNames :=
        ⟨fun v idx hch => by rw [hcnc]; exact hok.freeNames.sound v idx ((cache_has_congr_lookup hfnLu).mp hch),
         fun e v hch => by rw [hcnc] at hch; exact (cache_has_congr_lookup hfnLu).mpr (hok.freeNames.complete e v hch)⟩
      abstracts := fun _ _ _ _ hch => (cache_has_of_empty hc1E hch).elim
      substs := fun _ _ _ _ hch => (cache_has_of_empty hc1E hch).elim
      blocks := fun _ _ _ hch => (cache_has_of_empty hc1E hch).elim
      values := fun _ hmem => by cases hmem }
  have hokP : StoreOK lp { t.scope with nodes := np, «meta» := mp, hints := hp } :=
    { terms := arenasOK_of_cells_eq hok.terms hwlp hwnp hwmp hllp hlnp hlmp hclp hcnp hcmp
      freeNames :=
        ⟨fun v idx hch => by rw [hcnp]; exact hok.freeNames.sound v idx hch,
         fun e v hch => by rw [hcnp] at hch; exact hok.freeNames.complete e v hch⟩
      abstracts := fun e tg d r hch => by
        obtain ⟨v, raw, ht0, he0, hr0⟩ := hok.abstracts e tg d r hch
        exact ⟨v, raw, by rw [hcnp]; exact ht0, he0.mono hxNp, hr0.mono hxNp⟩
      substs := hok.substs.mono hxNp rfl
      blocks := hok.blocks.mono hxNp rfl rfl
      values := fun h hmem => let ⟨r, hr⟩ := hok.values h hmem; ⟨r, hr.mono hxNp⟩ }
  let tC : term.Terms :=
    { scope := scC, u := { levels := lc, map := mlc }, instantiated := hm,
      instance_params := alloc.vec.Vec.new U32, instance_levels := alloc.vec.Vec.new U32 }
  have hinstC : InstOK tC := by
    refine ⟨[], .nil, fun e r hl => ?_⟩
    simp [tC, KernelModel.FiniteMap.lookup, hhmE] at hl
  let tP : term.Terms := { t with
    scope := { t.scope with nodes := np, «meta» := mp, hints := hp },
    u := { levels := lp, map := mlp } }
  have hinstP : InstOK tP := by
    obtain ⟨vals, hv, hc⟩ := hinst
    exact ⟨vals, hv.imp (fun _ _ h => h.mono hxLp), hc.mono hxNp hxLp⟩
  exact ⟨hokC, hlwC, hinstC, hokP, hlwP, hinstP, hcnc, hcmc, hclc, hcnp, hcmp, hclp,
    hpnc, hpmc, hplc, htnc, htmc, htlc, hlnc, hllc⟩

/-- Rewinding a private worker `Terms` back to its initial checkpoint `base` restores the exact
initial `nodes`/`meta`/`levels` cells and preserves `StoreOK`, `LevelArenaWF`, `InstOK`,
`private = true`, `tail = []`, and `meta.free = 0`. -/
theorem terms_rewind_private_at_base {t0 tVal t' : term.Terms} {base : Usize × Usize}
    (hok0 : StoreOK t0.u.levels t0.scope) (hlw0 : LevelArenaWF t0.u.levels)
    (htail0 : t0.scope.nodes.tail.val = [] ∧ t0.scope.«meta».tail.val = [] ∧ t0.u.levels.tail.val = [])
    (hckpt : term.Terms.checkpoint t0 = Result.ok base)
    (hSameBase : tVal.scope.nodes.base = t0.scope.nodes.base ∧
      tVal.scope.«meta».base = t0.scope.«meta».base ∧
      tVal.u.levels.base = t0.u.levels.base ∧
      tVal.scope.nodes.private = true ∧ tVal.scope.«meta».private = true ∧ tVal.u.levels.private = true)
    (hokVal : StoreOK tVal.u.levels tVal.scope)
    (hrew : term.Terms.rewind tVal base = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    t'.scope.nodes.base = t0.scope.nodes.base ∧
    t'.scope.«meta».base = t0.scope.«meta».base ∧
    t'.u.levels.base = t0.u.levels.base ∧
    t'.scope.nodes.private = true ∧ t'.scope.«meta».private = true ∧ t'.u.levels.private = true ∧
    t'.scope.nodes.tail.val = [] ∧ t'.scope.«meta».tail.val = [] ∧ t'.u.levels.tail.val = [] ∧
    (∀ k, arenaCell t'.scope.nodes k = arenaCell t0.scope.nodes k) ∧
    (∀ k, arenaCell t'.scope.«meta» k = arenaCell t0.scope.«meta» k) ∧
    (∀ k, arenaCell t'.u.levels k = arenaCell t0.u.levels k) := by
  have hBaseEq : base.1.val = (alloc.sync.Arc.deref t0.scope.nodes.base).len.val ∧
      base.2.val = (alloc.sync.Arc.deref t0.u.levels.base).len.val := by
    unfold term.Terms.checkpoint term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hckpt
    simp only [bind_ok] at hckpt
    obtain ⟨i1, hi1, hckpt⟩ := bind_eq_ok hckpt
    obtain ⟨i2, hi2, hckpt⟩ := bind_eq_ok hckpt
    cases Result.ok_injective hckpt
    have h1 := arena_len_spec hi1
    have h2 := arena_len_spec hi2
    simp only [arenaLen, htail0.1, htail0.2.2, List.length_nil, Nat.add_zero] at h1 h2
    simp only [alloc.sync.Arc.deref]
    exact ⟨h1, h2⟩
  have hMetaBaseLen : (alloc.sync.Arc.deref t0.scope.«meta».base).len.val =
      (alloc.sync.Arc.deref t0.scope.nodes.base).len.val := by
    have hlen := hok0.terms.len
    simp only [arenaLen, htail0.1, htail0.2.1, List.length_nil, Nat.add_zero] at hlen
    simp only [alloc.sync.Arc.deref]
    exact hlen
  unfold term.Terms.rewind at hrew
  obtain ⟨hm', hhm', hrew⟩ := bind_eq_ok hrew
  obtain ⟨vp', hvp', hrew⟩ := bind_eq_ok hrew
  obtain ⟨vl', hvl', hrew⟩ := bind_eq_ok hrew
  obtain ⟨⟨bs, s'⟩, hsr, hrew⟩ := bind_eq_ok hrew
  obtain ⟨uMbs, hmbs, hrew⟩ := bind_eq_ok hrew
  cases uMbs
  have hbsTrue : bs = true := massert_ok hmbs
  rw [hbsTrue] at hsr
  obtain ⟨u', hur, hrew⟩ := bind_eq_ok hrew
  cases Result.ok_injective hrew
  have hhmE : hm'.contents.entries = [] := by
    unfold std.collections.hash.map.HashMap.clear at hhm'
    cases Result.ok_injective hhm'; rfl
  have hvpE : vp'.val = [] := by
    unfold alloc.vec.Vec.clear at hvp'; cases Result.ok_injective hvp'; rfl
  have hvlE : vl'.val = [] := by
    unfold alloc.vec.Vec.clear at hvl'; cases Result.ok_injective hvl'; rfl
  -- Extract level rewind:
  unfold term.Universes.rewind at hur
  obtain ⟨⟨bu, al', im'⟩, hvr, hur⟩ := bind_eq_ok hur
  obtain ⟨uMbu, hmbu, hur⟩ := bind_eq_ok hur
  cases uMbu
  have hbuTrue : bu = true := massert_ok hmbu
  rw [hbuTrue] at hvr
  cases Result.ok_injective hur
  unfold verified_level_store.rewind at hvr
  obtain ⟨⟨orem, al1⟩, hdrL, hvr⟩ := bind_eq_ok hvr
  cases orem with
  | none => cases (Prod.mk.inj (Result.ok_injective hvr)).1
  | some remL =>
    obtain ⟨_, _, hvr⟩ := bind_eq_ok hvr
    have hinjL := Result.ok_injective hvr
    simp only [Prod.mk.injEq] at hinjL
    obtain ⟨_, rfl, _⟩ := hinjL
    obtain ⟨hLb, hLt, hLp⟩ := arena_drain_from_private_at_base hSameBase.2.2.2.2.2
      (by rw [hSameBase.2.2.1]; exact hBaseEq.2) hdrL
    -- Extract storage rewind (both branches preserve exact nodes/meta/caches):
    have hStoragePost :
        s'.nodes.base = t0.scope.nodes.base ∧ s'.nodes.tail.val = [] ∧ s'.nodes.private = true ∧
        s'.«meta».base = t0.scope.«meta».base ∧ s'.«meta».tail.val = [] ∧ s'.«meta».private = true ∧
        s'.subst_cache.data.contents.entries = [] ∧
        s'.abstract_cache.data.contents.entries = [] ∧
        s'.block_cache.data.contents.entries = [] ∧
        s'.values.val = [] ∧
        verified_cache.Cache.retain_below tVal.scope.free_names base.1 = Result.ok s'.free_names := by
      have hRewLoopFrame : ∀ (rem : alloc.vec.Vec expr_ast.Node) (st st' : scope_backend.Storage) (len : Usize),
          scope_backend.Storage.rewind_loop rem st len = Result.ok (Sum.inl st') →
          st'.nodes = st.nodes ∧ st'.«meta» = st.«meta» ∧ st'.free_names = st.free_names ∧
          st'.subst_cache = st.subst_cache ∧ st'.abstract_cache = st.abstract_cache ∧
          st'.block_cache = st.block_cache ∧ st'.values = st.values := by
        intro rem st st' len hrl
        induction rem using WellFounded.induction (r := fun a b : alloc.vec.Vec expr_ast.Node => a.val.length < b.val.length)
          (InvImage.wf (fun x : alloc.vec.Vec expr_ast.Node => x.val.length) Nat.lt_wfRel.wf) generalizing st with
        | h rem ih =>
          unfold scope_backend.Storage.rewind_loop at hrl
          obtain ⟨⟨o, rem1⟩, hpop, hrl⟩ := bind_eq_ok hrl
          cases o with
          | none =>
            have := Sum.inl.inj (Result.ok_injective hrl)
            subst this; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | some nd =>
            have hlt : rem1.val.length < rem.val.length := by
              unfold alloc.vec.Vec.pop at hpop
              cases hrv : rem.val using List.reverseRecOn with
              | nil => simp [hrv] at hpop
              | append_singleton xs x =>
                simp [hrv] at hpop
                rw [← hpop.2]; simp
            obtain ⟨_, _, hrl⟩ := bind_eq_ok hrl
            obtain ⟨_, _, hrl⟩ := bind_eq_ok hrl
            simp only [lift, bind_ok] at hrl
            obtain ⟨⟨b0, th0⟩, _, hrl⟩ := bind_eq_ok hrl
            cases b0 with
            | true => exact ih rem1 hlt { st with hints := th0 } hrl
            | false => cases Result.ok_injective hrl
      unfold scope_backend.Storage.rewind at hsr
      obtain ⟨c0, hc0, hsr⟩ := bind_eq_ok hsr
      obtain ⟨c1, hc1, hsr⟩ := bind_eq_ok hsr
      obtain ⟨c2, hc2, hsr⟩ := bind_eq_ok hsr
      obtain ⟨v0, hv0, hsr⟩ := bind_eq_ok hsr
      have hv0E : v0.val = [] := by unfold alloc.vec.Vec.clear at hv0; cases Result.ok_injective hv0; rfl
      have hc0E := cache_release_empty hc0
      have hc1E := cache_release_empty hc1
      have hc2E := cache_release_empty hc2
      obtain ⟨sum0, hsum0, hsr⟩ := bind_eq_ok hsr
      cases sum0 with
      | inr p =>
        have hinjS := Result.ok_injective hsr
        cases hinjS
        split at hsum0
        · split at hsum0
          · obtain ⟨⟨bn, an⟩, htn, hsum0⟩ := bind_eq_ok hsum0
            cases bn with
            | false => cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))).1
            | true =>
              obtain ⟨⟨bm, am⟩, htm, hsum0⟩ := bind_eq_ok hsum0
              cases bm with
              | false => cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))).1
              | true =>
                obtain ⟨_, _, hsum0⟩ := bind_eq_ok hsum0
                obtain ⟨_, _, hsum0⟩ := bind_eq_ok hsum0
                obtain ⟨c3, hc3, hsum0⟩ := bind_eq_ok hsum0
                have hinjP := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hsum0))
                obtain ⟨_, rfl⟩ := hinjP
                obtain ⟨hNb, hNt, hNp⟩ := arena_truncate_private_at_base hSameBase.2.2.2.1
                  (by rw [hSameBase.1]; exact hBaseEq.1) htn
                obtain ⟨hMb, hMt, hMp⟩ := arena_truncate_private_at_base hSameBase.2.2.2.2.1
                  (by rw [hSameBase.2.1, hMetaBaseLen]; exact hBaseEq.1) htm
                exact ⟨hNb.trans hSameBase.1, hNt, hNp, hMb.trans hSameBase.2.1, hMt, hMp,
                  hc0E, hc1E, hc2E, hv0E, hc3⟩
          · cases Result.ok_injective hsum0
        · cases Result.ok_injective hsum0
      | inl _ =>
        obtain ⟨⟨on, an⟩, hdn, hsr⟩ := bind_eq_ok hsr
        cases on with
        | none => cases (Prod.mk.inj (Result.ok_injective hsr)).1
        | some remN =>
          obtain ⟨⟨bm, am⟩, htm, hsr⟩ := bind_eq_ok hsr
          cases bm with
          | false => cases (Prod.mk.inj (Result.ok_injective hsr)).1
          | true =>
            obtain ⟨c3, hc3, hsr⟩ := bind_eq_ok hsr
            obtain ⟨s1, hs1, hsr⟩ := bind_eq_ok hsr
            cases s1 with
            | inr _ => cases (Prod.mk.inj (Result.ok_injective hsr)).1
            | inl s2 =>
              have hinjS := Prod.mk.inj (Result.ok_injective hsr)
              obtain ⟨_, rfl⟩ := hinjS
              obtain ⟨hFn, hFm, hFfn, hFsc, hFac, hFbc, hFv⟩ := hRewLoopFrame remN _ s2 base.1 hs1
              obtain ⟨hNb, hNt, hNp⟩ := arena_drain_from_private_at_base hSameBase.2.2.2.1
                (by rw [hSameBase.1]; exact hBaseEq.1) hdn
              obtain ⟨hMb, hMt, hMp⟩ := arena_truncate_private_at_base hSameBase.2.2.2.2.1
                (by rw [hSameBase.2.1, hMetaBaseLen]; exact hBaseEq.1) htm
              rw [hFn, hFm, hFfn, hFsc, hFac, hFbc, hFv]
              exact ⟨hNb.trans hSameBase.1, hNt, hNp, hMb.trans hSameBase.2.1, hMt, hMp,
                hc0E, hc1E, hc2E, hv0E, hc3⟩
    obtain ⟨hNb, hNt, hNp, hMb, hMt, hMp, hScE, hAcE, hBcE, hValE, hRet⟩ := hStoragePost
    have hLb0 : al1.base = t0.u.levels.base := hLb.trans hSameBase.2.2.1
    have hln' : arenaLen s'.nodes = arenaLen t0.scope.nodes := by
      simp [arenaLen, hNb, hNt, htail0.1]
    have hlm' : arenaLen s'.«meta» = arenaLen t0.scope.«meta» := by
      simp [arenaLen, hMb, hMt, htail0.2.1]
    have hll' : arenaLen al1 = arenaLen t0.u.levels := by
      simp [arenaLen, hLb0, hLt, htail0.2.2]
    have hwn' : InMemoryArenaWF s'.nodes :=
      ⟨by rw [hNb]; exact hok0.terms.nodesWF.unpacked, by rw [hNb]; exact hok0.terms.nodesWF.baseLen,
       by rw [hln']; exact hok0.terms.nodesWF.bounded⟩
    have hwm' : InMemoryArenaWF s'.«meta» :=
      ⟨by rw [hMb]; exact hok0.terms.metasWF.unpacked, by rw [hMb]; exact hok0.terms.metasWF.baseLen,
       by rw [hlm']; exact hok0.terms.metasWF.bounded⟩
    have hwl' : InMemoryArenaWF al1 :=
      ⟨by rw [hLb0]; exact hlw0.mem.unpacked, by rw [hLb0]; exact hlw0.mem.baseLen,
       by rw [hll']; exact hlw0.mem.bounded⟩
    have hcn' : ∀ k, arenaCell s'.nodes k = arenaCell t0.scope.nodes k := fun k => by
      rw [arenaCell_eq_append hwn', arenaCell_eq_append hok0.terms.nodesWF]
      simp [hNb, hNt, htail0.1]
    have hcm' : ∀ k, arenaCell s'.«meta» k = arenaCell t0.scope.«meta» k := fun k => by
      rw [arenaCell_eq_append hwm', arenaCell_eq_append hok0.terms.metasWF]
      simp [hMb, hMt, htail0.2.1]
    have hcl' : ∀ k, arenaCell al1 k = arenaCell t0.u.levels k := fun k => by
      rw [arenaCell_eq_append hwl', arenaCell_eq_append hlw0.mem]
      simp [hLb0, hLt, htail0.2.2]
    have hlw' : LevelArenaWF al1 := levelArenaWF_of_cells_eq hlw0 hwl' hcl'
    have hFreeNames' : FreeNamesOK s' := by
      obtain ⟨outC, houtEq, houtLu⟩ := cache_retain_below_order_indep tVal.scope.free_names base.1
      rw [hRet] at houtEq
      cases Result.ok_injective houtEq
      have hSameBelow : ∀ k, k < base.1.val → arenaCell tVal.scope.nodes k = arenaCell t0.scope.nodes k := by
        intro k hk
        rw [arenaCell_eq_append hokVal.terms.nodesWF, arenaCell_eq_append hok0.terms.nodesWF]
        rw [hSameBase.1, htail0.1, List.append_nil]
        have hlt : k < (alloc.sync.Arc.deref t0.scope.nodes.base).values.val.length := by
          simp only [alloc.sync.Arc.deref] at hBaseEq ⊢
          rw [← hok0.terms.nodesWF.baseLen, ← hBaseEq.1]; exact hk
        exact List.getElem?_append_left hlt
      constructor
      · intro v idx ⟨k, hk, hl⟩
        rw [houtLu k] at hl
        cases h0 : tVal.scope.free_names.data.contents.lookup k with
        | none => simp only [h0] at hl; cases hl
        | some v0 =>
          simp only [h0] at hl
          split at hl
          · rename_i hlt
            cases Option.some.inj hl
            have hnd := hokVal.freeNames.sound v idx ⟨k, hk, h0⟩
            rw [hSameBelow idx.val hlt] at hnd
            rw [hcn']; exact hnd
          · cases hl
      · intro e v hce
        rw [hcn'] at hce
        have hlt : e.val < base.1.val := by
          have h1 := arenaCell_some_lt hok0.terms.nodesWF hce
          simp only [arenaLen, htail0.1, List.length_nil, Nat.add_zero] at h1
          simp only [alloc.sync.Arc.deref] at hBaseEq
          rw [← hBaseEq.1] at h1
          exact h1
        have hceVal : arenaCell tVal.scope.nodes e.val = some (.Free v) := by
          rw [hSameBelow e.val hlt]; exact hce
        obtain ⟨k, hk, hl⟩ := hokVal.freeNames.complete e v hceVal
        refine ⟨k, hk, ?_⟩
        rw [houtLu k, hl]
        simp [hlt]
    have hok' : StoreOK al1 s' :=
      { terms := arenasOK_of_cells_eq hok0.terms hwl' hwn' hwm' hll' hln' hlm' hcl' hcn' hcm'
        freeNames := hFreeNames'
        abstracts := fun _ _ _ _ hch => (cache_has_of_empty hAcE hch).elim
        substs := fun _ _ _ _ hch => (cache_has_of_empty hScE hch).elim
        blocks := fun _ _ _ hch => (cache_has_of_empty hBcE hch).elim
        values := fun _ hmem => by rw [hValE] at hmem; cases hmem }
    let tOut : term.Terms :=
      { scope := s', u := { levels := al1, map := im' },
        instantiated := hm', instance_params := vp', instance_levels := vl' }
    have hinst' : InstOK tOut := by
      refine ⟨[], by simp [tOut, hvlE], fun e r hl => ?_⟩
      simp [tOut, KernelModel.FiniteMap.lookup, hhmE] at hl
    exact ⟨hok', hlw', hinst', hNb, hMb, hLb0, hNp, hMp, hLp, hNt, hMt, hLt, hcn', hcm', hcl'⟩

/-- **Rust-faithful `snapshot_for_checking` framing (reconciles `O1` directly from `Kernel.Funs`):**
`env.Environment.snapshot_for_checking` preserves `decls`, `name_map`, `names` cells, and
`name_keys` cells on BOTH the snapshot `env1` and the updated parent `ev'`, and leaves
`ev'.checking_cache = ev.checking_cache` and `ev'.name_intern = ev.name_intern` (while setting
`env1.checking_cache = some tables`). -/
theorem snapshot_for_checking_framing {ev ev' : env.Environment}
    {env1 : alloc.sync.Arc env.Environment} {snap : env.SnapshotLease}
    (hNWF : InMemoryArenaWF ev.names) (hKWF : InMemoryArenaWF ev.name_keys)
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (h : env.Environment.snapshot_for_checking ev = Result.ok ((env1, snap), ev')) :
    ev'.decls = ev.decls ∧
    ev'.name_map = ev.name_map ∧
    ev'.name_intern = ev.name_intern ∧
    ev'.checking_cache = ev.checking_cache ∧
    InMemoryArenaWF ev'.names ∧ InMemoryArenaWF ev'.name_keys ∧
    (∀ k, arenaCell ev'.names k = arenaCell ev.names k) ∧
    (∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) ∧
    (alloc.sync.Arc.deref env1).decls = ev.decls ∧
    (alloc.sync.Arc.deref env1).name_map = ev.name_map ∧
    InMemoryArenaWF (alloc.sync.Arc.deref env1).names ∧
    InMemoryArenaWF (alloc.sync.Arc.deref env1).name_keys ∧
    (∀ k, arenaCell (alloc.sync.Arc.deref env1).names k = arenaCell ev.names k) ∧
    (∀ k, arenaCell (alloc.sync.Arc.deref env1).name_keys k = arenaCell ev.name_keys k) := by
  unfold env.Environment.snapshot_for_checking at h
  obtain ⟨⟨b0, a0⟩, ha0, h⟩ := bind_eq_ok h
  obtain ⟨uMb0, hmb0, h⟩ := bind_eq_ok h
  cases uMb0
  have hb0 : b0 = true := massert_ok hmb0
  rw [hb0] at ha0
  obtain ⟨⟨b1, a1⟩, ha1, h⟩ := bind_eq_ok h
  obtain ⟨uMb1, hmb1, h⟩ := bind_eq_ok h
  cases uMb1
  have hb1 : b1 = true := massert_ok hmb1
  rw [hb1] at ha1
  obtain ⟨a2, _, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
  obtain ⟨⟨⟨nc, _⟩, np⟩, hnf, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨kc, _⟩, kp⟩, hkf, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  simp only [alloc.sync.Arc.new] at h
  have hinj := Result.ok_injective h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨⟨rfl, _⟩, rfl⟩ := hinj
  obtain ⟨hwn0, _, hcn0, _⟩ := arena_freeze_ok hNWF hArcGetMut ha0
  obtain ⟨hwk0, _, hck0, _⟩ := arena_freeze_ok hKWF hArcGetMut ha1
  obtain ⟨hwnc, hwnp, _, _, hcnc, hcnp, _, _, _, _, _⟩ := arena_fork_leased_ok hwn0 hnf
  obtain ⟨hwkc, hwkp, _, _, hckc, hckp, _, _, _, _, _⟩ := arena_fork_leased_ok hwk0 hkf
  exact ⟨rfl, rfl, rfl, rfl, hwnp, hwkp, fun k => (hcnp k).trans (hcn0 k),
    fun k => (hckp k).trans (hck0 k), rfl, rfl, hwnc, hwkc,
    fun k => (hcnc k).trans (hcn0 k), fun k => (hckc k).trans (hck0 k)⟩

/-- `env.Environment.retire_snapshot` preserves `decls`, `name_map`, `name_intern`,
`checking_cache`, `arenaCell names`, and `arenaCell name_keys`. -/
theorem retire_snapshot_framing {ev ev' : env.Environment} {lease : env.SnapshotLease}
    (h : env.Environment.retire_snapshot ev lease = Result.ok ev') :
    ev'.decls = ev.decls ∧
    ev'.name_map = ev.name_map ∧
    ev'.name_intern = ev.name_intern ∧
    ev'.checking_cache = ev.checking_cache ∧
    (∀ k, arenaCell ev'.names k = arenaCell ev.names k) ∧
    (∀ k, arenaCell ev'.name_keys k = arenaCell ev.name_keys k) := by
  unfold env.Environment.retire_snapshot at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨_, _, _, hcn⟩ := arena_retire_ok ha
  obtain ⟨_, _, _, hck⟩ := arena_retire_ok ha1
  exact ⟨rfl, rfl, rfl, rfl, hcn, hck⟩

/-- Direct induction on `parse.Input.dispatch_loop` (using ZERO axioms beyond `Kernel.Funs`):
every dispatched handle `d ∈ dispatchedOut.val` is either already in `dispatched.val` or was
spawned by `parse.checkers.run` on `work.call_mut (wid, terms, st)` where `terms` came from
`term.Terms.fork_leased` and `st` came from `self.stores.pop().unwrap_or_default()`. -/
theorem dispatch_loop_workers_ok {W T1 : Type}
    (instOnce : core.ops.function.FnOnce W Unit
      (((core.result.Result Unit (Usize × error_ast.Error error.Diagnostic)) ×
        nbe.Store × Bool × Bool × alloc.vec.Vec (Usize × Usize)) × Bool))
    (instMut : core.ops.function.FnMut T1 (Usize × term.Terms × nbe.Store) W)
    (Pwork : T1 → Prop) (hWorkKeep : ∀ w args w' cl, Pwork w → instMut.call_mut w args = Result.ok (cl, w') → Pwork w')
    (Pstore : nbe.Store → Prop) (hDefStore : ∀ s, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s → Pstore s)
    (tBase : term.Terms) :
    ∀ (iter : core.ops.range.Range Usize) (inp inp' : parse.Input) (work : T1)
      (disp disp' : alloc.vec.Vec parse.Dispatched),
      Pwork work →
      (∀ s ∈ inp.stores.val, Pstore s) →
      StoreOK inp.t.u.levels inp.t.scope →
      LevelArenaWF inp.t.u.levels →
      InstOK inp.t →
      (∀ k, arenaCell inp.t.scope.nodes k = arenaCell tBase.scope.nodes k) →
      (∀ k, arenaCell inp.t.scope.«meta» k = arenaCell tBase.scope.«meta» k) →
      (∀ k, arenaCell inp.t.u.levels k = arenaCell tBase.u.levels k) →
      parse.Input.dispatch_loop instOnce instMut iter inp work disp = Result.ok (.Ok disp', inp') →
      inp'.env = inp.env ∧ inp'.jobs = inp.jobs ∧ inp'.pending = inp.pending ∧
      inp'.pending_batch = inp.pending_batch ∧ inp'.views = inp.views ∧
      inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell tBase.scope.nodes k) ∧
      (∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell tBase.scope.«meta» k) ∧
      (∀ k, arenaCell inp'.t.u.levels k = arenaCell tBase.u.levels k) ∧
      (∀ s ∈ inp'.stores.val, Pstore s) ∧
      (∀ d ∈ disp'.val, d ∈ disp.val ∨
        ∃ (w0 : T1) (wid : Usize) (terms : term.Terms) (st : nbe.Store) (cl : W) (w1 : T1),
          Pwork w0 ∧ Pstore st ∧
          StoreOK terms.u.levels terms.scope ∧ LevelArenaWF terms.u.levels ∧ InstOK terms ∧
          terms.scope.nodes.private = true ∧ terms.scope.«meta».private = true ∧ terms.u.levels.private = true ∧
          terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧ terms.u.levels.tail.val = [] ∧
          (∀ k, arenaCell terms.scope.nodes k = arenaCell tBase.scope.nodes k) ∧
          (∀ k, arenaCell terms.scope.«meta» k = arenaCell tBase.scope.«meta» k) ∧
          (∀ k, arenaCell terms.u.levels k = arenaCell tBase.u.levels k) ∧
          instMut.call_mut w0 (wid, terms, st) = Result.ok (cl, w1) ∧
          parse.checkers.run instOnce cl = Result.ok (.Ok d.handle)) := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter inp inp' work disp disp' hPw hPs hok hlw hinst hcn hcm hcl h
  beta_reduce at h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨hOk, rfl⟩ := hinj
    cases core.result.Result.Ok.inj hOk
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hok, hlw, hinst, hcn, hcm, hcl, hPs, fun d hd => Or.inl hd⟩
  | some wid =>
    obtain ⟨⟨⟨terms, lease⟩, t'⟩, hfk, h⟩ := bind_eq_ok h
    obtain ⟨⟨o1, v⟩, hpop, h⟩ := bind_eq_ok h
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨⟨cl, work1⟩, hcmut, h⟩ := bind_eq_ok h
    obtain ⟨rRun, hrRun, h⟩ := bind_eq_ok h
    cases rRun with
    | Err _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok hdl =>
      obtain ⟨disp1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨hokC, hlwC, hinstC, hokP, hlwP, hinstP, hcnC, hcmC, hclC, hcnP, hcmP, hclP,
        hpnc, hpmc, hplc, htnc, htmc, htlc, _, _⟩ := terms_fork_leased_ok hok hlw hinst hfk
      have hPopSpec : (∀ s ∈ v.val, Pstore s) ∧ Pstore st := by
        unfold alloc.vec.Vec.pop at hpop
        cases hrv : inp.stores.val using List.reverseRecOn with
        | nil =>
          simp [hrv] at hpop
          obtain ⟨ho1, hveq⟩ := hpop
          rw [← ho1] at hst
          unfold core.option.Option.unwrap_or_default at hst
          refine ⟨fun s hs => ?_, hDefStore st hst⟩
          have hvv : v.val = [] := by
            have := congrArg alloc.vec.Vec.val hveq.symm
            simpa [alloc.vec.Vec.from_val] using this
          rw [hvv] at hs; cases hs
        | append_singleton xs x =>
          simp [hrv] at hpop
          obtain ⟨ho1, hveq⟩ := hpop
          rw [← ho1] at hst
          unfold core.option.Option.unwrap_or_default at hst
          have hxst : x = st := Result.ok_injective hst
          subst hxst
          have hvv : v.val = xs := by
            have := congrArg alloc.vec.Vec.val hveq.symm
            simpa [alloc.vec.Vec.from_val] using this
          refine ⟨fun s hs => hPs s ?_, hPs x (by rw [hrv]; simp)⟩
          rw [hrv, List.mem_append]; exact Or.inl (hvv ▸ hs)
      have hPw1 := hWorkKeep work (wid, terms, st) work1 cl hPw hcmut
      obtain ⟨hev, hjb, hpd, hpb, hvw, htr, htf, hok', hlw', hinst', hcn', hcm', hcl', hPs', hDisp'⟩ :=
        ih iter1 { inp with t := t', stores := v } inp' work1 disp1 disp'
          hPw1 hPopSpec.1 hokP hlwP hinstP (fun k => (hcnP k).trans (hcn k))
          (fun k => (hcmP k).trans (hcm k)) (fun k => (hclP k).trans (hcl k)) h
      refine ⟨hev, hjb, hpd, hpb, hvw, htr, htf, hok', hlw', hinst', hcn', hcm', hcl', hPs', fun d hd => ?_⟩
      rcases hDisp' d hd with hd1 | hnew
      · have hpushMem : d ∈ disp.val ∨ d = { handle := hdl, lease } := by
          unfold alloc.vec.Vec.push at hpush
          dsimp only at hpush
          split at hpush
          · cases Result.ok_injective hpush
            simpa using hd1
          · simp at hpush
        rcases hpushMem with hd0 | rfl
        · exact Or.inl hd0
        · exact Or.inr ⟨work, wid, terms, st, cl, work1, hPw, hPopSpec.2, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc,
            fun k => (hcnC k).trans (hcn k), fun k => (hcmC k).trans (hcm k), fun k => (hclC k).trans (hcl k),
            hcmut, hrRun⟩
      · exact Or.inr hnew

/-- **Direct `parse.Input.submit_jobs` soundness (zero `submitBatchLaws` — uses ONLY `poolRunAndWaitLaw`):**
when `submit_jobs` returns `.Ok ()`, it clears `jobs`, installs `pending_batch = some pb` with
`pb.jobs.val = inp.jobs.val`, preserves `decls`/`name_map`/`checking_cache`/`arenaCell` on `inp'`,
and attributes EVERY dispatched worker handle `d ∈ inp'.pending.val` directly to `parse.worker_entry`
on a private-forked `terms` and valid `st` from the store pool. -/
theorem submit_jobs_ok
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {inp inp' : parse.Input} {store_budget : Usize}
    (Pstore : nbe.Store → Prop) (hDefStore : ∀ s, nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s → Pstore s)
    (hPs : ∀ s ∈ inp.stores.val, Pstore s)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hNWF : InMemoryArenaWF inp.env.names) (hKWF : InMemoryArenaWF inp.env.name_keys)
    (h : parse.Input.submit_jobs inp store_budget = Result.ok (.Ok (), inp')) :
    ∃ pb : parse.PendingBatch,
      inp'.pending_batch = some pb ∧
      inp'.jobs.val = [] ∧
      pb.jobs.val = inp.jobs.val ∧
      pb.env.decls = inp.env.decls ∧
      pb.env.name_map = inp.env.name_map ∧
      (∀ k, arenaCell pb.env.names k = arenaCell inp.env.names k) ∧
      inp'.env.decls = inp.env.decls ∧
      inp'.env.name_map = inp.env.name_map ∧
      inp'.env.checking_cache = inp.env.checking_cache ∧
      (∀ k, arenaCell inp'.env.names k = arenaCell inp.env.names k) ∧
      inp'.views = inp.views ∧
      inp'.transaction = inp.transaction ∧
      inp'.transaction_failed = inp.transaction_failed ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      (∀ k, arenaCell inp'.t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
      (∀ k, arenaCell inp'.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
      (∀ k, arenaCell inp'.t.u.levels k = arenaCell inp.t.u.levels k) ∧
      (∀ s ∈ inp'.stores.val, Pstore s) ∧
      (∀ d ∈ inp'.pending.val, ∀ res,
        parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
        ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
          (ranges : T0) (okFlag : Bool),
          Pstore st ∧
          StoreOK terms.u.levels terms.scope ∧ LevelArenaWF terms.u.levels ∧ InstOK terms ∧
          terms.scope.nodes.private = true ∧ terms.scope.«meta».private = true ∧ terms.u.levels.private = true ∧
          terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧ terms.u.levels.tail.val = [] ∧
          (∀ k, arenaCell terms.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
          (∀ k, arenaCell terms.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
          (∀ k, arenaCell terms.u.levels k = arenaCell inp.t.u.levels k) ∧
          parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
            pb.store_budget = Result.ok (res, okFlag)) := by
  unfold parse.Input.submit_jobs at h
  obtain ⟨tFrz, htFrz, h⟩ := bind_eq_ok h
  obtain ⟨⟨vJobs, vEmpty⟩, htakeJ, h⟩ := bind_eq_ok h
  have hvJobsEq : vJobs = inp.jobs ∧ vEmpty.val = [] := by
    unfold core.mem.take at htakeJ
    dsimp only [alloc.vec.Vec.Insts.CoreDefaultDefault] at htakeJ
    unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at htakeJ
    obtain ⟨v0, hv0, htakeJ⟩ := bind_eq_ok htakeJ
    cases Result.ok_injective hv0
    have hinj := Result.ok_injective htakeJ
    simp only [Prod.mk.injEq] at hinj
    exact ⟨hinj.1.symm, by rw [← hinj.2]; rfl⟩
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨v3, dg1, order⟩, hOrd, h⟩ := bind_eq_ok h
  have hv3Eq : v3 = vEmpty := by
    split at hOrd
    · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
    · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
      exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
  obtain ⟨⟨⟨env1, snap⟩, eSnap⟩, hSnap, h⟩ := bind_eq_ok h
  obtain ⟨i1, _, h⟩ := bind_eq_ok h
  obtain ⟨workers, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, dispRes⟩, hDisp, h⟩ := bind_eq_ok h
  cases dispRes with
  | Err e1 =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok disp1 =>
    have hinjOut := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinjOut
    obtain ⟨_, rfl⟩ := hinjOut
    obtain ⟨hokF, hlwF, hinstF, hcnF, hcmF, hclF, _, _, _, _, _⟩ := terms_freeze_ok hok hlw hinst hArcGetMut htFrz
    obtain ⟨heD, heNM, heNI, heCC, _, _, heNames, _, h1D, h1NM, _, _, h1Names, _⟩ :=
      snapshot_for_checking_framing hNWF hKWF hArcGetMut hSnap
    let pb : parse.PendingBatch :=
      { snapshot := snap, jobs := vJobs, env := env1, order := order,
        reordered := decide (alloc.vec.Vec.len vJobs ≥ parse.REORDER_MIN_JOBS),
        store_budget }
    -- Split on `workers = 1#usize` vs `workers ≠ 1#usize` in `hDisp`:
    have hBranch :
        self1.env = eSnap ∧ self1.jobs = v3 ∧ self1.views = inp.views ∧
        self1.transaction = inp.transaction ∧ self1.transaction_failed = inp.transaction_failed ∧
        StoreOK self1.t.u.levels self1.t.scope ∧ LevelArenaWF self1.t.u.levels ∧ InstOK self1.t ∧
        (∀ k, arenaCell self1.t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
        (∀ k, arenaCell self1.t.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
        (∀ k, arenaCell self1.t.u.levels k = arenaCell inp.t.u.levels k) ∧
        (∀ s ∈ self1.stores.val, Pstore s) ∧
        (∀ d ∈ disp1.val, ∀ res,
          parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
          ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
            (ranges : T0) (okFlag : Bool),
            Pstore st ∧
            StoreOK terms.u.levels terms.scope ∧ LevelArenaWF terms.u.levels ∧ InstOK terms ∧
            terms.scope.nodes.private = true ∧ terms.scope.«meta».private = true ∧ terms.u.levels.private = true ∧
            terms.scope.nodes.tail.val = [] ∧ terms.scope.«meta».tail.val = [] ∧ terms.u.levels.tail.val = [] ∧
            (∀ k, arenaCell terms.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
            (∀ k, arenaCell terms.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
            (∀ k, arenaCell terms.u.levels k = arenaCell inp.t.u.levels k) ∧
            parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
              pb.store_budget = Result.ok (res, okFlag)) := by
      split at hDisp
      · obtain ⟨⟨disp1', self2⟩, hD1, hD2⟩ := bind_eq_ok hDisp
        have hinjD := Result.ok_injective hD2
        simp only [Prod.mk.injEq] at hinjD
        obtain ⟨rfl, rfl⟩ := hinjD
        unfold parse.Input.dispatch at hD1
        obtain ⟨hev, hjb, _, _, hvw, htr, htf, hok', hlw', hinst', hcn', hcm', hcl', hPs', hWrk⟩ :=
          dispatch_loop_workers_ok
            parse.Input.submit_jobs.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool
            parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure
            (fun w => w.1 = env1 ∧ w.2.1 = vJobs ∧ w.2.2.1 = order ∧ w.2.2.2.2 = store_budget)
            (fun w args w' cl hPw hcm => by
              dsimp only [parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure] at hcm
              unfold parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure.call_mut at hcm
              simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcm
              have hweq : w = w' := (Prod.mk.inj (Result.ok_injective hcm)).2
              rw [← hweq]; exact hPw)
            Pstore hDefStore inp.t _ { inp with t := tFrz, env := eSnap, jobs := v3, dep_graph := dg1 } _ _ _ _
            ⟨rfl, rfl, rfl, rfl⟩ hPs hokF hlwF hinstF hcnF hcmF hclF hD1
        refine ⟨hev, hjb, hvw, htr, htf, hok', hlw', hinst', hcn', hcm', hcl', hPs', fun d hd res hwait => ?_⟩
        rcases hWrk d hd with hd0 | ⟨w0, wid, terms, st, cl, w1, hPw0, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hcnC, hcmC, hclC, hcmut, hrun⟩
        · cases hd0
        · obtain ⟨okFlag, hcall⟩ := hPool _ cl d.handle res hrun hwait
          dsimp only [parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure] at hcmut
          unfold parse.Input.submit_jobs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_1closure.call_mut at hcmut
          simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcmut
          have hclEq := (Prod.mk.inj (Result.ok_injective hcmut)).1
          rw [← hclEq] at hcall
          dsimp only [parse.Input.submit_jobs.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool] at hcall
          unfold parse.Input.submit_jobs.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool.call_once at hcall
          simp only [lift, alloc.sync.Arc.deref, bind_ok, hPw0.1, hPw0.2.1, hPw0.2.2.1, hPw0.2.2.2] at hcall
          exact ⟨parse.Cursor, parse.Cursor.Insts.Leap_kernelParseRanges, terms, st,
            { next := 0#usize, «end» := w0.2.2.2.1 }, okFlag, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hcnC, hcmC, hclC,
            by
              have hS : ∀ {α : Type} (v : alloc.vec.Vec α), alloc.vec.Vec.deref v = v.slice :=
                fun v => Slice.ext _ _ (Slice.from_val v.val v.property)
              simpa [pb, hS] using hcall⟩
      · obtain ⟨m0, _, hDisp⟩ := bind_eq_ok hDisp
        obtain ⟨v6, _, hDisp⟩ := bind_eq_ok hDisp
        obtain ⟨⟨disp1', self2⟩, hD1, hD2⟩ := bind_eq_ok hDisp
        have hinjD := Result.ok_injective hD2
        simp only [Prod.mk.injEq] at hinjD
        obtain ⟨rfl, rfl⟩ := hinjD
        unfold parse.Input.dispatch at hD1
        obtain ⟨hev, hjb, _, _, hvw, htr, htf, hok', hlw', hinst', hcn', hcm', hcl', hPs', hWrk⟩ :=
          dispatch_loop_workers_ok
            parse.Input.submit_jobs.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool
            parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure
            (fun w => w.1 = env1 ∧ w.2.1 = vJobs ∧ w.2.2.1 = order ∧ w.2.2.2.2 = store_budget)
            (fun w args w' cl hPw hcm => by
              dsimp only [parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure] at hcm
              unfold parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure.call_mut at hcm
              simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcm
              have hweq : w = w' := (Prod.mk.inj (Result.ok_injective hcm)).2
              rw [← hweq]; exact hPw)
            Pstore hDefStore inp.t _ { inp with t := tFrz, env := eSnap, jobs := v3, dep_graph := dg1 } _ _ _ _
            ⟨rfl, rfl, rfl, rfl⟩ hPs hokF hlwF hinstF hcnF hcmF hclF hD1
        refine ⟨hev, hjb, hvw, htr, htf, hok', hlw', hinst', hcn', hcm', hcl', hPs', fun d hd res hwait => ?_⟩
        rcases hWrk d hd with hd0 | ⟨w0, wid, terms, st, cl, w1, hPw0, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hcnC, hcmC, hclC, hcmut, hrun⟩
        · cases hd0
        · obtain ⟨okFlag, hcall⟩ := hPool _ cl d.handle res hrun hwait
          dsimp only [parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure] at hcmut
          unfold parse.Input.submit_jobs.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeTermsStoresubmit_jobsclosure_3closure.call_mut at hcmut
          simp only [lift, alloc.sync.Arc.clone, bind_ok] at hcmut
          have hclEq := (Prod.mk.inj (Result.ok_injective hcmut)).1
          rw [← hclEq] at hcall
          dsimp only [parse.Input.submit_jobs.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool] at hcall
          unfold parse.Input.submit_jobs.closure_3.closure.Insts.CoreOpsFunctionFnOnceTuplePairTupleResultTuplePairUsizeErrorDiagnosticStoreBoolBoolVecPairUsizeUsizeBool.call_once at hcall
          simp only [lift, alloc.sync.Arc.deref, bind_ok, hPw0.1, hPw0.2.1, hPw0.2.2.1, hPw0.2.2.2] at hcall
          exact ⟨parse.Shared, parse.Shared.Insts.Leap_kernelParseRanges, terms, st,
            { queues := alloc.vec.Vec.deref w0.2.2.2.1, worker_id := wid }, okFlag, hPst, hokC, hlwC, hinstC,
            hpnc, hpmc, hplc, htnc, htmc, htlc, hcnC, hcmC, hclC,
            by
              have hS : ∀ {α : Type} (v : alloc.vec.Vec α), alloc.vec.Vec.deref v = v.slice :=
                fun v => Slice.ext _ _ (Slice.from_val v.val v.property)
              simpa [pb, hS] using hcall⟩
    refine ⟨pb, rfl, by rw [hBranch.2.1, hv3Eq]; exact hvJobsEq.2, by dsimp [pb]; rw [hvJobsEq.1], h1D, h1NM, h1Names,
      by rw [hBranch.1]; exact heD, by rw [hBranch.1]; exact heNM, by rw [hBranch.1]; exact heCC,
      fun k => by rw [hBranch.1]; exact heNames k,
      hBranch.2.2.1, hBranch.2.2.2.1, hBranch.2.2.2.2.1,
      hBranch.2.2.2.2.2.1, hBranch.2.2.2.2.2.2.1, hBranch.2.2.2.2.2.2.2.1,
      hBranch.2.2.2.2.2.2.2.2.1, hBranch.2.2.2.2.2.2.2.2.2.1, hBranch.2.2.2.2.2.2.2.2.2.2.1,
      hBranch.2.2.2.2.2.2.2.2.2.2.2.1, hBranch.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Worker batch invariant over a snapshot `pb`: tracks private-arena base identity, `StoreOK`,
`LevelArenaWF`, `meta.free = 0`, and cross-generation `StoreInv` (either `st.generation = none`
with `StoreInv` for every `W'` or `st.generation = some gen` with `StoreInv` for the matching
`pb.jobs` context `ctx` of that generation!). -/
def BatchWorkerInv (pb : parse.PendingBatch) (tBase : term.Terms)
    (knOf : synthetic.Context → nbe.Known)
    (t : term.Terms) (st : nbe.Store) : Prop :=
  StoreOK t.u.levels t.scope ∧
  LevelArenaWF t.u.levels ∧
  (∀ k m, arenaCell t.scope.«meta» k = some m → m.free.val = 0) ∧
  t.scope.nodes.private = true ∧ t.scope.«meta».private = true ∧ t.u.levels.private = true ∧
  ArenaExtends tBase.scope.nodes t.scope.nodes ∧
  ArenaExtends tBase.u.levels t.u.levels ∧
  (st.generation = none → ∀ W', StoreInv W' Ghost.init st pb.env ∧ ∀ lid, Ghost.init.locals st.context.val lid = none) ∧
  (∀ gen, st.generation = some gen →
    ∀ job ∈ pb.jobs.val, job.context.generation = gen →
      ∃ G, StoreInv (staticWorld t pb.env job.context (knOf job.context)) G st pb.env ∧
        ∀ lid, G.locals st.context.val lid = none)

/-- **Cross-Generation Worker Batch Metalean Soundness (`finish_workers_all_jobs_checked` +
`check_one_metalean_sound` + `U1` + `R1` + `R2`):**
when `parse.Input.finish` accepts a pending batch `pb` whose workers were launched from private
forks of `tBase` with `BatchWorkerInv`, EVERY safe job `job ∈ pb.jobs.val` passes `parse.check_one`
with `.Ok ()` and satisfies either `DeclMetaleanSound` or the `DiagnosticFallback` branch of
`check_one_metalean_sound` (with zero unconstrained `(t0, st0)`). -/
theorem finish_batch_metalean_sound
    {inp inp' : parse.Input} {pb : parse.PendingBatch} {tBase : term.Terms}
    {rowsOf : synthetic.Context → U32 → Option env.Decl}
    {knOf : synthetic.Context → nbe.Known}
    {gOf : synthetic.Context → GenContextC}
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
      (s : S) (o o' : O) (f : F) (r : R),
      parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
      inst.call_once f (s, o) = Result.ok (r, o'))
    (hkn : ∀ job ∈ pb.jobs.val, nbe.Known.new pb.env job.context = Result.ok (knOf job.context))
    (hdead : ∀ job ∈ pb.jobs.val, job.context.live = false → KnownOK pb.env job.context job.context.known)
    (hStepOK : ∀ (terms : term.Terms) (st : nbe.Store) (base : Usize × Usize),
      BatchWorkerInv pb tBase knOf terms st →
      term.Terms.checkpoint terms = Result.ok base →
      ∀ (t0 t1 : term.Terms) (st0 st1 : nbe.Store) (job : parse.Job)
        (bud0 bud1 : parse.CheckingBudget),
        BatchWorkerInv pb tBase knOf t0 st0 → job ∈ pb.jobs.val →
        parse.check_one t0 pb.env st0 job base bud0 = Result.ok ((t1, st1, .Ok ()), bud1) →
        BatchWorkerInv pb tBase knOf t1 st1)
    (hValInv : ∀ (t0 : term.Terms) (st0 : nbe.Store) (job : parse.Job),
      BatchWorkerInv pb tBase knOf t0 st0 → job ∈ pb.jobs.val →
      ∀ t1, builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), t1) →
        StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧
        (∀ k m, arenaCell t1.scope.«meta» k = some m → m.free.val = 0) ∧
        EnvOK t1 pb.env job.context (rowsOf job.context) ∧
        (∀ n, (staticWorld t1 pb.env job.context (knOf job.context)).authorized n →
          (∀ z, (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_zero = some z →
            (staticWorld t1 pb.env job.context (knOf job.context)).ReservedSafe
              (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_zero z) ∧
          (∀ s, (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_succ = some s →
            (staticWorld t1 pb.env job.context (knOf job.context)).ReservedSafe
              (staticWorld t1 pb.env job.context (knOf job.context)).known.nat_succ s)) ∧
        PinD2StringFallback (staticWorld t1 pb.env job.context (knOf job.context)) ∧
        GenKnownMatch (staticWorld t1 pb.env job.context (knOf job.context)) (gOf job.context) ∧
        ((st0.generation = none ∨ st0.generation = some job.context.generation) →
          ∃ G, StoreInv (staticWorld t1 pb.env job.context (knOf job.context)) G st0 pb.env ∧
            ∀ lid, G.locals st0.context.val lid = none))
    (hWorkers : ∀ d ∈ inp.pending.val, ∀ res,
      parse.checkers.Handle.wait d.handle = Result.ok (.Ok res) →
      ∃ (T0 : Type) (RangesInst : parse.Ranges T0) (terms : term.Terms) (st : nbe.Store)
        (ranges : T0) (okFlag : Bool),
        BatchWorkerInv pb tBase knOf terms st ∧
        parse.worker_entry RangesInst terms pb.env st pb.jobs.slice pb.order.slice ranges
          pb.store_budget = Result.ok (res, okFlag))
    (hpb : inp.pending_batch = some pb)
    (h : parse.Input.finish inp = Result.ok (.Ok (), inp')) :
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.jobs = inp.jobs ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.checking_cache = inp.env.checking_cache ∧
    ∀ idx : Nat, (hidx : idx < pb.jobs.val.length) →
      let job := pb.jobs.val[idx]'hidx
      job.decl.unsafe_ = false →
      ∃ (t0 tVal : term.Terms) (st0 store1 : nbe.Store),
        BatchWorkerInv pb tBase knOf t0 st0 ∧
        nbe.Store.for_context st0 job.context.generation = Result.ok store1 ∧
        builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), tVal) ∧
        (DeclMetaleanSound (staticWorld tVal pb.env job.context (knOf job.context))
          (gOf job.context) job.decl job.value job.«theorem» ∨
         ∃ en0, DeclEngine tVal pb.env job.context store1 job.decl job.limits en0 ∧
           DiagnosticFallback en0 job.decl job.value job.«theorem») := by
  obtain ⟨_, _, hpend', hpb', hjb', _, _, _, _, hdecls, hnm, hcc⟩ := finish_ok hMapErrOk hpb h
  have hAll := finish_workers_all_jobs_checked (BatchWorkerInv pb tBase knOf)
    hMapErrOk hCatch hStepOK hWorkers hpb h
  refine ⟨hpend', hpb', hjb', hdecls, hnm, hcc, fun idx hidx huns => ?_⟩
  let job := pb.jobs.val[idx]'hidx
  have hmem : job ∈ pb.jobs.val := List.getElem_mem hidx
  obtain ⟨job0, _, _, t0, t1, st0, st1, base, bud0, bud1, _, tVal0, _, _,
    _, _, hI0, _, hjobAt, hchk, _, hv0, _⟩ := hAll idx hidx
  have hjobEq : job0 = job :=
    Option.some.inj (by rw [← hjobAt, List.getElem?_eq_getElem hidx])
  subst hjobEq
  have hVal0 := hValInv t0 st0 job hI0 hmem
  -- Dispatch on `st0.generation` to extract the uniform `G` for `check_one_metalean_sound`:
  have hCheckOne := fun (G : Ghost)
      (hSt : ∀ t1', builtins.validate t0 pb.env job.context job.decl = Result.ok (.Ok (), t1') →
        (st0.generation = none ∨ st0.generation = some job.context.generation) →
        StoreInv (staticWorld t1' pb.env job.context (knOf job.context)) G st0 pb.env ∧
        ∀ lid, G.locals st0.context.val lid = none) =>
    check_one_metalean_sound (g := gOf job.context) (G := G) (rows := rowsOf job.context)
      (hkn job hmem)
      (fun t1' hv1 =>
        let ⟨a, b, c, d, e, f, g, _⟩ := hVal0 t1' hv1
        ⟨a, b, c, d, e, f, g, hSt t1' hv1⟩)
      (hdead job hmem) huns hchk
  by_cases hgen : st0.generation = none ∨ st0.generation = some job.context.generation
  · obtain ⟨G, hG⟩ := (hVal0 tVal0 hv0).2.2.2.2.2.2.2 hgen
    obtain ⟨store1, tVal, hfc, _, hv1, _, hPost⟩ := hCheckOne G (fun t1' hv1' _ => by
      rw [hv0] at hv1'
      have := (Prod.mk.inj (Result.ok_injective hv1')).2
      subst this; exact hG)
    refine ⟨t0, tVal, st0, store1, hI0, hfc, hv1, ?_⟩
    rcases hPost with ⟨_, _, _, _, _, hSound⟩ | hDiag
    · exact Or.inl hSound
    · exact Or.inr hDiag
  · obtain ⟨store1, tVal, hfc, _, hv1, _, hPost⟩ := hCheckOne Ghost.init (fun _ _ hbad => (hgen hbad).elim)
    refine ⟨t0, tVal, st0, store1, hI0, hfc, hv1, ?_⟩
    rcases hPost with ⟨_, _, _, _, _, hSound⟩ | hDiag
    · exact Or.inl hSound
    · exact Or.inr hDiag

/-- **Direct `parse.Input.submit` soundness (zero `submitBatchLaws`):**
first drains any prior pending batch via `finish`, then if `jobs` is non-empty calls `submit_jobs`. -/
theorem submit_ok
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {store_budget : Usize}
    (h : parse.Input.submit inp store_budget = Result.ok (.Ok (), inp')) :
    ∃ inp1 : parse.Input,
      parse.Input.finish inp = Result.ok (.Ok (), inp1) ∧
      inp'.transaction_failed = inp.transaction_failed ∧
      ((inp1.jobs.val = [] ∧ inp' = inp1) ∨
       (inp1.jobs.val ≠ [] ∧
        parse.Input.submit_jobs { inp1 with transaction_failed := true } store_budget =
          Result.ok (.Ok (), { inp' with transaction_failed := true }) ∧
        inp'.jobs.val = [] ∧
        inp'.env.decls = inp1.env.decls ∧
        inp'.env.name_map = inp1.env.name_map ∧
        inp'.env.checking_cache = inp1.env.checking_cache)) := by
  unfold parse.Input.submit at h
  obtain ⟨⟨r0, inp1⟩, hfin, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  | Ok u =>
    cases u
    obtain ⟨bEmp, hbEmp, h⟩ := bind_eq_ok h
    unfold alloc.vec.Vec.is_empty at hbEmp
    cases Result.ok_injective hbEmp
    have htf1 : inp1.transaction_failed = inp.transaction_failed := by
      cases hpb : inp.pending_batch with
      | none => exact (finish_none_ok hMapErrOk hpb hfin).2.2.2.1
      | some pb => exact (finish_ok hMapErrOk hpb hfin).2.2.2.2.2.1
    split at h
    · rename_i hemp
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨_, rfl⟩ := hinj
      exact ⟨inp1, hfin, htf1, Or.inl ⟨List.eq_nil_of_length_eq_zero (by simpa using hemp), rfl⟩⟩
    · rename_i hne
      simp only [core.mem.replace] at h
      obtain ⟨⟨r1, inp2⟩, hsub, h⟩ := bind_eq_ok h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      obtain ⟨rfl, rfl⟩ := hinj
      have hneList : inp1.jobs.val ≠ [] := fun hnil => hne (by simp [hnil])
      -- Extract `jobs = []` and `env` framing directly from `submit_jobs`:
      have hSubFrame : inp2.jobs.val = [] ∧ inp2.env.decls = inp1.env.decls ∧
          inp2.env.name_map = inp1.env.name_map ∧ inp2.env.checking_cache = inp1.env.checking_cache ∧
          inp2.transaction_failed = true := by
        unfold parse.Input.submit_jobs at hsub
        obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨_, vE⟩, htk, hsub⟩ := bind_eq_ok hsub
        have hvE : vE.val = [] := by
          unfold core.mem.take at htk
          dsimp only [alloc.vec.Vec.Insts.CoreDefaultDefault] at htk
          unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at htk
          obtain ⟨v0, hv0, htk⟩ := bind_eq_ok htk
          cases Result.ok_injective hv0
          rw [← (Prod.mk.inj (Result.ok_injective htk)).2]; rfl
        simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at hsub
        obtain ⟨⟨_, _⟩, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨v3, _, _⟩, hOrd, hsub⟩ := bind_eq_ok hsub
        have hv3 : v3 = vE := by
          split at hOrd
          · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
          · obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            obtain ⟨_, _, hOrd⟩ := bind_eq_ok hOrd
            exact (Prod.mk.inj (Result.ok_injective hOrd)).1.symm
        obtain ⟨⟨⟨_, _⟩, eSnap⟩, hSnap, hsub⟩ := bind_eq_ok hsub
        have heSnapEq : eSnap.decls = inp1.env.decls ∧ eSnap.name_map = inp1.env.name_map ∧
            eSnap.checking_cache = inp1.env.checking_cache := by
          unfold env.Environment.snapshot_for_checking at hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          simp only [lift, alloc.sync.Arc.clone, alloc.sync.Arc.new, bind_ok] at hSnap
          obtain ⟨⟨⟨_, _⟩, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨⟨_, _⟩, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨_, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          obtain ⟨⟨_, _⟩, _, hSnap⟩ := bind_eq_ok hSnap
          cases (Prod.mk.inj (Result.ok_injective hSnap)).2
          exact ⟨rfl, rfl, rfl⟩
        obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨self1, dispRes⟩, hD, hsub⟩ := bind_eq_ok hsub
        cases dispRes with
        | Err _ =>
          obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
          obtain ⟨_, _, hsub⟩ := bind_eq_ok hsub
          cases (Prod.mk.inj (Result.ok_injective hsub)).1
        | Ok _ =>
          have hinj2 := Result.ok_injective hsub
          simp only [Prod.mk.injEq] at hinj2
          obtain ⟨_, rfl⟩ := hinj2
          have hDispFrame : ∀ {W T1 : Type} (iO : core.ops.function.FnOnce W Unit _)
              (iM : core.ops.function.FnMut T1 _ W) (it : core.ops.range.Range Usize)
              (s s' : parse.Input) (wk : T1) (d d' : alloc.vec.Vec parse.Dispatched),
              parse.Input.dispatch_loop iO iM it s wk d = Result.ok (.Ok d', s') →
              s'.env = s.env ∧ s'.jobs = s.jobs ∧ s'.transaction_failed = s.transaction_failed := by
            intro W T1 iO iM
            partial_induct parse.Input.dispatch_loop
            intro loop ih it s s' wk d d' hd
            beta_reduce at hd
            obtain ⟨⟨o, it1⟩, _, hd⟩ := bind_eq_ok hd
            cases o with
            | none =>
              have := (Prod.mk.inj (Result.ok_injective hd)).2; subst this
              exact ⟨rfl, rfl, rfl⟩
            | some _ =>
              obtain ⟨⟨⟨_, _⟩, t'⟩, _, hd⟩ := bind_eq_ok hd
              obtain ⟨⟨_, v⟩, _, hd⟩ := bind_eq_ok hd
              obtain ⟨_, _, hd⟩ := bind_eq_ok hd
              obtain ⟨⟨_, wk1⟩, _, hd⟩ := bind_eq_ok hd
              obtain ⟨rR, _, hd⟩ := bind_eq_ok hd
              cases rR with
              | Err _ =>
                obtain ⟨_, _, hd⟩ := bind_eq_ok hd
                obtain ⟨_, _, hd⟩ := bind_eq_ok hd
                obtain ⟨_, _, hd⟩ := bind_eq_ok hd
                cases (Prod.mk.inj (Result.ok_injective hd)).1
              | Ok _ =>
                obtain ⟨d1, _, hd⟩ := bind_eq_ok hd
                exact ih it1 { s with t := t', stores := v } s' wk1 d1 d' hd
          have hS1 : self1.env = eSnap ∧ self1.jobs = v3 ∧ self1.transaction_failed = true := by
            split at hD
            · obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
              have hinjD := Prod.mk.inj (Result.ok_injective hD2)
              obtain ⟨rfl, rfl⟩ := hinjD
              unfold parse.Input.dispatch at hD1
              exact hDispFrame _ _ _ _ _ _ _ _ hD1
            · obtain ⟨_, _, hD⟩ := bind_eq_ok hD
              obtain ⟨_, _, hD⟩ := bind_eq_ok hD
              obtain ⟨⟨_, self2⟩, hD1, hD2⟩ := bind_eq_ok hD
              have hinjD := Prod.mk.inj (Result.ok_injective hD2)
              obtain ⟨rfl, rfl⟩ := hinjD
              unfold parse.Input.dispatch at hD1
              exact hDispFrame _ _ _ _ _ _ _ _ hD1
          exact ⟨by rw [hS1.2.1, hv3]; exact hvE, by rw [hS1.1]; exact heSnapEq.1,
            by rw [hS1.1]; exact heSnapEq.2.1, by rw [hS1.1]; exact heSnapEq.2.2, hS1.2.2⟩
      refine ⟨inp1, hfin, htf1, Or.inr ⟨hneList, ?_, hSubFrame.1, hSubFrame.2.1, hSubFrame.2.2.1, hSubFrame.2.2.2.1⟩⟩
      have hEq2 : { ({ inp2 with transaction_failed := inp1.transaction_failed }) with transaction_failed := true } = inp2 := by
        cases inp2; dsimp only; congr 1; exact hSubFrame.2.2.2.2.symm
      rw [hEq2]; exact hsub

/-- **Direct `parse.Input.flush` soundness (zero `finishBatchLaws`/`submitBatchLaws`):**
when `parse.Input.flush inp = Result.ok (.Ok (), inp')`, it checks `transaction_failed = false`,
runs `submit` (draining any prior pending batch and dispatching `inp.jobs`), runs `finish`
(draining the newly dispatched batch), checks `clique_complete`, and leaves `inp'` completely
drained (`jobs = []`, `pending = []`, `pending_batch = none`, `transaction_failed = false`) with
`decls`, `name_map`, and `checking_cache` preserved. -/
theorem flush_ok
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input}
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    inp'.jobs.val = [] ∧
    inp'.pending.val = [] ∧
    inp'.pending_batch = none ∧
    inp'.env.decls = inp.env.decls ∧
    inp'.env.name_map = inp.env.name_map ∧
    inp'.env.checking_cache = inp.env.checking_cache ∧
    ∃ (inp1 inp2 : parse.Input),
      parse.Input.finish inp = Result.ok (.Ok (), inp1) ∧
      ((inp1.jobs.val = [] ∧ inp2 = inp1) ∨
       (inp1.jobs.val ≠ [] ∧
        ∃ sb : Usize, parse.STORE_BYTES = Result.ok sb ∧
          parse.Input.submit_jobs { inp1 with transaction_failed := true } sb =
            Result.ok (.Ok (), { inp2 with transaction_failed := true }))) ∧
      parse.Input.finish inp2 = Result.ok (.Ok (), inp') := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hrdy
  split at hrdy
  · obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
    cases Result.ok_injective hrdy
    cases (Prod.mk.inj (Result.ok_injective h)).1
  · rename_i htf
    have htfFalse : inp.transaction_failed = false := by
      cases h0 : inp.transaction_failed with | false => rfl | true => exact (htf h0).elim
    cases Result.ok_injective hrdy
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, self2⟩, hand1, h⟩ := bind_eq_ok h
    obtain ⟨res, hand2, h⟩ := bind_eq_ok h
    have hResOk : res = .Ok () ∧ self2 = inp' := by
      unfold parse.transaction.Input.transaction_result at h
      obtain ⟨be, hbe, h⟩ := bind_eq_ok h
      cases hrc : res with
      | Err e =>
        unfold core.result.Result.is_err at hbe
        rw [hrc] at hbe
        cases Result.ok_injective hbe
        simp only [↓reduceIte] at h
        have hinj := Result.ok_injective h
        simp only [Prod.mk.injEq] at hinj
        rw [hrc] at hinj
        cases hinj.1
      | Ok u =>
        cases u
        unfold core.result.Result.is_err at hbe
        rw [hrc] at hbe
        cases Result.ok_injective hbe
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨rfl, (Prod.mk.inj (Result.ok_injective h)).2⟩
    obtain ⟨rfl, rfl⟩ := hResOk
    have hr2Ok : r2 = .Ok () := by
      unfold core.result.Result.and_then at hand2
      cases r2 with
      | Ok u => cases u; rfl
      | Err _ => simp [bind_ok] at hand2
    subst hr2Ok
    have hr1Fin : r1 = .Ok () ∧ parse.Input.finish self1 = Result.ok (.Ok (), self2) := by
      unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand1
      cases r1 with
      | Err _ =>
        simp [bind_ok] at hand1
      | Ok u =>
        cases u
        obtain ⟨⟨r3, b3, i3⟩, hcall, hand1⟩ := bind_eq_ok hand1
        obtain ⟨⟨r4, i4⟩, hcal2, hcall⟩ := bind_eq_ok hcall
        have hinjC := Result.ok_injective hcall
        simp only [Prod.mk.injEq] at hinjC
        obtain ⟨rfl, rfl, rfl⟩ := hinjC
        unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcal2
        obtain ⟨⟨r5, i5⟩, hfin5, hcal2⟩ := bind_eq_ok hcal2
        have hinj5 := Prod.mk.inj (Result.ok_injective hcal2)
        obtain ⟨rfl, rfl⟩ := hinj5
        simp at hand1
        rw [hand1.1, hand1.2] at hfin5
        exact ⟨rfl, hfin5⟩
    obtain ⟨rfl, hfin2⟩ := hr1Fin
    obtain ⟨inp1, hfin1, htf1, hSubDisj⟩ := submit_ok hMapErrOk hsub
    have hFin1Env : inp1.env.decls = inp.env.decls ∧ inp1.env.name_map = inp.env.name_map ∧
        inp1.env.checking_cache = inp.env.checking_cache := by
      cases hpb : inp.pending_batch with
      | none =>
        have hEq := (finish_none_ok hMapErrOk hpb hfin1).2.2.2.2.1
        rw [hEq]; exact ⟨rfl, rfl, rfl⟩
      | some pb =>
        obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3⟩ := finish_ok hMapErrOk hpb hfin1
        exact ⟨h1, h2, h3⟩
    have hFin2Post : self2.pending.val = [] ∧ self2.pending_batch = none ∧
        self2.jobs = self1.jobs ∧ self2.transaction_failed = self1.transaction_failed ∧
        self2.env.decls = self1.env.decls ∧ self2.env.name_map = self1.env.name_map ∧
        self2.env.checking_cache = self1.env.checking_cache := by
      cases hpb : self1.pending_batch with
      | none =>
        obtain ⟨a, b, c, d, e, _, _⟩ := finish_none_ok hMapErrOk hpb hfin2
        exact ⟨a, b, c, d, by rw [e], by rw [e], by rw [e]⟩
      | some pb =>
        obtain ⟨_, _, a, b, c, d, _, _, _, h1, h2, h3⟩ := finish_ok hMapErrOk hpb hfin2
        exact ⟨a, b, c, d, h1, h2, h3⟩
    have hSelf1Jobs : self1.jobs.val = [] ∧ self1.env.decls = inp1.env.decls ∧
        self1.env.name_map = inp1.env.name_map ∧ self1.env.checking_cache = inp1.env.checking_cache := by
      rcases hSubDisj with ⟨hJ, rfl⟩ | ⟨_, _, hJ, h1, h2, h3⟩
      · exact ⟨hJ, rfl, rfl, rfl⟩
      · exact ⟨hJ, h1, h2, h3⟩
    refine ⟨htfFalse, hFin2Post.2.2.2.1.trans (htf1.trans htfFalse),
      by rw [hFin2Post.2.2.1]; exact hSelf1Jobs.1,
      hFin2Post.1, hFin2Post.2.1,
      hFin2Post.2.2.2.2.1.trans (hSelf1Jobs.2.1.trans hFin1Env.1),
      hFin2Post.2.2.2.2.2.1.trans (hSelf1Jobs.2.2.1.trans hFin1Env.2.1),
      hFin2Post.2.2.2.2.2.2.trans (hSelf1Jobs.2.2.2.trans hFin1Env.2.2),
      inp1, self1, hfin1, ?_, hfin2⟩
    rcases hSubDisj with ⟨hJ, rfl⟩ | ⟨hne, hsubJ, _, _, _, _⟩
    · exact Or.inl ⟨hJ, rfl⟩
    · exact Or.inr ⟨hne, sb, hsb, hsubJ⟩

/-! ### 5. End-to-End M1 Entry-Point Stream Soundness, Classical Model & Consistency -/

/-- Genuine coupling tying a concrete Rust `parse.Input` to a Metalean `CheckedWorld`:
`S.W` is `staticWorld inp.t inp.env ctx kn` for a valid `nbe.Known.new inp.env ctx = Result.ok kn`,
and `S.L`'s node/level tables equal `arenaCell inp.t.scope.nodes` and `arenaCell inp.t.u.levels`. -/
def M1InputCoupled (inp : parse.Input) (S : CheckedWorld) : Prop :=
  ∃ (ctx : synthetic.Context) (kn : nbe.Known),
    nbe.Known.new inp.env ctx = Result.ok kn ∧
    S.W = staticWorld inp.t inp.env ctx kn ∧
    S.L.nodes = arenaCell inp.t.scope.nodes ∧
    S.L.srcLevels = arenaCell inp.t.u.levels

/-- One verified M1 entry-point step (`str_name`, `num_name`, `level`, `node`,
`declaration.Input.declare` [identical redeclaration, quotient, inductive, or safe declaration],
or `parse.Input.flush`), genuinely coupled at BOTH endpoints via `M1InputCoupled` to both the
Rust `parse.Input` transition AND a set-supported `DeclStreamStep` on `CheckedWorld`. -/
inductive M1EntryStep : (parse.Input × CheckedWorld) → (parse.Input × CheckedWorld) → Type 1 where
  | strName {inp inp' : parse.Input} {pre n : U32} {part : Str} {S₀ S₁ : CheckedWorld}
      (hRust : parse.Input.str_name inp pre part = Result.ok (n, inp'))
      (hC₀ : M1InputCoupled inp S₀) (hC₁ : M1InputCoupled inp' S₁)
      (step : DeclStreamStep S₀ S₁)
      (hSupp : Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) step.stepPre) :
      M1EntryStep (inp, S₀) (inp', S₁)
  | numName {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint} {S₀ S₁ : CheckedWorld}
      (hRust : parse.Input.num_name inp pre part = Result.ok (n, inp'))
      (hC₀ : M1InputCoupled inp S₀) (hC₁ : M1InputCoupled inp' S₁)
      (step : DeclStreamStep S₀ S₁)
      (hSupp : Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) step.stepPre) :
      M1EntryStep (inp, S₀) (inp', S₁)
  | level {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32} {S₀ S₁ : CheckedWorld}
      (hRust : parse.Input.level inp lv = Result.ok (idx, inp'))
      (hC₀ : M1InputCoupled inp S₀) (hC₁ : M1InputCoupled inp' S₁)
      (step : DeclStreamStep S₀ S₁)
      (hSupp : Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) step.stepPre) :
      M1EntryStep (inp, S₀) (inp', S₁)
  | node {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32} {S₀ S₁ : CheckedWorld}
      (hRust : parse.Input.node inp nd = Result.ok (idx, inp'))
      (hC₀ : M1InputCoupled inp S₀) (hC₁ : M1InputCoupled inp' S₁)
      (step : DeclStreamStep S₀ S₁)
      (hSupp : Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) step.stepPre) :
      M1EntryStep (inp, S₀) (inp', S₁)
  | declare {inp inp' : parse.Input} {d : declaration.Declaration} {S₀ S₁ : CheckedWorld}
      (hRust : declaration.Input.declare inp d = Result.ok (.Ok (), inp'))
      (hC₀ : M1InputCoupled inp S₀) (hC₁ : M1InputCoupled inp' S₁)
      (step : DeclStreamStep S₀ S₁)
      (hSupp : Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) step.stepPre) :
      M1EntryStep (inp, S₀) (inp', S₁)
  | flush {inp inp' : parse.Input} {S₀ S₁ : CheckedWorld}
      (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp'))
      (hC₀ : M1InputCoupled inp S₀) (hC₁ : M1InputCoupled inp' S₁)
      (step : DeclStreamStep S₀ S₁)
      (hSupp : Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) step.stepPre) :
      M1EntryStep (inp, S₀) (inp', S₁)

/-- Extract the underlying `DeclStreamStep`, endpoint coupling, and set-support witness from any
`M1EntryStep`. -/
def M1EntryStep.toDeclStep {p₀ p₁ : parse.Input × CheckedWorld} :
    M1EntryStep p₀ p₁ →
    Σ' st : DeclStreamStep p₀.2 p₁.2,
      M1InputCoupled p₀.1 p₀.2 ∧ M1InputCoupled p₁.1 p₁.2 ∧
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre
  | .strName _ h0 h1 st hs => ⟨st, h0, h1, hs⟩
  | .numName _ h0 h1 st hs => ⟨st, h0, h1, hs⟩
  | .level _ h0 h1 st hs => ⟨st, h0, h1, hs⟩
  | .node _ h0 h1 st hs => ⟨st, h0, h1, hs⟩
  | .declare _ h0 h1 st hs => ⟨st, h0, h1, hs⟩
  | .flush _ h0 h1 st hs => ⟨st, h0, h1, hs⟩

/-- Constructive `M1EntryStep` builder for `parse.Input.level` from `input_level_sound` +
`worldAgreesC_of_builder_step` + `NativeAuthorizedFrame`. -/
theorem m1EntryStep_level (hF : NativeAuthorizedFrame)
    {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {g₀ : GenContextC} {K₀ : U32 → Prop} {L₀ : LogicalWorld}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env ctx rows)
    (hkn : nbe.Known.new inp.env ctx = Result.ok kn)
    (hL₀nd : L₀.nodes = arenaCell inp.t.scope.nodes)
    (hL₀src : L₀.srcLevels = arenaCell inp.t.u.levels)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env ctx kn) g₀ K₀ L₀)
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) :
    let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
      (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) L₀.ps L₀.hnodup L₀.unsafe_ L₀.partial_
    Nonempty (M1EntryStep
      (inp, ⟨staticWorld inp.t inp.env ctx kn, g₀, K₀, L₀⟩)
      (inp', ⟨staticWorld inp'.t inp'.env ctx kn, g₀, K₀, L₁⟩)) := by
  obtain ⟨hinp', ht', _, _, _, hxL, _, _⟩ := input_level_sound hok hlw hinst hE h
  have hevEq : inp'.env = inp.env := by rw [hinp']
  have hscEq : inp'.t.scope = inp.t.scope := by rw [ht']
  have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by
    rw [hscEq]; exact ArenaExtends.refl _
  have hDeclEq : ∀ n, (staticWorld inp'.t inp'.env ctx kn).decl n =
      (staticWorld inp.t inp.env ctx kn).decl n := fun _ => by rw [hevEq]; rfl
  have hNatOpEq : ∀ n op, (staticWorld inp'.t inp'.env ctx kn).decl n ≠ none →
      (staticWorld inp'.t inp'.env ctx kn).natOp n = some op →
      (staticWorld inp.t inp.env ctx kn).natOp n = some op := fun _ _ _ hn => by
    rw [hevEq] at hn; exact hn
  have hAuthEq : ∀ n, (staticWorld inp'.t inp'.env ctx kn).authorized n =
      (staticWorld inp.t inp.env ctx kn).authorized n := fun n => by
    simp only [staticWorld, hevEq, hF inp.t inp'.t inp.env ctx rows n hok hlw hE hxN hxL]
  have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env ctx kn) g₀ := by
    cases hWA.knownMatch; constructor <;> assumption
  obtain ⟨_, st, hSupp⟩ := worldAgreesC_of_builder_step hE hWA hL₀nd hL₀src
    hDeclEq hAuthEq hNatOpEq hxN hxL hkm₁
  exact ⟨.level h ⟨ctx, kn, hkn, rfl, hL₀nd, hL₀src⟩
    ⟨ctx, kn, by rw [hevEq]; exact hkn, rfl, rfl, rfl⟩ st hSupp⟩

/-- Constructive `M1EntryStep` builder for `parse.Input.node` from `input_node_sound` +
`worldAgreesC_of_builder_step` + `NativeAuthorizedFrame`. -/
theorem m1EntryStep_node (hF : NativeAuthorizedFrame)
    {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32} {raw : RawTerm}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {g₀ : GenContextC} {K₀ : U32 → Prop} {L₀ : LogicalWorld}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env ctx rows)
    (hraw : RawOfNode (arenaCell inp.t.scope.nodes) nd raw)
    (hkn : nbe.Known.new inp.env ctx = Result.ok kn)
    (hL₀nd : L₀.nodes = arenaCell inp.t.scope.nodes)
    (hL₀src : L₀.srcLevels = arenaCell inp.t.u.levels)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env ctx kn) g₀ K₀ L₀)
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    let L₁ : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
      (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) L₀.ps L₀.hnodup L₀.unsafe_ L₀.partial_
    Nonempty (M1EntryStep
      (inp, ⟨staticWorld inp.t inp.env ctx kn, g₀, K₀, L₀⟩)
      (inp', ⟨staticWorld inp'.t inp'.env ctx kn, g₀, K₀, L₁⟩)) := by
  obtain ⟨hinp', ht', _, _, _, hxN, _, _, _⟩ := input_node_sound hok hlw hinst hE hraw h
  have hevEq : inp'.env = inp.env := by rw [hinp']
  have huEq : inp'.t.u = inp.t.u := by rw [ht']
  have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by
    rw [huEq]; exact ArenaExtends.refl _
  have hDeclEq : ∀ n, (staticWorld inp'.t inp'.env ctx kn).decl n =
      (staticWorld inp.t inp.env ctx kn).decl n := fun _ => by rw [hevEq]; rfl
  have hNatOpEq : ∀ n op, (staticWorld inp'.t inp'.env ctx kn).decl n ≠ none →
      (staticWorld inp'.t inp'.env ctx kn).natOp n = some op →
      (staticWorld inp.t inp.env ctx kn).natOp n = some op := fun _ _ _ hn => by
    rw [hevEq] at hn; exact hn
  have hAuthEq : ∀ n, (staticWorld inp'.t inp'.env ctx kn).authorized n =
      (staticWorld inp.t inp.env ctx kn).authorized n := fun n => by
    simp only [staticWorld, hevEq, hF inp.t inp'.t inp.env ctx rows n hok hlw hE hxN hxL]
  have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env ctx kn) g₀ := by
    cases hWA.knownMatch; constructor <;> assumption
  obtain ⟨_, st, hSupp⟩ := worldAgreesC_of_builder_step hE hWA hL₀nd hL₀src
    hDeclEq hAuthEq hNatOpEq hxN hxL hkm₁
  exact ⟨.node h ⟨ctx, kn, hkn, rfl, hL₀nd, hL₀src⟩
    ⟨ctx, kn, by rw [hevEq]; exact hkn, rfl, rfl, rfl⟩ st hSupp⟩

/-- Constructive `M1EntryStep` builder for identical redeclaration via `declare_ok_dispatch`
(zero extra framing hypotheses). -/
theorem m1EntryStep_declare_identical
    {inp inp' : parse.Input} {d : declaration.Declaration} {S₀ : CheckedWorld}
    (hNoMod' : ∀ inp1, declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp1) →
      inp1.views.current = none ∧ inp1.transaction_failed = inp.transaction_failed)
    (hIdent : declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true))
    (hC₀ : M1InputCoupled inp S₀)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    Nonempty (M1EntryStep (inp, S₀) (inp', S₀)) := by
  obtain ⟨_, _, _, hCases⟩ := declare_ok_dispatch hNoMod' h
  rcases hCases with ⟨_, rfl⟩ | ⟨hbad, _⟩
  · exact ⟨.declare h hC₀ hC₀ ⟨.refl, rfl, fun hW => hW⟩ .refl⟩
  · rw [hIdent] at hbad; cases Result.ok_injective hbad

/-- Multi-step M1 entry-point execution trace starting from `parse.Input.new`. -/
inductive M1EntryTrace : (parse.Input × CheckedWorld) → (parse.Input × CheckedWorld) → Type 1 where
  | nil (p : parse.Input × CheckedWorld) : M1EntryTrace p p
  | snoc {p₀ p₁ p₂ : parse.Input × CheckedWorld} :
      M1EntryTrace p₀ p₁ → M1EntryStep p₁ p₂ → M1EntryTrace p₀ p₂

/-- Compiles any `M1EntryTrace` into a coherent `DeclStream` with `AllStepOK (StepOK Entry.SetSupported)`
and preserves `M1InputCoupled` from start to end. -/
def M1EntryTrace.toDeclStream : {p₀ p₁ : parse.Input × CheckedWorld} →
    M1EntryTrace p₀ p₁ →
    Σ' tr : DeclStream p₀.2 p₁.2,
      (M1InputCoupled p₀.1 p₀.2 → M1InputCoupled p₁.1 p₁.2) ∧
      DeclStream.AllStepOK (Metalean.StepOK Entry.SetSupported) tr
  | _, _, .nil p => ⟨.nil p.2, id, .nil p.2⟩
  | _, _, .snoc tr step =>
    let ⟨tr', _, htr⟩ := tr.toDeclStream
    let ⟨st, _, h1, hst⟩ := step.toDeclStep
    ⟨.snoc tr' st, fun _ => h1, .snoc htr hst⟩

/-- **§5 Headline Theorem 1 (`m1_entry_stream_sound`):**
Every M1 entry-point trace starting from `parse.Input.new threads = Result.ok inp₀` yields
`M1InputCoupled inp₁ S₁`, `WorldAgreesC`, `EnvWF`, and `ForallEnv (StepOK Entry.SetSupported)`
at the final state. -/
theorem m1_entry_stream_sound
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {kn₀ : nbe.Known} {K₀ : U32 → Prop} {S₁ : CheckedWorld}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (hkn₀ : nbe.Known.new inp₀.env inp₀.context = Result.ok kn₀)
    (tr : M1EntryTrace
      (inp₀, ⟨staticWorld inp₀.t inp₀.env inp₀.context kn₀, emptyGen, K₀,
        initLogicalWorld inputNewSrcLevels⟩)
      (inp₁, S₁)) :
    M1InputCoupled inp₁ S₁ ∧
    WorldAgreesC S₁.W S₁.g S₁.K S₁.L ∧
    EnvWF S₁.L.E ∧
    Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) S₁.L.pre := by
  let ⟨ds, hCoup, hAll⟩ := tr.toDeclStream
  have hEntry0 := input_new_entry_sound (K := K₀) hnew hkn₀
  have hC0 : M1InputCoupled inp₀
      ⟨staticWorld inp₀.t inp₀.env inp₀.context kn₀, emptyGen, K₀,
        initLogicalWorld inputNewSrcLevels⟩ :=
    ⟨inp₀.context, kn₀, hkn₀, rfl, hEntry0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hEntry0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hWA0 := hEntry0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPre0 := hEntry0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hCoup hC0, (declStream_worldAgreesC ds hWA0).2, S₁.L.hE,
    ds.forallEnv_of_allStepOK hPre0 hAll⟩

/-- **§5 Headline Theorem 2 (`m1_entry_stream_classical_model_exists`):**
Every M1 entry-point trace starting from `parse.Input.new` couples `inp₁` to `S₁` and admits
a ZFC `Env.Model.{0}` of the final Metalean environment `S₁.L.E` extending `punitModel`. -/
theorem m1_entry_stream_classical_model_exists
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {kn₀ : nbe.Known} {K₀ : U32 → Prop} {S₁ : CheckedWorld}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (hkn₀ : nbe.Known.new inp₀.env inp₀.context = Result.ok kn₀)
    (tr : M1EntryTrace
      (inp₀, ⟨staticWorld inp₀.t inp₀.env inp₀.context kn₀, emptyGen, K₀,
        initLogicalWorld inputNewSrcLevels⟩)
      (inp₁, S₁)) :
    M1InputCoupled inp₁ S₁ ∧
    WorldAgreesC S₁.W S₁.g S₁.K S₁.L ∧
    Nonempty (Σ m : Env.Model.{0} S₁.L.E,
      Metalean.ModeledPrefix (@Entry.SetSupported) (@Extend.setSupported) punitModel S₁.L.pre m) := by
  let ⟨ds, _, hAll⟩ := tr.toDeclStream
  have hEntry0 := input_new_entry_sound (K := K₀) hnew hkn₀
  have hWA0 := hEntry0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPre0 := hEntry0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hW₁, hMod⟩ := declStream_classical_model_exists ds hWA0 hPre0 hAll
  exact ⟨(m1_entry_stream_sound hnew hkn₀ tr).1, hW₁, hMod⟩

/-- **§5 Headline Theorem 3 (`m1_entry_stream_consistent`):**
Every M1 entry-point trace starting from `parse.Input.new` couples `inp₁` to `S₁` and produces
a logically consistent final environment (`S₁.L.E.Con ∧ ¬ ∃ e, S₁.L.E[.nil] ⊢ e : Expr.falseTy`). -/
theorem m1_entry_stream_consistent
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {kn₀ : nbe.Known} {K₀ : U32 → Prop} {S₁ : CheckedWorld}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (hkn₀ : nbe.Known.new inp₀.env inp₀.context = Result.ok kn₀)
    (tr : M1EntryTrace
      (inp₀, ⟨staticWorld inp₀.t inp₀.env inp₀.context kn₀, emptyGen, K₀,
        initLogicalWorld inputNewSrcLevels⟩)
      (inp₁, S₁)) :
    M1InputCoupled inp₁ S₁ ∧ WorldAgreesC S₁.W S₁.g S₁.K S₁.L ∧
    S₁.L.E.Con ∧ ¬ ∃ e : Expr S₁.L.ζ 0 0, S₁.L.E[.nil] ⊢ e : Expr.falseTy := by
  let ⟨ds, _, hAll⟩ := tr.toDeclStream
  have hEntry0 := input_new_entry_sound (K := K₀) hnew hkn₀
  have hWA0 := hEntry0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPre0 := hEntry0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hW₁, hCon, hNoFalse⟩ := declStream_consistent ds hWA0 hPre0 hAll
  exact ⟨(m1_entry_stream_sound hnew hkn₀ tr).1, hW₁, hCon, hNoFalse⟩

#print axioms input_new_entry_sound
#print axioms input_str_name_sound
#print axioms input_num_name_sound
#print axioms input_level_sound
#print axioms input_node_sound
#print axioms worldAgreesC_of_builder_step
#print axioms finish_package_ok
#print axioms declare_ok_dispatch
#print axioms quotient_declare_entry_sound
#print axioms inductive_declare_entry_sound
#print axioms storage_base_append_ok
#print axioms arena_freeze_ok
#print axioms arena_fork_leased_ok
#print axioms arena_retire_ok
#print axioms arena_truncate_private_at_base
#print axioms arena_drain_from_private_at_base
#print axioms terms_freeze_ok
#print axioms terms_fork_leased_ok
#print axioms terms_rewind_private_at_base
#print axioms snapshot_for_checking_framing
#print axioms retire_snapshot_framing
#print axioms dispatch_loop_workers_ok
#print axioms submit_jobs_ok
#print axioms finish_batch_metalean_sound
#print axioms submit_ok
#print axioms flush_ok
#print axioms m1EntryStep_level
#print axioms m1EntryStep_node
#print axioms m1EntryStep_declare_identical
#print axioms m1_entry_stream_sound
#print axioms m1_entry_stream_classical_model_exists
#print axioms m1_entry_stream_consistent

end Layered.Check
