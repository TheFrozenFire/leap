import Layered.Stateful.Rep

/-!
# Milestone 2 transaction, builder, and cache physical frames (`stateful-layer-rep.md`, `stateful-layer-frame.md`)

Decomposes the physical M2 proof obligations into routine per-component lemmas:
- `IndexIdle` preservation across `IndexMap.{begin, commit, rollback}`;
- `DepUndoAt` preservation across `check_dependencies`, `clear_dependencies`, and `rollback`;
- `owns_checkpoint` + `RepTokens` owner identification (owned innermost vs wrong-owner/stale `Err`);
- `Input::new` initialization and builder frames (`str_name`, `num_name`, `level`, `node`) on both
  `Rep` and `RepFailed`;
- cache maintenance frames (`forget_fingerprints`, `clear_checking_stores`,
  `release_checking_memory`, `take_large_checking_release`) and non-poisoning refused-query frame;
- `checkpoint`, `commit_checkpoint`, and `rollback` (both `Ok` and wrong-owner `Err`, from `Rep`
  and `RepFailed`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### `IndexIdle` across `IndexMap.{begin, commit, rollback}` -/

/-- `IndexMap.begin` pushes one empty checkpoint frame, stepping `IndexIdle m init k` to `k + 1`. -/
theorem indexIdle_begin {m m' : parse.IndexMap} {init : List U32} {k : Nat}
    (hi : IndexIdle m init k) (hcall : parse.IndexMap.begin m = .ok m') :
    IndexIdle m' init (k + 1) := by
  sorry

/-- `IndexMap.commit` pops one empty checkpoint frame, stepping `IndexIdle m init (k + 1)` to `k`. -/
theorem indexIdle_commit {m m' : parse.IndexMap} {init : List U32} {k : Nat}
    (hi : IndexIdle m init (k + 1)) (hcall : parse.IndexMap.commit m = .ok m') :
    IndexIdle m' init k := by
  sorry

/-- `IndexMap.rollback` pops one empty checkpoint frame and keeps `dense`/`sparse` unchanged,
stepping `IndexIdle m init (k + 1)` to `k`. -/
theorem indexIdle_rollback {m m' : parse.IndexMap} {init : List U32} {k : Nat}
    (hi : IndexIdle m init (k + 1)) (hcall : parse.IndexMap.rollback m = .ok m') :
    IndexIdle m' init k := by
  sorry

/-! ### `DepUndoAt` across dependency memo updates -/

/-- `DepUndoAt s m` holds reflexively at the moment `m` is created (`m.inpC = s`). -/
theorem depUndoAt_self {s : parse.Input} {m : SavedMark}
    (hinp : m.inpC = s) (hundo : m.cp.dependency_undo.val = s.dependency_undo.val.length) :
    DepUndoAt s m := by
  sorry

/-- `check_dependencies` only sets newly true flags in `dependencies` and logs each flipped index
into `dependency_undo` (when `transaction.isSome`), preserving `DepUndoAt s m` for every open mark. -/
theorem depUndoAt_check_dependencies {s s' : parse.Input} {m : SavedMark} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrec : s.recording_deps = false) (htx : s.transaction.isSome = true)
    (hdep : DepUndoAt s m)
    (hcall : parse.Input.check_dependencies s e = .ok (r, s')) :
    DepUndoAt s' m := by
  sorry

/-- `clear_dependencies` leaves `dependencies` empty and `DepUndoAt` holds whenever `m.inpC` also
had empty `dependencies` (used when closing a module view at `commit_checkpoint`). -/
theorem depUndoAt_clear_dependencies {s s' : parse.Input}
    (hcall : parse.Input.clear_dependencies s = .ok s') :
    s'.recording_deps = false ∧ s'.string_package = false ∧
    ∀ j, memoFlag s'.dependencies j = false := by
  sorry

/-! ### Owner identification (`owns_checkpoint` and `RepTokens`) -/

/-- Under `RepMarks`, `owns_checkpoint s cp` returns `.Ok ()` iff `g.marks = m :: rest` with
`m.cp.owner = cp.owner`; otherwise it returns `.Err _`. -/
theorem owns_checkpoint_iff {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hm : RepMarks s k g ctr)
    (hcall : parse.transaction.Input.owns_checkpoint s cp = .ok r) :
    (r = .Ok () ↔ ∃ m rest, g.marks = m :: rest ∧ m.cp.owner = cp.owner) ∧
    (∀ err, r = .Err err → ∀ m rest, g.marks = m :: rest → m.cp.owner ≠ cp.owner) := by
  sorry

/-- A token whose `tokenId` is registered in `σ.tokens` under `RepTokens` and passes
`owns_checkpoint` is necessarily the innermost `SavedMark.cp` (`g.marks.head? = some m`). -/
theorem owned_checkpoint_eq_head {σ : HostState} {s : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {tid : TokenId} {cp : parse.transaction.Checkpoint}
    (hm : RepMarks s k g ctr) (htok : RepTokens σ g)
    (hget : σ.tokens tid = some cp)
    (hown : parse.transaction.Input.owns_checkpoint s cp = .ok (.Ok ()))
    (huniq : ∀ tid' cp', σ.tokens tid' = some cp' → cp'.owner = cp.owner → cp' = cp) :
    ∃ m rest, g.marks = m :: rest ∧ m.cp = cp := by
  sorry

/-! ### `Input::new` initialization and builder frames -/

/-- `Input::new` establishes full `Rep` at `K.init` with empty ghost rows and marks. -/
theorem rep_init {threads : NonZeroUsize} {s : parse.Input} {ctr : Nat}
    (hcall : parse.Input.new threads = .ok s) :
    Rep s Model.K.init ⟨fun _ => none, []⟩ ctr := by
  sorry

/-- `str_name` preserves `RepPhysFailed`, `RepPhys`, `RepMarks`, `RepCaches`, `RepCachesFailed`,
`RepJobs`, `RepJobsFailed`, `ArenasExtend`, and establishes `DenotesName` for the returned handle. -/
theorem rep_phys_strName {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {pfx res : U32} {part : Str} {nmPfx : Model.Name} {partStr : String}
    (hp : RepPhysFailed s rows) (hstr : strToUTF8? part = some partStr)
    (hpfx : DenotesName s pfx nmPfx)
    (hcall : parse.Input.str_name s pfx part = .ok (res, s')) :
    RepPhysFailed s' rows ∧ ArenasExtend s s' ∧
    res.val < arenaLen s'.env.names ∧
    DenotesName s' res (.str nmPfx partStr) ∧
    (RepPhys s rows → RepPhys s' rows) := by
  sorry

/-- `num_name` preserves `RepPhysFailed`/`RepPhys` and establishes `DenotesName` for `.num`. -/
theorem rep_phys_numName {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {pfx res : U32} {num : num_bigint.biguint.BigUint} {nmPfx : Model.Name}
    (hp : RepPhysFailed s rows) (hpfx : DenotesName s pfx nmPfx)
    (hcall : parse.Input.num_name s pfx num = .ok (res, s')) :
    RepPhysFailed s' rows ∧ ArenasExtend s s' ∧
    res.val < arenaLen s'.env.names ∧
    DenotesName s' res (.num nmPfx num.val) ∧
    (RepPhys s rows → RepPhys s' rows) := by
  sorry

/-- `level` preserves `RepPhysFailed`/`RepPhys` and grows `s.t` monotonically. -/
theorem rep_phys_level {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {u : level_ast.Univ} {res : U32}
    (hp : RepPhysFailed s rows) (hu : UnivNamesIn (arenaLen s.env.names) u)
    (hcall : parse.Input.level s u = .ok (res, s')) :
    RepPhysFailed s' rows ∧ ArenasExtend s s' ∧ s'.env = s.env ∧
    res.val < arenaLen s'.t.u.levels ∧
    (RepPhys s rows → RepPhys s' rows) := by
  sorry

/-- `node` preserves `RepPhysFailed`/`RepPhys` and grows `s.t` monotonically. -/
theorem rep_phys_node {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {nd : expr_ast.Node} {res : U32}
    (hp : RepPhysFailed s rows) (hnd : NodeNamesIn (arenaLen s.env.names) nd)
    (hcall : parse.Input.node s nd = .ok (res, s')) :
    RepPhysFailed s' rows ∧ ArenasExtend s s' ∧ s'.env = s.env ∧
    res.val < arenaLen s'.t.scope.nodes ∧
    (RepPhys s rows → RepPhys s' rows) := by
  sorry

/-! ### Cache maintenance and non-poisoning refused-query frames -/

/-- `forget_fingerprints` clears `s.fingerprints`, trivially preserving `FingerprintsValidFor`. -/
theorem rep_caches_forget_fingerprints {s s' : parse.Input} {g : RepGhost}
    (hc : RepCaches s g)
    (hcall : declaration.identical.Input.forget_fingerprints s = .ok s') :
    RepCaches s' g ∧ s'.t = s.t ∧ s'.env = s.env := by
  sorry

/-- `clear_checking_stores` empties `s.stores` and resets `s.checks` to default, preserving
`RepCaches` (and `RepCachesFailed`). -/
theorem rep_caches_clear_checking_stores {s s' : parse.Input} {g : RepGhost}
    (hc : RepCaches s g)
    (hcall : parse.transaction.Input.clear_checking_stores s = .ok s') :
    RepCaches s' g ∧ s'.stores.val = [] ∧ s'.t = s.t ∧ s'.env = s.env := by
  sorry

/-- `release_checking_memory` preserves `RepPhys`, `RepCaches`, and leaves `t`/`env` unchanged
(under `InputUnpacked`, `trim_decoded_pages` is a no-op). -/
theorem rep_phys_releaseMem {s s' : parse.Input} {g : RepGhost}
    (hp : RepPhys s g.rows) (hc : RepCaches s g)
    (hcall : parse.Input.release_checking_memory s = .ok (.Ok (), s')) :
    RepPhys s' g.rows ∧ RepCaches s' g ∧ ArenasExtend s s' := by
  sorry

/-- `take_large_checking_release` only resets `large_checking_release`, preserving `Rep` and `RepFailed`. -/
theorem rep_take_large_checking_release {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {b : Bool}
    (hcall : parse.Input.take_large_checking_release s = .ok (b, s')) :
    (Rep s k g ctr → Rep s' k g ctr) ∧ (RepFailed s k g ctr → RepFailed s' k g ctr) := by
  sorry

/-- Non-poisoning refused query physical frame (`stateful-layer-frame.md` §3.2 payoff 1):
updating `s.t` to `t'` satisfying `TermsPhysOK t' ∧ TermNamesIn t' s.env.names ∧ TermsPrefix s.t t'`
(and unpacked/unleased/freshBase) preserves `RepPhys`, `RepMarks`, `RepCaches`, and `RepJobs`
without rewinding. -/
theorem rep_phys_after_refused_query {s : parse.Input} {t' : term.Terms}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hp : RepPhys s g.rows) (hm : RepMarks s k g ctr) (hc : RepCaches s g) (hj : RepJobs s k g)
    (ht' : TermsPhysOK t') (hn' : TermNamesIn t' s.env.names) (hpre : TermsPrefix s.t t')
    (hunp : t'.scope.nodes.base.flat = none ∧ t'.scope.«meta».base.flat = none ∧
      t'.u.levels.base.flat = none ∧ t'.u.map.base.flat = none)
    (hfb : t'.scope.hints.packed = none ∧ t'.scope.base_len = 0#usize)
    (hunl : t'.scope.nodes.leases = 0#usize ∧ t'.scope.«meta».leases = 0#usize ∧
      t'.scope.hints.heads.leases = 0#usize ∧ t'.scope.hints.previous.leases = 0#usize ∧
      t'.u.levels.leases = 0#usize ∧ t'.u.map.leases = 0#usize) :
    let s' := { s with t := t' }
    RepPhys s' g.rows ∧ RepMarks s' k g ctr ∧ RepCaches s' g ∧ RepJobs s' k g := by
  sorry

/-! ### `checkpoint`, `commit_checkpoint`, and `rollback` frames -/

/-- `checkpoint` on an already-flushed unpoisoned input (`s.jobs.val = []`) pushes a `SavedMark`
satisfying `MarkOK g.marks.length`, advances `ctr` strictly (`owner.val = ctr + 1`), and preserves
`RepPhys`, `RepCaches`, `RepMarks`, and `RepJobs` (with `k.entries` unchanged and `k.marks`
extended by `k.entries.length`).
Note: full `parse.transaction.Input.checkpoint` first runs `flush` (M4) and then invokes
`checkpoint_after_flush`; this lemma captures the transaction-opening step after flush succeeds. -/
theorem rep_checkpoint_ok {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint} {tid : TokenId}
    (hrep : Rep s k g ctr) (hquiesc : s.jobs.val = [])
    (hown : ctr < cp.owner.val)
    (hcall : parse.transaction.Input.checkpoint s = .ok (.Ok cp, s')) :
    ∃ (e0 : env.Environment),
      let m : SavedMark := ⟨s', cp, tid, e0, g.rows⟩
      let k' : Model.K := { k with marks := k.entries.length :: k.marks }
      let g' : RepGhost := { g with marks := m :: g.marks }
      Rep s' k' g' cp.owner.val ∧ ArenasExtend s s' ∧ ArenasExtend s' s := by
  sorry

/-- `commit_checkpoint` on an owned innermost checkpoint `m` (after flush succeeds) pops `m` from
`g.marks`, closes one journal frame on `env`, `names`, `levels`, `exprs`, and `views`, preserves
`DepUndoAt` for all remaining outer marks, and restores `Rep`. -/
theorem rep_commit_checkpoint_ok {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr : Nat}
    {cut : Nat} {krest : List Nat}
    (hrep : Rep s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hquiesc : s.jobs.val = [])
    (hcall : parse.transaction.Input.commit_checkpoint s m.cp = .ok (.Ok (), s')) :
    Rep s' { k with marks := krest } ⟨rows, rest⟩ ctr ∧
    ArenasExtend s s' := by
  sorry

/-- `commit_checkpoint` on a non-owned (stale or wrong-input) checkpoint returns `.Err` and leaves
`s` completely untouched (`s' = s`). -/
theorem rep_commit_checkpoint_wrong_owner {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {cp : parse.transaction.Checkpoint} {err : error_ast.Error error.Diagnostic}
    (hm : RepMarks s k g ctr)
    (hnot : ∀ m rest, g.marks = m :: rest → m.cp.owner ≠ cp.owner)
    (hcall : parse.transaction.Input.commit_checkpoint s cp = .ok (.Err err, s')) :
    s' = s := by
  sorry

/-- Rollback helper 1 (`env.Environment.rollback_transaction`): rolls back `decls`, `names`,
`name_keys`, `name_map`, and `name_intern` to the exact rows and name arenas of `m.inpC.env`,
preserving `EnvRows`, `NameKeysOK`, `EnvNamesIn`, and `EnvJournaled` for all outer marks. -/
theorem rollback_env_restores_rows {s : parse.Input} {e' : env.Environment}
    {m : SavedMark} {rest : List SavedMark} {rows : U32 → Option env.Decl}
    {k : Model.K} {ctr cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hcall : env.Environment.rollback_transaction s.env m.cp.names = .ok e') :
    EnvRows e' m.rowsC ∧ NameKeysOK e' ∧ EnvNamesIn m.rowsC (arenaLen e'.names) ∧
    arenaVals e'.names = arenaVals m.inpC.env.names ∧
    arenaVals e'.name_keys = arenaVals m.inpC.env.name_keys := by
  sorry

/-- Rollback helper 2 (`rollback_loop` + `dependencies.truncate`): undoes every dependency mark
recorded after `m.cp.dependency_undo`, restoring `DepUndoAt` for `m.inpC` and all outer marks. -/
theorem rollback_deps_restores_undo {s : parse.Input} {deps' : node_memo.NodeMemo Bool}
    {m : SavedMark} {rest : List SavedMark} {rows : U32 → Option env.Decl}
    {k : Model.K} {ctr cut : Nat} {krest : List Nat}
    {iter : alloc.vec.drain.Drain Usize alloc.alloc.Global}
    {undo' : alloc.vec.Vec Usize} {nm : node_memo.NodeMemo Bool}
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hdrain : alloc.vec.Vec.drain alloc.alloc.Global
      (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Usize)
      s.dependency_undo { start := m.cp.dependency_undo } = .ok (iter, undo'))
    (hloop : parse.transaction.Input.rollback_loop iter s.dependencies m.cp = .ok nm)
    (htrunc : node_memo.NodeMemo.truncate core.marker.CopyBool Bool.Insts.CoreDefaultDefault
      nm m.cp.dependencies = .ok deps') :
    DepUndoAt { s with dependencies := deps', dependency_undo := undo' } m := by
  sorry

/-- Rollback helper 3 (`parse.views.ModuleViews.rollback`): under `ViewsIdle` at depth
`rest.length + 1`, rolling back to `m.cp.views` restores `ViewsIdle` at depth `rest.length`. -/
theorem rollback_views_idle {s : parse.Input} {t' : term.Terms} {e' : env.Environment}
    {mv' : parse.views.ModuleViews} {m : SavedMark} {n : Nat}
    (hv : ViewsIdle s (n + 1))
    (hcall : parse.views.ModuleViews.rollback s.views t' e' m.cp.views = .ok mv') :
    ViewsIdle { s with views := mv' } n := by
  sorry

/-- `rollback` on an owned innermost checkpoint `m` (from either `Rep` or `RepFailed`) composes
`owns_checkpoint_iff`, `rep_caches_clear_checking_stores`, `terms_freeze_phys_frame`,
`terms_rewind_phys_frame`, `rep_caches_forget_fingerprints`, `rollback_env_restores_rows`,
`indexIdle_rollback`, `rollback_deps_restores_undo`, and `rollback_views_idle` to restore full
unpoisoned `Rep` at `k.entries.take cut` with exact `arenaVals` of `m.inpC`. -/
theorem rep_rollback_owned {s s' : parse.Input} {k : Model.K} {m : SavedMark}
    {rest : List SavedMark} {rows : U32 → Option env.Decl} {ctr : Nat}
    {cut : Nat} {krest : List Nat}
    (hp : RepPhysFailed s rows)
    (hm : RepMarks s { k with marks := cut :: krest } ⟨rows, m :: rest⟩ ctr)
    (hc : RepCachesFailed s)
    (hj : RepJobsFailed s)
    (hcall : parse.transaction.Input.rollback s m.cp = .ok (.Ok (), s')) :
    Rep s' ⟨k.entries.take cut, krest, false⟩ ⟨m.rowsC, rest⟩ ctr ∧
    ArenasExtend m.inpC s' ∧ ArenasExtend s' m.inpC := by
  sorry

/-- `rollback` on a non-owned (stale or wrong-input) checkpoint returns `.Err` and leaves `s`
completely untouched (`s' = s`). -/
theorem rep_rollback_wrong_owner {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {cp : parse.transaction.Checkpoint} {err : error_ast.Error error.Diagnostic}
    (hm : RepMarks s k g ctr)
    (hnot : ∀ m rest, g.marks = m :: rest → m.cp.owner ≠ cp.owner)
    (hcall : parse.transaction.Input.rollback s cp = .ok (.Err err, s')) :
    s' = s := by
  sorry


/-- Idle view naming calls (`declaration_name` and `display_name`) under `ViewsIdle` leave the
entire `parse.Input` untouched (`s' = s`). -/
theorem rep_view_op_idle {s s' : parse.Input} {n : Nat} {op : ViewCallOp} {ret : U32}
    (hv : ViewsIdle s n) (hcall : op.run s = .ok (ret, s')) :
    s' = s := by
  sorry

/-- On a poisoned input (`s.transaction_failed = true`), every call gated by `transaction_ready`
(`declare`, `flush`, `checkpoint`, `commit_checkpoint`, `whnf_under`, `infer_under`,
`is_def_eq_under`) returns `.Err` without mutating `s`. -/
theorem rep_failed_refuses_mutators {s s' : parse.Input} (hfail : s.transaction_failed = true) :
    (∀ d r, declaration.Input.declare s d = .ok (r, s') → (∃ e, r = .Err e) ∧ s' = s) ∧
    (∀ r, parse.Input.flush s = .ok (r, s') → (∃ e, r = .Err e) ∧ s' = s) ∧
    (∀ r, parse.transaction.Input.checkpoint s = .ok (r, s') → (∃ e, r = .Err e) ∧ s' = s) ∧
    (∀ cp r, parse.transaction.Input.commit_checkpoint s cp = .ok (r, s') →
      (∃ e, r = .Err e) ∧ s' = s) ∧
    (∀ ps e n r, parse.query.Input.whnf_under s ps e n = .ok (r, s') →
      (∃ err, r = .Err err) ∧ s' = s) ∧
    (∀ ps e n r, parse.query.Input.infer_under s ps e n = .ok (r, s') →
      (∃ err, r = .Err err) ∧ s' = s) ∧
    (∀ ps a b n r, parse.query.Input.is_def_eq_under s ps a b n = .ok (r, s') →
      (∃ err, r = .Err err) ∧ s' = s) := by
  sorry

end Layered.Stateful
